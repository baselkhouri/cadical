#ifndef _prune_hpp_INCLUDED
#define _prune_hpp_INCLUDED

#include "../src/cadical.hpp"
#include "../src/tracer.hpp"
#include "prune_defines.hpp"

namespace PropagationRedundancy {

struct FastPRTesterState {
  bool filtering;
  int filtering_effort;
  int elastic_modulo;
  int min_k, max_k;
  explicit FastPRTesterState ()
      : filtering (false), filtering_effort (0), elastic_modulo (0),
        min_k (MIN_K), max_k (1) {}
  inline void set_filtering_effort (int effort) {
    filtering_effort = effort;
  }
  inline void set_elastic_modulo (int modulo) { elastic_modulo = modulo; }
  inline void set_max_k (int k) { max_k = k; }
  inline void set_min_k (int k) { min_k = k; }
  inline void set_filtering (bool f) { filtering = f; }
};

class FastPRTester : public ::CaDiCaL::StatTracer {
  vector<vector<Clause *>> m_pos_watch, m_neg_watch;
  vector<int> m_seen_var_stamp;
  vector<unsigned char> m_seen_var_bits;
  int64_t m_max_var, m_clause_stamp, m_var_stamp, m_max_id, m_dead;
  ClauseHashTable m_clauses;
  double m_pr_test_time_limit;
  int m_pr_test_conflicts_limit;

  class ReductGenerator : public Visitor {
    FastPRTester *m_reducer;
    CaDiCaL::Solver *solver, *filter_solver;
    vector<int> candidate;
    vector<bool> m_lambda;
    int m_filtering_effort;
    vector<int> *witness;
    const string m_prefix;
    vector<ReductGenerator *> m_inners;

    struct ElasticModulo {
      int current, delta, min, max;
      bool is_bound_of_interest (int) const;
      bool used_up_to (int k) const;
      bool used_from (int) const;
      bool intermediate_check_fork (int) const;
      bool intermediate_check_join (int) const;
      bool lambda_expanding (int) const;
      ElasticModulo ();
    } m_elastic_modulo;

    bool filter_clause (const vector<int> &);
    void create_inner (int);
    void delete_inner (int);

    struct {
#ifdef PRSTATS
      double _init;
      double _test;
      double _filter_clause;
      double _operator;
#endif
      struct {
        struct {
          uint64_t traversed;
          uint64_t filtered;
          uint64_t added;
          uint64_t skipped;
        } clauses;
        uint64_t lambda;
      } current_reduct;
    } stats;

  public:
    ReductGenerator (FastPRTester *r, const string &prefix = "M");
    ~ReductGenerator ();
    void clear ();
    void resize (int);
    void set_filtering_effort (int);
    int get_filtering_effort () const;
    void set_elastic_modulo (int delta, int min = MIN_K, int max = MAX_K);
    void init (const vector<int> &, bool filter = false);
    bool test ();
    bool operator() (const Clause *clause) override;
    bool iterate () override;
    bool terminate (bool early) override;
    vector<int> *pass_witness ();
    void print_stats (const double BFS_time);
  } m_reduct_generator;

  Clause *new_clause (const vector<int> &, int64_t);
  void take_clause (const vector<int> &, int64_t, bool original = true);
  void leave_clause (int64_t); // pop the last clause added to the data
                               // structures (fast erase)
  void mark_clause_dead (int64_t);
  void enlarge_vars (int64_t);

  inline int create_new_clause_stamp () {
    int s = m_clause_stamp++;
    if (m_clause_stamp == 0) { // wraparound
      FOR_EACH_CLAUSE (m_clauses, c)
      c->stamp = 0;
      m_clause_stamp = 1;
    }
    return s;
  }

  inline int create_new_var_stamp () {
    int s = m_var_stamp++;
    if (m_var_stamp == 0) { // wraparound
      std::fill (m_seen_var_stamp.begin (), m_seen_var_stamp.end (), 0);
      std::fill (m_seen_var_bits.begin (), m_seen_var_bits.end (), 0);
      m_var_stamp = 1;
    }
    return s;
  }

  // Returns the depth of the BFS completed iterations.
  int BFS (int64_t start_id, Visitor &visitor);

#ifdef PRSTATS
  struct {
    double _PR_test;
    double _BFS;
    double _take_clause;
    double _leave_clause;
    double _flush;
    uint64_t generalization_diameter;
    uint64_t num_tested;
    uint64_t num_tested_succeeded;
    uint64_t clause_additions;
    uint64_t clause_deletions;
  } stats;
#endif

  void dump_data_structures () const;

  friend class ReductGenerator;
  friend class Reporter;

public:
  FastPRTester ();
  ~FastPRTester ();

  // Sets the filtering effort for future PR tests with `filtering = true`.
  // `filtering_effort` controls the reasoning effort for filtering:
  // -   0: Boolean Constraint Propagation (BCP)
  // - > 0: limited SAT solving. `filtering_effort` is applied as a
  //        conflicts limit.
  // -  -1: complete SAT solving
  void set_filtering_effort (int);
  int get_filtering_effort () const;

  void add_original_clause (int64_t, bool, const std::vector<int> &,
                            bool = false) override;

  void add_derived_clause (int64_t, bool, int, const std::vector<int> &,
                           const std::vector<int64_t> &) override;

  void delete_clause (int64_t, bool, const std::vector<int> &) override;

  // TODO: Implement these functions. The motivation is to help the user
  // decide whether to use `elastic_modulo` or not. The idea is to compute
  // some metrics on the formula and the candidate and use them to predict
  // the performance of the BFS and the reduct solving.
  // E.g., decide based on the average adjacent clauses per variable.
  bool should_use_elastic_modulo () const {
    size_t total_adj = 0;
    FOR_EACH_CLAUSE (m_clauses, c)
    total_adj += c->neighbors.size ();
    return total_adj / (double) m_clauses.size () >
           ELASTIC_MODULO_THRESHOLD;
  }

  // Test if the candidate clause is PR w.r.t. to the original clauses of
  // the traced solver.
  // - `max_k`: sets the reduct generalization parameter.
  // - `filtering`: if true, filtering is performed on the reduct clauses
  //   w.r.t. filtering effort (See `set_filtering_effort`).
  // - `elastic_modulo`: if non-zero, every `elastic_modulo` iterations, the
  //   intermediate reduct is generated and tested. This is like calling
  //   `PR_test` for every i in [1, `max_k`] with stride `elastic_modulo`
  //   but without restarting the BFS.
  //   Thumb rule: use `elastic_modulo` only when the the BFS is expected to
  //   be slow (depends on the structure of the formula and the specific
  //   candidate). If the main overhead is in solving the reduct, then this
  //   option is not useful.
  //   TODO: Should not filtering be more efficient with elastic modulo?
  // - `min_k`: is set by the function to
  //   * `GENERATOR_FAILURE` if the candidate clause is not PR w.r.t. the
  //   specific setup for which the candidate clause is PR.
  //   * `GENERATOR_INCONSISTENT` if the candidate clause is not PR w.r.t.
  //   the specific setup because the reduct is inconsistent for some k <=
  //   `max_k`.
  //   * Otherwise, `min_k` is set to the minimum k for which the candidate
  //   clause is PR.
  // Returns the PR witness if the candidate clause is PR, nullptr
  // otherwise.
  vector<int> *PR_test (const vector<int> &candidate, int &min_k, int max_k,
                        bool filtering = false, int elastic_modulo = 0);

  vector<int> *PR_test (FastPRTesterState &, const vector<int> &candidate);

  double success_rate () const;

  void flush ();

  void print_stats () override;
};

}; // namespace PropagationRedundancy

#endif
