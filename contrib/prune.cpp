#include "prune.hpp"
#include "prune_defines.hpp"
#include <cassert>
#include <cmath>
#include <cstdint>

namespace PropagationRedundancy {

FastPRTester::ReductGenerator::ReductGenerator (FastPRTester *r,
                                                const string &prefix)
    : m_reducer (r), solver (nullptr), filter_solver (nullptr),
      m_filtering_effort (0), witness (nullptr), m_prefix (prefix.c_str ()),
      m_inners (2, nullptr), m_elastic_modulo () {
  memset (&stats, 0, sizeof (stats));
}

FastPRTester::ReductGenerator::~ReductGenerator () { clear (); }

void FastPRTester::ReductGenerator::set_filtering_effort (
    int filtering_effort) {
  assert (filtering_effort >= -1);
  m_filtering_effort = filtering_effort;
}

int FastPRTester::ReductGenerator::get_filtering_effort () const {
  return m_filtering_effort;
}

void FastPRTester::ReductGenerator::resize (int max_var) {
  assert ((size_t) max_var > m_lambda.size ());
  m_lambda.resize (max_var, false);
}

void FastPRTester::ReductGenerator::init (const vector<int> &c,
                                          bool filter) {
  PRSTATS_SCOPE (init);
  assert (m_reducer && !solver && !filter_solver && candidate.empty ());
  stats.current_reduct.lambda = 0;
  stats.current_reduct.clauses.traversed = 0;
  stats.current_reduct.clauses.filtered = 0;
  stats.current_reduct.clauses.added = 0;
  stats.current_reduct.clauses.skipped = 0;
  candidate = c;
  SETUP_NEW_SOLVER(solver);
  // FIXME: Resize the solver but then we need to take care of witness
  // generation not adding unrelated variables - also if BVA was used,
  // canceling resize is not enough. solver->resize (m_lambda.size ());
  if (filter) {
    SETUP_NEW_SOLVER(filter_solver);
    // FIXME: Resize the solver but then we need to take care of witness
    // generation not adding unrelated variables - also if BVA was used,
    // canceling resize is not enough. filter_solver->resize (m_lambda.size
    // ());
    FOR_EACH_CLAUSE (m_reducer->m_clauses, c) {
      if (c->alive)
        filter_solver->clause (c->literals);
    }
    for (int lit : candidate)
      filter_solver->clause (-lit);
  }
  m_elastic_modulo.current = -1;
}

void FastPRTester::ReductGenerator::set_elastic_modulo (int delta, int min,
                                                        int max) {
  assert (delta >= 0 && min >= MIN_K && max >= 1);
  if (min > max)
    return;
  m_elastic_modulo.delta = delta;
  m_elastic_modulo.min = min;
  m_elastic_modulo.max = max;
  if (max < 2)
    m_elastic_modulo.max = 2;
}

bool FastPRTester::ReductGenerator::test () {
  PRSTATS_SCOPE (test);
  assert (solver);
  REPORT_TEST_BEGIN;
#ifndef NDEBUG
  const int max_var = solver->vars ();
  for (int i = 1; i <= max_var; i++)
    assert (!solver->frozen (i));
#endif
  bool res = solver->solve () == 10;
  REPORT_TEST_END (res);
  if (res) {
    assert (!witness);
    witness = new vector<int> ();
    int max_var = solver->vars ();
    for (int i = 1; i <= max_var; i++)
      if (int tmp = solver->val (i))
        witness->push_back (tmp > 0 ? i : -i);
  }
  return res;
}

bool FastPRTester::ReductGenerator::operator() (const Clause *clause) {
  PRSTATS_SCOPE (operator);
  assert (clause);
  PRLOG (2, " -> ", m_prefix, "[ ");
  stats.current_reduct.clauses.traversed++;
  if (m_elastic_modulo.lambda_expanding (m_elastic_modulo.current)) {
    assert (solver);
    const bool should_freeze =
        m_elastic_modulo.used_from (m_elastic_modulo.current + 1);
    for (int lit : *clause) {
      PRLOG (2, lit, " ");
      unsigned idx = abs (lit);
      assert (idx < m_lambda.size ());
      if (!m_lambda[idx]) {
        m_lambda[idx] = true;
        stats.current_reduct.lambda++;
      }
      if (should_freeze && !solver->frozen (lit))
        solver->freeze (lit); // FIXME: Otherwise units will not be passed
                              // to inner solver - also why not just freeze
                              // all on initialization?
      solver->add (lit);
    }
    stats.current_reduct.clauses.added++;
    solver->add (0);
  } else {
    if (filter_solver) {
      vector<int> touched, untouched;
      for (int lit : *clause) {
        assert (abs (lit) < m_lambda.size ());
        if (m_lambda[abs (lit)]) {
          touched.push_back (lit);
          PRLOG (2, lit, " ");
        } else {
          untouched.push_back (lit);
        }
      }
      if (touched.size () && !filter_clause (untouched)) {
        stats.current_reduct.clauses.added++;
        solver->clause (touched);
      } else if (touched.size ()) {
        stats.current_reduct.clauses.filtered++;
        PRLOG (2, "F ");
      } else {
        stats.current_reduct.clauses.skipped++;
        PRLOG (2, "S ");
      }
    } else {
      unsigned touched = 0;
      for (int lit : *clause) {
        assert (abs (lit) < m_lambda.size ());
        if (m_lambda[abs (lit)]) {
          touched++;
          solver->add (lit);
          PRLOG (2, lit, " ");
        }
      }
      if (touched) {
        solver->add (0);
        stats.current_reduct.clauses.added++;
      } else {
        stats.current_reduct.clauses.skipped++;
        PRLOG (2, "S ");
      }
    }
  }
  PRLOG (2, "]");
  for (int i = 0; i < 2; i++)
    if (m_inners[i] && !(*m_inners[i]) (clause)) {
      REPORT_GENERATOR_INCONSISTENT (m_inners[i]);
      delete_inner (i);
    }
  return !solver->inconsistent ();
}

bool FastPRTester::ReductGenerator::iterate () {
  assert (m_elastic_modulo.current <= m_elastic_modulo.max);
  if (m_elastic_modulo.max == m_elastic_modulo.current)
    return false;
  if (m_elastic_modulo.max == 2 && m_elastic_modulo.current == 1) {
    // Special case because we don't want to add clauses that are touched by
    // alhopa but are not satisfied by it. In case max == 2, we just produce
    // the positive reduct , i.e., stop expansion already after the first
    // iteration.
    return false;
  }
  for (int i = 0; i < 2; i++) {
    auto *inner = m_inners[i];
    if (!inner ||
        inner->m_elastic_modulo.current != m_elastic_modulo.current)
      continue;
    bool inner_test = inner->test ();
    witness = inner->pass_witness ();
    assert (!inner_test || witness);
    delete_inner (i);
    if (inner_test)
      return false;
  }
  if (m_elastic_modulo.intermediate_check_fork (m_elastic_modulo.current)) {
    bool forked = false;
    for (int i = 0; i < 2; i++) {
      auto *inner = m_inners[i];
      if (!inner) {
        create_inner (i);
        forked = true;
        break;
      }
    }
    assert (forked);
  }
  m_elastic_modulo.current++;
  return true;
}

bool FastPRTester::ReductGenerator::terminate (bool early) {
  assert (solver);
  if (witness)
    return true; // inner solver found a witness
  if (early || m_elastic_modulo.used_up_to (m_elastic_modulo.current - 1)) {
    const int max_var = solver->vars ();
    for (int i = 1; i <= max_var; i++) {
      if (solver->frozen (i))
        solver->melt (i);
      assert (!solver->frozen (i));
    }
  }
  return test ();
}

void FastPRTester::ReductGenerator::create_inner (int i) {
  assert (0 <= i && i < 2 && !m_inners[i]);
  m_inners[i] =
      new ReductGenerator (m_reducer, string ("I" + to_string (i)));
  m_inners[i]->stats.current_reduct.lambda = stats.current_reduct.lambda;
  m_inners[i]->stats.current_reduct.clauses.traversed =
      stats.current_reduct.clauses.traversed;
  m_inners[i]->stats.current_reduct.clauses.filtered =
      stats.current_reduct.clauses.filtered;
  m_inners[i]->stats.current_reduct.clauses.added =
      stats.current_reduct.clauses.added;
  m_inners[i]->stats.current_reduct.clauses.skipped =
      stats.current_reduct.clauses.skipped;
  if (solver) {
    SETUP_NEW_SOLVER(m_inners[i]->solver);
    solver->copy (*(m_inners[i]->solver));
  }
  if (filter_solver) {
    m_inners[i]->set_filtering_effort (get_filtering_effort ());
    m_inners[i]->filter_solver = filter_solver;
  }
  m_inners[i]->candidate = candidate;
  m_inners[i]->m_lambda = m_lambda;
  m_inners[i]->m_elastic_modulo = m_elastic_modulo;
  m_inners[i]->m_elastic_modulo.delta = 0;
  m_inners[i]->m_elastic_modulo.max =
      m_inners[i]->m_elastic_modulo.current = m_elastic_modulo.current + 2;
}

void FastPRTester::ReductGenerator::delete_inner (int i) {
  assert (0 <= i && i < 2 && m_inners[i]);
  m_inners[i]->filter_solver = nullptr;
  m_inners[i]->clear ();
  stats._filter_clause += m_inners[i]->stats._filter_clause;
  stats._operator += m_inners[i]->stats._operator;
  stats._test += m_inners[i]->stats._test;
  stats._init += m_inners[i]->stats._init;
  delete m_inners[i];
  m_inners[i] = nullptr;
}

bool FastPRTester::ReductGenerator::ElasticModulo::is_bound_of_interest (
    int k) const {
  return delta > 0 && k >= min && k <= max && k % delta == 0;
}
bool FastPRTester::ReductGenerator::ElasticModulo::used_up_to (
    int k) const {
  if (delta <= 0 || k < min)
    return false;
  const int rem = k % delta;
  return !rem || k - rem >= min;
}
bool FastPRTester::ReductGenerator::ElasticModulo::used_from (int k) const {
  if (delta <= 0 || k > max)
    return false;
  const int rem = k - (k % delta);
  return !rem || k + rem <= max;
}

bool FastPRTester::ReductGenerator::ElasticModulo::intermediate_check_fork (
    int k) const {
  if (delta <= 0 || k + 2 < min)
    return false;
  if (k + 2 >= max || k < 0) // expansion must include the source clause
    return false;
  if (!k) // special case for the positive reduct
    return true;
  return ((k - min + 2) % delta) == 0;
}

bool FastPRTester::ReductGenerator::ElasticModulo::intermediate_check_join (
    int k) const {
  if (delta <= 0 || k <= 0)
    return false;
  if (k == 1) // special case for the positive reduct
    return true;
  if (k == 2)
    return false;
  return intermediate_check_fork (k - 2);
}

bool FastPRTester::ReductGenerator::ElasticModulo::lambda_expanding (
    int k) const {
  return k < max - 1;
}

FastPRTester::ReductGenerator::ElasticModulo::ElasticModulo ()
    : current (-1), delta (0), min (1), max (MAX_K) {}

bool FastPRTester::ReductGenerator::filter_clause (
    const vector<int> &untouched) {
  if (!filter_solver)
    return false;
  PRSTATS_SCOPE (filter_clause);
  if (filter_solver->inconsistent ())
    return true;
  for (int lit : untouched)
    filter_solver->assume (-lit);
  int res = 0;
  if (!m_filtering_effort)
    res = filter_solver->propagate ();
  else {
    if (m_filtering_effort > 0)
      filter_solver->limit ("decisions", m_filtering_effort);
    res = filter_solver->solve ();
  }
  filter_solver->reset_assumptions ();
  return res == 20;
}

void FastPRTester::ReductGenerator::clear () {
  for (int i = 0; i < 2; i++)
    if (m_inners[i])
      delete_inner (i);
  delete solver;
  delete filter_solver;
  solver = nullptr;
  filter_solver = nullptr;
  candidate.clear ();
  int max_var = m_lambda.size ();
  m_lambda.clear ();
  m_lambda.resize (max_var, false);
  delete witness;
  witness = nullptr;
}

vector<int> *FastPRTester::ReductGenerator::pass_witness () {
  auto res = witness;
  witness = nullptr;
  return res;
}

void FastPRTester::ReductGenerator::print_stats (double BFS_time) {
#ifdef PRSTATS
  PRSTATS_REPORT_SECTION ("ReductGenerator");
  PRSTATS_REPORT_LINE ("init", stats._init, "seconds");
  PRSTATS_REPORT_LINE_PERCENTAGE ("test", stats._test, "seconds",
                                  percentage (stats._test, BFS_time),
                                  "BFS time");
  PRSTATS_REPORT_LINE_PERCENTAGE ("operator()", stats._operator, "seconds",
                                  percentage (stats._operator, BFS_time),
                                  "BFS time");
  PRSTATS_REPORT_LINE_PERCENTAGE (
      "filter_clause", stats._filter_clause, "seconds",
      percentage (stats._filter_clause, BFS_time), "BFS time");
#endif
}

FastPRTester::FastPRTester ()
    : m_pos_watch (), m_neg_watch (), m_seen_var_stamp (),
      m_seen_var_bits (), m_max_var (0), m_clause_stamp (1),
      m_var_stamp (1), m_max_id (0), m_dead (0), m_pr_test_time_limit (0),
      m_reduct_generator (this) {
  memset (&stats, 0, sizeof (stats));
}

FastPRTester::~FastPRTester () {}

Clause *FastPRTester::new_clause (const vector<int> &literals, int64_t id) {
  Clause *res = new Clause ();
  res->next = 0;
  res->id = id;
  res->alive = true;
  res->original = true;
  res->stamp = m_clause_stamp;
  int max_var = 0;
  for (int lit : literals) {
    max_var = max (max_var, abs (lit));
    res->literals.push_back (lit);
  }
  enlarge_vars (max_var);
  return res;
}

void FastPRTester::take_clause (const vector<int> &literals, int64_t id,
                                bool original) {
  PRSTATS_SCOPE (take_clause);
  assert (!m_clauses.find (id));

  Clause *c = new_clause (literals, id);
  c->original = original;
  m_clauses.insert (c);
  stats.clause_additions++;

  PRLOG (2, "Taking clause: ", *c, "\n");

  const int neighbor_stamp = create_new_clause_stamp ();
  const int var_stamp = create_new_var_stamp ();

  // Connect the clause to its neighbors
  for (int lit : *c) {
    const int idx = abs (lit);
    assert (idx);

    if (m_seen_var_stamp[idx] != var_stamp) {
      m_seen_var_stamp[idx] = var_stamp;
      m_seen_var_bits[idx] = 0;
    }
    const unsigned char sign_bit = (lit > 0) ? 1u : 2u;
    if (m_seen_var_bits[idx] & sign_bit)
      continue;
    m_seen_var_bits[idx] |= sign_bit;

    assert ((unsigned int) idx < m_neg_watch.size ());
    assert ((unsigned int) idx < m_pos_watch.size ());
    assert (lit);

    const auto &comp = (lit > 0) ? m_neg_watch[idx] : m_pos_watch[idx];
    for (Clause *other_clause : comp) {
      assert (other_clause);
      if (!other_clause->alive || other_clause->stamp == neighbor_stamp)
        continue;
      other_clause->stamp = neighbor_stamp;
      c->neighbors.push_back (other_clause);
      other_clause->neighbors.push_back (c);
    }
  }

  // Watch the clause
  for (int lit : *c) {
    const int idx = abs (lit);
    assert (idx);

    if (m_seen_var_stamp[idx] != var_stamp) {
      m_seen_var_stamp[idx] = var_stamp;
      m_seen_var_bits[idx] = 0;
    }
    const unsigned char insBit = (lit > 0) ? 4u : 8u;
    if (m_seen_var_bits[idx] & insBit)
      continue;
    m_seen_var_bits[idx] |= insBit;

    if (lit > 0)
      m_pos_watch[idx].push_back (c);
    else
      m_neg_watch[idx].push_back (c);
  }
}

void FastPRTester::leave_clause (int64_t id) {
  PRSTATS_SCOPE (leave_clause);
  stats.clause_deletions++;

  Clause *c = m_clauses[id];
  assert (c);
  assert (c->id == id);
  assert (c->alive);

  {
    const vector<Clause *> &nbrs = c->neighbors;
    for (Clause *nbr : nbrs) {
      assert (nbr->id < id); // neighbor must be older
      assert (!nbr->neighbors.empty ());
      assert (nbr->neighbors.back () == c); // LIFO invariant
      nbr->neighbors.pop_back ();
    }
  }

  const int var_stamp = create_new_var_stamp ();

  for (int lit : *c) {
    const int idx = abs (lit);
    assert (idx);

    if (m_seen_var_stamp[idx] != var_stamp) {
      m_seen_var_stamp[idx] = var_stamp;
      m_seen_var_bits[idx] = 0;
    }

    // Use insertion-bits (4 for +, 8 for -) to ensure we pop only once per
    // sign.
    const unsigned char insBit = (lit > 0) ? 4u : 8u;
    if (m_seen_var_bits[idx] & insBit)
      continue;
    m_seen_var_bits[idx] |= insBit;

    if (lit > 0) {
      assert (!m_pos_watch[idx].empty ());
      assert (m_pos_watch[idx].back () == c);
      m_pos_watch[idx].pop_back ();
    } else {
      assert (!m_neg_watch[idx].empty ());
      assert (m_neg_watch[idx].back () == c);
      m_neg_watch[idx].pop_back ();
    }
  }

  m_clauses.erase (id);
  delete[](char *) c;
}

void FastPRTester::mark_clause_dead (int64_t id) {
  assert (id <= m_max_id);
  Clause *c = m_clauses[id];
  assert (c);
  assert (c->alive);
  c->alive = false;
  m_dead++;
}

void FastPRTester::enlarge_vars (int64_t max_var) {
  if (max_var >= m_max_var) {
    if (m_max_var == 0)
      m_max_var = 1;
    while (m_max_var <= max_var)
      m_max_var *= 2;
    m_pos_watch.resize (m_max_var);
    m_neg_watch.resize (m_max_var);
    m_seen_var_stamp.resize (m_max_var, 0);
    m_seen_var_bits.resize (m_max_var, 0);
    m_reduct_generator.resize (m_max_var);
  }
}

int FastPRTester::BFS (int64_t start_id, Visitor &visitor) {
  PRSTATS_SCOPE (BFS);

  const int visit_stamp = create_new_clause_stamp ();

  vector<Clause *> frontier, next_frontier;

  const auto &source = m_clauses[start_id];
  assert (source && source->alive);
  source->stamp = visit_stamp;

  REPORT_BFS_ITERATION (0, 0);

#ifdef PRLOGGING
  PRLOG (2, "   ", *source);
#endif

  if (!visitor.iterate () || !visitor (source)) {
    PRLOG (2, "\n");
    REPORT_MAIN_INCONSISTENT (0);
    REPORT_BFS_ABORTED (0);
    return GENERATOR_INCONSISTENT;
  } else {
    PRLOG (2, "\n");
  }

  frontier.push_back (source);

  // TODO: Consider swapping adjacency list such that the seen neighbors are
  // at the end of the list.

  // Main BFS loop.
  int depth = 0;
  while (depth++, visitor.iterate ()) {

    REPORT_BFS_ITERATION (depth, frontier.size ());

    if (frontier.empty ()) {
      PRLOG (1, "BFS terminated early due to empty frontier\n");
      REPORT_BFS_TERMINATED (depth);
      return visitor.terminate (true) ? depth : GENERATOR_FAILURE;
    }

    next_frontier.clear ();
    for (Clause *c : frontier) {
      assert (c);
      for (Clause *neighbor : c->neighbors) {
        assert (neighbor);
        if (!neighbor->alive || neighbor->stamp == visit_stamp)
          continue;
        neighbor->stamp = visit_stamp;

        PRLOG (2, "   ", *neighbor);

        if (!visitor (neighbor)) {
          // PRLOG (2, "\n");
          // REPORT_MAIN_INCONSISTENT (depth);
          // REPORT_BFS_ABORTED (depth);
          // return GENERATOR_FAILURE;
        }
        PRLOG (2, "\n");
        next_frontier.push_back (neighbor);
      }
    }

    frontier.swap (next_frontier);
  }

  REPORT_BFS_TERMINATED (depth);
  return visitor.terminate (false) ? depth : GENERATOR_FAILURE;
}

void FastPRTester::set_filtering_effort (int filtering_effort) {
  m_reduct_generator.set_filtering_effort (filtering_effort);
}

int FastPRTester::get_filtering_effort () const {
  return m_reduct_generator.get_filtering_effort ();
}

void FastPRTester::add_original_clause (int64_t id, bool,
                                        const std::vector<int> &clause,
                                        bool) {
  if (id > m_max_id)
    m_max_id = id;
  take_clause (clause, id, true /* original */);
  assert (m_clauses[id]);
}

void FastPRTester::add_derived_clause (int64_t id, bool, int,
                                       const std::vector<int> &clause,
                                       const std::vector<int64_t> &) {
  if (id > m_max_id)
    m_max_id = id;
  take_clause (clause, id, false /* derived */);
}

void FastPRTester::delete_clause (int64_t id, bool,
                                  const std::vector<int> &) {
  assert (id <= m_max_id);
  mark_clause_dead (id);
}

vector<int> *FastPRTester::PR_test (const vector<int> &candidate,
                                    int &min_k, int max_k, bool filtering,
                                    int elastic_modulo) {
  PRSTATS_SCOPE (PR_test);

  REPORT_PR_TEST_BEGIN;

  if (candidate.empty ()) {
    assert (false && "candidate is empty!?");
    return nullptr;
  }

  if (max_k > MAX_K) {
    assert (false &&
            "max_k is too large, skipping PR test - it can be relaxed but "
            "need to be careful from overflows however");
    return nullptr;
  }

  m_reduct_generator.clear ();

  m_reduct_generator.set_elastic_modulo (elastic_modulo, min_k, max_k);

  m_reduct_generator.init (candidate, filtering);

  if ((double) m_dead > (double) m_clauses.size () * FLUSH_THRESHOLD)
    flush ();

  int64_t new_id = m_max_id + 1;
  take_clause (candidate, new_id);

  min_k = BFS (new_id, m_reduct_generator);

  leave_clause (new_id);

  auto *witness = m_reduct_generator.pass_witness ();

  assert (witness || min_k == GENERATOR_FAILURE ||
          min_k == GENERATOR_INCONSISTENT);

  stats.num_tested++;
  if (witness) {
    stats.num_tested_succeeded++;
    assert (min_k > 0);
    stats.generalization_diameter =
        max (stats.generalization_diameter, (uint64_t) min_k);
  }

  return witness;
}

vector<int> *FastPRTester::PR_test (FastPRTesterState &state,
                                    const vector<int> &candidate) {
  set_filtering_effort (state.filtering_effort);
  return PR_test (candidate, state.min_k, state.max_k, state.filtering,
                  state.elastic_modulo);
}

void FastPRTester::dump_data_structures () const {
#ifdef PRLOGGING
  PRLOG (2, "m_clauses: %zu\n", m_clauses.size ());
  FOR_EACH_CLAUSE (m_clauses, c)
  PRLOG (2, "  ", c->id, ": ", *c, "\n");
  PRLOG (2, "m_pos_watch: %zu\n", m_pos_watch.size ());
  for (unsigned int i = 0; i < m_pos_watch.size (); ++i) {
    for (Clause *c : m_pos_watch[i]) {
      PRLOG (2, "    ", c->id, ": ", *c, "\n");
    }
  }
  PRLOG (2, "m_neg_watch: %zu\n", m_neg_watch.size ());
  for (unsigned int i = 0; i < m_neg_watch.size (); ++i) {
    for (Clause *c : m_neg_watch[i]) {
      PRLOG (2, "    ", c->id, ": ", *c, "\n");
    }
  }
#endif
}

double FastPRTester::success_rate () const {
  return (double) stats.num_tested_succeeded / (double) stats.num_tested;
}

void FastPRTester::flush () {
  if (!m_dead)
    return;

  PRSTATS_SCOPE (flush);

  for (size_t k = 0; k < m_pos_watch.size (); k++) {
    auto &watch = m_pos_watch[k];
    size_t i = 0, j = 0;
    while (i < watch.size ()) {
      watch[j] = watch[i++];
      if (watch[j]->alive)
        j++;
    }
    watch.resize (j);
  }
  for (size_t k = 0; k < m_neg_watch.size (); k++) {
    auto &watch = m_neg_watch[k];
    size_t i = 0, j = 0;
    while (i < watch.size ()) {
      watch[j] = watch[i++];
      if (watch[j]->alive)
        j++;
    }
    watch.resize (j);
  }

  int64_t num_dead = 0;
  Clause *garbage = nullptr, *garbage_chain = nullptr;

  // TODO: Compute new max_id on the fly
  for (uint64_t i = 0; i < m_clauses.size_clauses; i++) {
    Clause *c = m_clauses.m_data[i], *alive_chain = nullptr;
    m_clauses.m_data[i] = nullptr;
    while (c) {
      if (c->alive) {
        if (!alive_chain) {
          m_clauses.m_data[i] = c;
          alive_chain = c;
        } else {
          alive_chain->next = c;
          alive_chain = c;
        }
        auto &neighborhood = c->neighbors;
        size_t j = 0, k = 0, neighbors_size = neighborhood.size ();
        while (j < neighbors_size) {
          neighborhood[k] = neighborhood[j++];
          if (neighborhood[k]->alive)
            k++;
        }
        neighborhood.resize (k);
        c = c->next;
        alive_chain->next = nullptr;
      } else {
        if (!garbage_chain) {
          garbage = garbage_chain = c;
        } else {
          garbage->next = c;
          garbage = c;
        }
        assert (garbage);
        c = c->next;
        garbage->next = nullptr;
        num_dead++;
      }
    }
  }

  assert (num_dead == m_dead);
  m_clauses.num_clauses -= num_dead;
  while (garbage_chain) {
    Clause *dead = garbage_chain;
    garbage_chain = garbage_chain->next;
    delete[](char *) dead;
  }
  stats.clause_deletions += num_dead;

  REPORT_FLUSH_DEAD_CLAUSES (num_dead, m_clauses.num_clauses + num_dead);
  m_dead = 0;
}

void FastPRTester::print_stats () {
#ifdef PRSTATS
  // m_reduct_generator.print_stats (stats._BFS);
  // m_clauses.print_stats ();
  PRSTATS_REPORT_SECTION ("FastPRTester");
  PRSTATS_REPORT_LINE ("take_clause", stats._take_clause, "seconds");
  PRSTATS_REPORT_LINE("BFS", stats._BFS, "seconds");
  PRSTATS_REPORT_LINE ("leave_clause", stats._leave_clause, "seconds");
  PRSTATS_REPORT_LINE ("flush", stats._flush, "seconds");
  PRSTATS_REPORT_LINE ("PR_test", stats._PR_test, "seconds");
  PRSTATS_REPORT_LINE ("Clause additions", stats.clause_additions,
                       "clauses");
  PRSTATS_REPORT_LINE ("Clause deletions", stats.clause_deletions,
                       "clauses");
  PRSTATS_REPORT_LINE ("Generalization diameter",
                       stats.generalization_diameter, "");
  PRSTATS_REPORT_LINE_PERCENTAGE (
      "Successful tests", stats.num_tested_succeeded, "tests",
      percentage (stats.num_tested_succeeded, stats.num_tested),
      "total tests");
  PRSTATS_REPORT_LINE ("Total performed tests", stats.num_tested, "tests");
#endif
}

} // namespace PropagationRedundancy