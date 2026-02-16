#ifndef _prune_defines_hpp_INCLUDED
#define _prune_defines_hpp_INCLUDED

#include <cassert>
#include <chrono>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <vector>

#define PIGEONS 4
#define HOLES 3
#define PIGEON_ID(v) ((abs (v) - 1) / HOLES + 1)
#define HOLE_ID(v) ((abs (v) - 1) % HOLES + 1)
#define VAR_ID(h, p) ((p - 1) * HOLES + h)

namespace PropagationRedundancy {
using namespace std;

/*------------------------------------------------------------------------*/
/* ------------------------------CONFIGURATION--------------------------- */
/*------------------------------------------------------------------------*/

#define PRSTATS
// #define PRREPORTING
#define PRVERBOSITY 0

/*------------------------------------------------------------------------*/
/* ------------------------------PRREPORTING-------------------------------
 */
/*------------------------------------------------------------------------*/

#define COLOR_BRIGHT_BLUE "\033[1;34m"
#define COLOR_BRIGHT_CYAN "\033[1;96m"
#define COLOR_BRIGHT_YELLOW "\033[1;33m"
#define COLOR_BRIGHT_MAGNETA "\033[1;35m"
#define COLOR_BRIGHT_MAGNETA_INTENSE "\033[1;95m"
#define COLOR_BRIGHT_GREEN "\033[1;32m"
#define COLOR_BRIGHT_RED "\033[1;31m"
#define COLOR_RESET "\033[0m"

inline std::ostream &operator<< (std::ostream &os,
                                 const vector<int> &clause) {
  os << "[ ";
  // for (int lit : clause)
  // os << (lit > 0 ? "+" : "-") << "(" << HOLE_ID(lit) << "," <<
  // PIGEON_ID(lit) << ") ";
  for (int lit : clause)
    os << lit << " ";
  os << "]";
  return os;
}

inline double percentage (double value, double total) {
  if (total == 0.0)
    return 0.0;
  return (value / total) * 100.0;
}

#ifdef PRREPORTING
#define REPORT_PR_TEST_BEGIN \
  do { \
    std::cout << COLOR_BRIGHT_MAGNETA << "PR test in range [" \
              << COLOR_BRIGHT_MAGNETA_INTENSE << min_k \
              << COLOR_BRIGHT_MAGNETA << ", " \
              << COLOR_BRIGHT_MAGNETA_INTENSE << max_k \
              << COLOR_BRIGHT_MAGNETA << "] " << COLOR_BRIGHT_MAGNETA \
              << "elastic=" << COLOR_BRIGHT_MAGNETA_INTENSE \
              << elastic_modulo << COLOR_BRIGHT_MAGNETA \
              << " filtering=" << COLOR_BRIGHT_MAGNETA_INTENSE \
              << filtering << COLOR_BRIGHT_MAGNETA \
              << " candidate=" << COLOR_BRIGHT_MAGNETA_INTENSE \
              << candidate << COLOR_BRIGHT_MAGNETA << "\n" \
              << std::flush; \
  } while (0)

#define REPORT_BFS_ITERATION(depth, frontier_size) \
  do { \
    std::cout << COLOR_BRIGHT_BLUE << "BFS[" << COLOR_BRIGHT_CYAN << depth \
              << COLOR_BRIGHT_BLUE << "] " << COLOR_BRIGHT_BLUE \
              << "frontier:" << COLOR_BRIGHT_CYAN << frontier_size \
              << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_BFS_ABORTED(depth) \
  do { \
    std::cout << COLOR_BRIGHT_BLUE << "BFS[" << COLOR_BRIGHT_CYAN << depth \
              << COLOR_BRIGHT_BLUE << "] " << COLOR_BRIGHT_BLUE \
              << "aborted" << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_BFS_TERMINATED(depth) \
  do { \
    std::cout << COLOR_BRIGHT_BLUE << "BFS[" << COLOR_BRIGHT_CYAN << depth \
              << COLOR_BRIGHT_BLUE << "] " << COLOR_BRIGHT_BLUE \
              << "terminated" << COLOR_RESET << std::endl; \
  } while (0)

#define REPORT_TEST_BEGIN \
  do { \
    int tmp = std::max (stats.current_reduct.clauses.traversed, \
                        stats.current_reduct.lambda); \
    int setw_size = 0; \
    while (tmp > 0) { \
      tmp /= 10; \
      setw_size++; \
    }; \
    std::cout << COLOR_BRIGHT_MAGNETA << "    Test[" \
              << COLOR_BRIGHT_MAGNETA_INTENSE << m_prefix << "," \
              << COLOR_BRIGHT_MAGNETA_INTENSE << m_elastic_modulo.current \
              << COLOR_BRIGHT_MAGNETA << "] " << std::endl \
              << "      - clauses traversed: " << std::setw (setw_size) \
              << stats.current_reduct.clauses.traversed << " (" \
              << std::setw (2) << std::setprecision (3) \
              << percentage (stats.current_reduct.clauses.traversed, \
                             m_reducer->m_clauses.num_clauses) \
              << "% of total clauses)" << std::endl \
              << "      - clauses added:     " << std::setw (setw_size) \
              << stats.current_reduct.clauses.added << " (" \
              << std::setw (2) << std::setprecision (3) \
              << percentage (stats.current_reduct.clauses.added, \
                             m_reducer->m_clauses.num_clauses) \
              << "% of total clauses)" << std::endl \
              << "      - clauses filtered:  " << std::setw (setw_size) \
              << stats.current_reduct.clauses.filtered << " (" \
              << std::setw (2) << std::setprecision (3) \
              << percentage (stats.current_reduct.clauses.filtered, \
                             m_reducer->m_clauses.num_clauses) \
              << "% of total clauses)" << std::endl \
              << "      - clauses skipped:   " << std::setw (setw_size) \
              << stats.current_reduct.clauses.skipped << " (" \
              << std::setw (2) << std::setprecision (3) \
              << percentage (stats.current_reduct.clauses.skipped, \
                             m_reducer->m_clauses.num_clauses) \
              << "% of total clauses)" << std::endl \
              << "      - lambda size:       " << std::setw (setw_size) \
              << stats.current_reduct.lambda << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_TEST_END(success) \
  do { \
    auto color = success ? COLOR_BRIGHT_GREEN : COLOR_BRIGHT_RED; \
    std::cout << color << (success ? "succeeded" : "failed") \
              << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_INNER_CREATED(depth) \
  do { \
    std::cout << COLOR_BRIGHT_MAGNETA << "    I[" \
              << COLOR_BRIGHT_MAGNETA_INTENSE << depth << "] " \
              << COLOR_BRIGHT_MAGNETA << " " << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_GENERATOR_INCONSISTENT(g) \
  do { \
    std::cout << COLOR_BRIGHT_MAGNETA << "    " << g->m_prefix << "[" \
              << COLOR_BRIGHT_MAGNETA_INTENSE \
              << g->m_elastic_modulo.current << "]~ " \
              << COLOR_BRIGHT_MAGNETA << " " << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_MAIN_INCONSISTENT(depth) \
  do { \
    std::cout << COLOR_BRIGHT_MAGNETA << "    M[" \
              << COLOR_BRIGHT_MAGNETA_INTENSE << depth << "]~ " \
              << COLOR_BRIGHT_MAGNETA << " " << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#define REPORT_FLUSH_DEAD_CLAUSES(num_dead, total_clauses) \
  do { \
    std::cout << COLOR_BRIGHT_YELLOW << "Flushed " << num_dead \
              << " dead clauses (" << percentage (num_dead, total_clauses) \
              << "% of total clauses) " << COLOR_RESET << std::endl \
              << std::flush; \
  } while (0)

#else

#define REPORT_PR_TEST_BEGIN \
  do { \
  } while (0)
#define REPORT_BFS_ITERATION(...)
#define REPORT_BFS_ABORTED(...)
#define REPORT_BFS_TERMINATED(...)
#define REPORT_TEST_BEGIN
#define REPORT_TEST_END(...)
#define REPORT_INNER_CREATED(...)
#define REPORT_GENERATOR_INCONSISTENT(...)
#define REPORT_MAIN_INCONSISTENT(...)
#define REPORT_FLUSH_DEAD_CLAUSES(...)

#endif

/*------------------------------------------------------------------------*/
/* ------------------------------PRLOGGING---------------------------------
 */
/*------------------------------------------------------------------------*/

#if PRVERBOSITY >= 1
#define PRLOGGING
#endif

#ifdef PRLOGGING

template <typename... Args> inline void log_stream (Args &&...args) {
  (std::cout << ... << std::forward<Args> (args));
}

#define PRLOG(verbosity, ...) \
  do { \
    if ((verbosity) <= PRVERBOSITY) { \
      log_stream (__VA_ARGS__); \
      std::cout << std::flush; \
    } \
  } while (0)

#else
#define PRLOG(verbosity, ...) \
  do { \
  } while (0)
#endif

/*------------------------------------------------------------------------*/
/* --------------------------------PRSTATS---------------------------------
 */
/*------------------------------------------------------------------------*/

struct ScopedTimer {
  using clock = std::chrono::high_resolution_clock;
  clock::time_point start;
  double &aggregate;
  ScopedTimer (double &agg) : aggregate (agg) { start = clock::now (); }
  ~ScopedTimer () {
    auto stop = clock::now ();
    double elapsed =
        std::chrono::duration_cast<std::chrono::duration<double>> (stop -
                                                                   start)
            .count ();
    aggregate += elapsed;
  }
};

#ifdef PRSTATS
#define PRSTATS_SCOPE(VAR, ...) \
  ScopedTimer timer##__LINE__ (stats._##VAR, ##__VA_ARGS__)

// Color codes for terminal output (ANSI escape codes)
#define COLOR_RESET "\033[0m"
#define COLOR_SECTION "\033[1;35m"
#define COLOR_HEADER "\033[1;36m"
#define COLOR_VALUE "\033[1;32m"
#define COLOR_TYPE "\033[0;36m"
#define COLOR_PERCENT "\033[1;33m"
#define COLOR_LINE "\033[90m"

// Macro to declare a new section in statistics printout
#define PRSTATS_REPORT_SECTION(name) \
  do { \
    std::cout << COLOR_LINE \
              << "-------------------------------------------------------" \
                 "------------------------\n" \
              << COLOR_RESET; \
    std::cout << COLOR_SECTION << std::left << std::setw (30) \
              << (std::string (name) + " statistics:") << COLOR_RESET \
              << std::endl; \
    std::cout << COLOR_LINE \
              << "-------------------------------------------------------" \
                 "------------------------\n" \
              << COLOR_RESET; \
  } while (0)

// Macro to report a statistic name and its value and type
#define PRSTATS_REPORT_LINE(name, value, type) \
  std::cout << COLOR_HEADER << "  " << std::left << std::setw (30) \
            << (std::string (name) + ":") << COLOR_VALUE << std::right \
            << std::fixed << std::setprecision (2) << std::setw (12) \
            << value << " " << COLOR_TYPE << type << COLOR_RESET \
            << std::endl;

// Macro to report a statistic name, its value, type, and a percentage of a
// total
#define PRSTATS_REPORT_LINE_PERCENTAGE(name, value, type, percentage, \
                                       percentage_name) \
  std::cout << COLOR_HEADER << "  " << std::left << std::setw (30) \
            << (std::string (name) + ":") << COLOR_VALUE << std::right \
            << std::setw (12) << value << " " << COLOR_TYPE << type \
            << COLOR_PERCENT << " (" << std::fixed \
            << std::setprecision (2) << std::setw (5) << percentage \
            << "% of " << percentage_name << ")" << COLOR_RESET \
            << std::endl;

#else
#define PRSTATS_SCOPE(VAR, ...)
#define PRSTATS_REPORT_SECTION(name)
#define PRSTATS_REPORT_LINE(name, value, type)
#define PRSTATS_REPORT_LINE_PERCENTAGE(name, value, type, percentage, \
                                       percentage_name)
#endif

/*------------------------------------------------------------------------*/
/* ------------------------------CONSTANTS------------------------------- */
/*------------------------------------------------------------------------*/

#define GENERATOR_FAILURE -1
#define GENERATOR_INCONSISTENT -2
#define ELASTIC_MODULO_THRESHOLD 100
#define FLUSH_THRESHOLD 0.75
#define MAX_K (INT_MAX - 100)
#define MIN_K 1

/*------------------------------------------------------------------------*/
/* ------------------------------MACROS---------------------------------- */
/*------------------------------------------------------------------------*/

#define SETUP_NEW_SOLVER(S) \
  do { \
    S = new CaDiCaL::Solver (); \
    S->set ("quiet", 1); \
    S->set ("factor", 0); \
  } while (0)

#define CHECK_PR_AUTO(tester, candidate, min_k, max_k, filtering, witness) \
  do { \
    if (tester.should_use_elastic_modulo ()) { \
      witness = (tester).PR_test (candidate, min_k, max_k, filtering, 1); \
    } else { \
      int up_to_k = min_k; \
      while (!witness && min_k != GENERATOR_INCONSISTENT && \
             up_to_k <= max_k) { \
        min_k = 1; \
        witness = \
            (tester).PR_test (candidate, min_k, up_to_k, filtering, 0); \
        up_to_k++; \
      } \
    } \
  } while (0)

#define CHECK_PR(tester, candidate, min_k, max_k, elastic_modulo, \
                 filtering, witness) \
  do { \
    witness = (tester).PR_test (candidate, min_k, max_k, filtering, \
                                elastic_modulo); \
  } while (0)

#define FOR_EACH_CLAUSE(table, c) \
  for (uint64_t i = 0; i < table.size_clauses; i++) \
    for (Clause *c = table.m_data[i]; c; c = c->next)

/*------------------------------------------------------------------------*/
/* ------------------------------STRUCTS--------------------------------- */
/*------------------------------------------------------------------------*/

struct Clause {
  Clause *next;
  int64_t id;
  uint64_t hash;
  int stamp;
  bool alive, original;
  vector<Clause *> neighbors;
  unsigned size;
  vector<int> literals;
  typedef vector<int>::iterator literal_iterator;
  typedef vector<int>::const_iterator const_literal_iterator;
  literal_iterator begin () { return literals.begin (); }
  literal_iterator end () { return literals.end (); }
  const_literal_iterator begin () const { return literals.begin (); }
  const_literal_iterator end () const { return literals.end (); }
  friend std::ostream &operator<< (std::ostream &os, const Clause &clause) {
    os << "[ ";
    // for (int lit : clause)
    // os << (lit > 0 ? "+" : "-") << "(" << HOLE_ID(lit) << "," <<
    // PIGEON_ID(lit) << ") ";
    for (int lit : clause)
      os << lit << " ";
    os << "]";
    return os;
  }
};

struct ClauseHashTable {
  Clause **m_data;
  size_t num_clauses, size_clauses;
  struct {
    int64_t searches, collisions, insertions;
  } stats;
  static const unsigned num_nonces = 4;
  uint64_t nonces[num_nonces];
  ClauseHashTable ();
  uint64_t reduce_hash (uint64_t hash, uint64_t size);
  uint64_t compute_hash (int64_t id);
  void enlarge_clauses ();
  Clause **find (int64_t id);
  void insert (Clause *clause);
  void erase (int64_t id);
  size_t size () const;
  bool empty () const;
  Clause *operator[] (int64_t id);
  void print_stats () const;
};

struct Visitor {
  virtual bool operator() (const Clause *clause) = 0;
  virtual bool iterate () = 0;
  virtual bool terminate (bool early) = 0;
  virtual ~Visitor () {}
};

}; // namespace PropagationRedundancy

#endif
