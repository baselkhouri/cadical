#include "prune_defines.hpp"

namespace PropagationRedundancy {
using namespace std;

ClauseHashTable::ClauseHashTable ()
    : m_data (nullptr), num_clauses (0), size_clauses (0) {
  // Initialize random number table for hash function.
  //
  uint64_t nonce = 42;
  for (unsigned n = 0; n < num_nonces; n++) {
    nonce *= 6364136223846793005ul;
    nonce += 1442695040888963407ul;
    if (!(nonce & 1))
      nonce++;
    assert (nonce), assert (nonce & 1);
    nonces[n] = nonce;
  }

  memset ((uint8_t *) &stats, 0, sizeof (stats)); // Initialize statistics.
}

uint64_t ClauseHashTable::reduce_hash (uint64_t hash, uint64_t size) {
  assert (size > 0);
  unsigned shift = 32;
  uint64_t res = hash;
  while ((((uint64_t) 1) << shift) > size) {
    res ^= res >> shift;
    shift >>= 1;
  }
  res &= size - 1;
  assert (res < size);
  return res;
}

uint64_t ClauseHashTable::compute_hash (int64_t id) {
  unsigned j = id % num_nonces;
  uint64_t tmp = nonces[j] * id;
  return tmp;
}

void ClauseHashTable::enlarge_clauses () {
  assert (num_clauses == size_clauses);
  const uint64_t new_size_clauses = size_clauses ? 2 * size_clauses : 1;
  Clause **new_clauses;
  new_clauses = new Clause *[new_size_clauses];
  memset (new_clauses, 0, new_size_clauses * sizeof (Clause *));
  // TODO: throw away dead clauses
  for (uint64_t i = 0; i < size_clauses; i++) {
    for (Clause *c = m_data[i], *next; c; c = next) {
      next = c->next;
      const uint64_t h = reduce_hash (c->hash, new_size_clauses);
      c->next = new_clauses[h];
      new_clauses[h] = c;
    }
  }
  delete[] m_data;
  m_data = new_clauses;
  size_clauses = new_size_clauses;
}

Clause **ClauseHashTable::find (int64_t id) {
  stats.searches++;
  if (!num_clauses)
    return nullptr;
  Clause **res, *c;
  const uint64_t hash = compute_hash (id);
  const uint64_t h = reduce_hash (hash, size_clauses);
  for (res = m_data + h; (c = *res); res = &c->next) {
    if (c->id == id)
      return res;
    stats.collisions++;
  }
  return nullptr;
}

void ClauseHashTable::insert (Clause *clause) {
  stats.insertions++;
  if (num_clauses == size_clauses)
    enlarge_clauses ();
  const uint64_t hash = compute_hash (clause->id);
  const uint64_t h = reduce_hash (hash, size_clauses);
  assert (clause && clause->next == nullptr);
  clause->next = m_data[h];
  clause->hash = hash;
  m_data[h] = clause;
  num_clauses++;
}
size_t ClauseHashTable::size () const { return num_clauses; }
bool ClauseHashTable::empty () const { return num_clauses == 0; }
Clause *ClauseHashTable::operator[] (int64_t id) {
  Clause **res = find (id);
  if (!res)
    return nullptr;
  return *res;
}
void ClauseHashTable::erase (int64_t id) {
  stats.searches++;
  Clause **res, *c;
  const uint64_t hash = compute_hash (id);
  const uint64_t h = reduce_hash (hash, size_clauses);
  Clause *prev = nullptr;
  for (res = m_data + h; (c = *res); prev = c, res = &c->next) {
    if (c->id == id)
      break;
    stats.collisions++;
  }
  if (!c)
    return;
  if (prev)
    prev->next = c->next;
  else
    m_data[h] = c->next;
  num_clauses--;
}

void ClauseHashTable::print_stats () const {
#ifdef PRSTATS
  PRSTATS_REPORT_SECTION ("ClauseHashTable");
  PRSTATS_REPORT_LINE ("Number of clauses", size (), "clauses");
  size_t num_lits = 0;
  size_t total_adj = 0;
  FOR_EACH_CLAUSE ((*this), c) {
    num_lits += c->size;
    total_adj += c->neighbors.size ();
  }
  auto average_literals =
      num_clauses == 0 ? 0.0 : (double) num_lits / num_clauses;
  auto average_adjacents_per_clause =
      num_clauses == 0 ? 0.0 : (double) total_adj / num_clauses;
  auto average_adjacents_per_entry =
      size_clauses == 0 ? 0.0 : (double) total_adj / size_clauses;
  PRSTATS_REPORT_LINE ("Average literals per clause", average_literals,
                       "literals");
  PRSTATS_REPORT_LINE ("Average adjacents per clause",
                       average_adjacents_per_clause, "adjacents");
  PRSTATS_REPORT_LINE ("Average adjacents per entry",
                       average_adjacents_per_entry, "adjacents");
  PRSTATS_REPORT_LINE ("insertions", stats.insertions, "insertions");
  PRSTATS_REPORT_LINE ("searches", stats.searches, "searches");
  PRSTATS_REPORT_LINE_PERCENTAGE (
      "collisions", stats.collisions, "collisions",
      percentage (stats.collisions, stats.searches), "searches");
#endif
}

}; // namespace PropagationRedundancy
