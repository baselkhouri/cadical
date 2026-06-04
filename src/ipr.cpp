#include "internal.hpp"

namespace CaDiCaL {

/*------------------------------------------------------------------------*/
// Assign a literal in IPR mode with an optional reason clause.
// No phase saving, no VSIDS/VMTF bump, no external notifications.

void Internal::ipr_assign (int lit, Clause *reason) {
  require_mode (IPR);
  assert (!val (lit));
  const int idx = vidx (lit);
  Var &v = var (idx);
  v.level = level;
  v.trail = (int) trail.size ();
  v.reason = reason;
  num_assigned++;
  if (!level)
    learn_unit_clause (lit);
  set_val (idx, sign (lit));
  assert (val (lit) > 0);
  trail.push_back (lit);
  if (reason)
    LOG (reason, "ipr assign %d implied by", lit);
  else
    LOG ("ipr assign %d @ %d decision", lit, level);
}

/*------------------------------------------------------------------------*/
// BCP for IPR mode. Modelled after propagate.cpp but uses ipr_assign and
// requires IPR mode. Returns false if a conflict is found.

bool Internal::ipr_propagate () {
  require_mode (IPR);
  assert (!conflict);
  START (propagate);
  int64_t before = propagated;

  while (!conflict && propagated != trail.size ()) {

    const int lit = -trail[propagated++];
    LOG ("ipr propagating %d", -lit);
    Watches &ws = watches (lit);

    const const_watch_iterator eow = ws.end ();
    watch_iterator j = ws.begin ();
    const_watch_iterator i = j;

    while (i != eow) {

      const Watch w = *j++ = *i++;
      const signed char b = val (w.blit);

      if (b > 0)
        continue; // blocking literal satisfied

      if (w.binary ()) {
        // For binary clauses: set conflict or assign, then continue.
        if (b < 0)
          conflict = w.clause;
        else
          ipr_assign (w.blit, w.clause);
        continue;
      }

      if (w.clause->garbage) {
        j--;
        continue;
      }

      if (conflict)
        break; // binary conflict already found; stop large-clause scan

      literal_iterator lits = w.clause->begin ();

      // The XOR trick: recovers the other watched literal without a branch.
      const int other = lits[0] ^ lits[1] ^ lit;
      const signed char u = val (other);

      if (u > 0) {
        j[-1].blit = other; // refresh satisfied blit
        continue;
      }

      // Search for a non-false replacement watch.
      const int size = w.clause->size;
      const const_literal_iterator end = lits + size;
      const literal_iterator middle = lits + w.clause->pos;
      literal_iterator k = middle;
      int r = 0;
      signed char sv = -1;

      while (k != end && (sv = val (r = *k)) < 0)
        k++;
      if (sv < 0) {
        k = lits + 2;
        while (k != middle && (sv = val (r = *k)) < 0)
          k++;
      }
      w.clause->pos = k - lits;

      if (sv > 0) {
        j[-1].blit = r; // satisfied replacement
      } else if (!sv) {
        // Unassigned replacement: re-watch on r, drop watch on lit.
        LOG (w.clause, "ipr unwatch %d in", lit);
        lits[0] = other;
        lits[1] = r;
        *k = lit;
        watch_literal (r, lit, w.clause);
        j--;
      } else if (!u) {
        // Unit: other is unassigned, all remaining literals are false.
        j[-1].blit = other;
        ipr_assign (other, w.clause);
      } else {
        // Conflict: both watched literals are false.
        conflict = w.clause;
      }
    }

    if (j != i) {
      while (i != eow)
        *j++ = *i++;
      ws.resize ((size_t) (j - ws.begin ()));
    }
  }

  const int64_t delta = propagated - before;
  stats.propagations.search += delta;
  stats.ipr.propagations += delta;
  if (conflict)
    LOG (conflict, "ipr conflict");
  STOP (propagate);
  return !conflict;
}

/*------------------------------------------------------------------------*/
// Build candidate buckets from the current trail, exactly as in prune().
// Buckets are indexed by partition bucket_id (size = max_partition).
// Only active, non-singleton-partition trail literals are included.
// Each non-empty bucket becomes one IPR pruning candidate.

void Internal::ipr_build_candidates (vector<vector<int>> &buckets) {
  assert (buckets.empty ());

  buckets.resize (max_partition + 1);

  int merge_factor = opts.iprmergefactor;
  auto put_into_bucket = [merge_factor] (int i) {
    return merge_factor <= 1 ? i : (i + merge_factor + 1) / merge_factor;
  };

  constexpr bool exclude_singletons = true;
  const bool exclude_assumptions = assumptions.size ();

  for (int lit : trail) {
    const Partition &p = partition (lit);
    if (exclude_singletons && p.singleton ())
      continue;
    if (exclude_assumptions && p.touches (max_partition))
      continue;
    if (!active (lit) || p.undef ())
      continue;
    assert (put_into_bucket ((int) p.min ()) <= max_partition);
    buckets[put_into_bucket ((int) p.min ())].push_back (-lit);
  }
}

/*------------------------------------------------------------------------*/
// Assigns the negation of each literal in `lits` as a new decision level,
// running BCP after each assignment.
//   val(lit) > 0 : lit already true, cannot assign -lit -> return false
//   val(lit) < 0 : -lit already true, skip
//   val(lit) == 0: push new level, assign -lit, propagate
// Returns false if a conflict is found or a literal cannot be negated.
// On a BCP conflict, `conflict` is set; on val > 0, `conflict` is null.
// Backtracking is the caller's responsibility.

bool Internal::ipr_propagate_negation (const vector<int> &lits) {
  require_mode (IPR);
  assert (!conflict);
  for (int lit : lits) {
    const signed char v = val (lit);
    if (v > 0)
      return false; // lit true; cannot negate (clause already satisfied)
    if (v < 0)
      continue; // -lit already true; skip
    level++;
    control.push_back (Level (-lit, trail.size ()));
    ipr_assign (-lit, 0);
    if (!ipr_propagate ())
      return false; // BCP conflict
  }
  return true;
}

/*------------------------------------------------------------------------*/
// RUP check for the untouched literals of a reduct clause.
// Returns true (filter out) if the untouched part is implied by BCP.

bool Internal::ipr_filter (const vector<int> &untouched, int base_level) {
  require_mode (IPR);

  if (!opts.iprfilter)
    return false;

  START (iprfilter);

  assert (level == base_level);
  assert (!conflict);

  bool res = !ipr_propagate_negation (untouched);

  if (level > base_level)
    backtrack (base_level);
  conflict = 0;

  STOP (iprfilter);
  return res;
}

/*------------------------------------------------------------------------*/
// BFS conflict analysis for IPR-filter conflicts. Derives a learned clause
// from decision literals and adds it to the main clause database.

void Internal::ipr_analyze () {
  require_mode (IPR);
  assert (conflict);

  assert (clause.empty ());
  assert (lrat_chain.empty ());
  assert (analyzed.empty ());

  auto push_true = [&] (int true_lit) {
    assert (val (true_lit) > 0);
    Flags &f = flags (true_lit);
    if (f.seen)
      return;
    f.seen = true;
    analyzed.push_back (true_lit);
  };

  if (lrat)
    lrat_chain.push_back (conflict->id);
  for (int lit : *conflict) {
    assert (val (lit) < 0);
    push_true (-lit);
  }

  for (size_t next = 0; next < analyzed.size (); next++) {
    const int true_lit = analyzed[next];
    const Var &v = var (true_lit);

    if (v.level == 0)
      continue; // fixed fact: excluded from learned clause

    if (!v.reason) {
      // Decision: its FALSE negation goes into the learned clause.
      clause.push_back (-true_lit);
      continue;
    }

    // Propagated: expand reason (skip the implied literal itself).
    if (lrat)
      lrat_chain.push_back (v.reason->id);
    for (int rlit : *v.reason) {
      if (rlit == true_lit)
        continue;
      assert (val (rlit) < 0);
      push_true (-rlit);
    }
  }

  for (int lit : analyzed)
    flags (lit).seen = false;
  analyzed.clear ();

  // Sort descending by level so the two highest-level literals are watched.
  sort (clause.begin (), clause.end (), [this] (int a, int b) {
    return var (a).level > var (b).level;
  });

  backtrack (0), conflict = 0;

  if (clause.empty ())
    learn_empty_clause ();
  else if (clause.size () == 1)
    ipr_assign (clause[0], 0);
  else {
    // With one decision level per literal, LBD == clause.size().
    new_learned_redundant_clause (clause.size ());
  }
  clause.clear ();
  lrat_chain.clear ();
}

/*------------------------------------------------------------------------*/

void Internal::ipr_compute_and_solve_reduct (const vector<int> &candidate, vector<int> &witness) {
  require_mode (IPR);
  assert (witness.empty ());

  START (iprcomputereduct);

  Solver sub;
  sub.reserve (max_var);

  for (int lit : candidate)
    sub.add (lit), mark (lit);
  sub.add (0);

  const int save_level = level;

  vector<int> touched, untouched;
  for (Clause *c : clauses) {
    if (c->redundant)
      continue;

    if (c->garbage)
      continue;

    stats.ipr.reductvisited++;

    touched.clear (), untouched.clear ();
    bool satisfied = false;
    for (int l : *c) {
      auto tmp = marked (l);
      if (tmp == 0)
        untouched.push_back (l);
      else {
        touched.push_back (l);
        satisfied |= tmp < 0;
      }
    }

    if (!satisfied) {
      stats.ipr.reductskipped++;
      continue;
    }

    assert (level == save_level && touched.size ());

    if (ipr_filter (untouched, save_level)) {
      stats.ipr.filtered++;
      continue;
    }

    sub.clause (touched);
    stats.ipr.reductadded++;
    if (sub.inconsistent ())
      break;
  }

  for (int lit : candidate)
    unmark (lit);

  STOP (iprcomputereduct);

  START (iprsubsolve);
  int res = sub.solve ();
  STOP (iprsubsolve);
  stats.ipr.subcalls++;

  if (res == 10) {
    for (int lit : candidate)
      if (sub.val (lit) == lit)
        witness.push_back (lit);
    stats.ipr.subsat++;
  } else
    stats.ipr.subunsat++;
}

/*------------------------------------------------------------------------*/
// Learn a pruning clause from a witness, matching prune_clause ().

void Internal::ipr_learn_clause (const vector<int> &candidate,
                                  const vector<int> &witness) {
  assert (!level);
  if (candidate.size () > 1) {
    clause = candidate;
    Clause *pr_clause = new_clause (false, 0);
    if (external)
      external->check_learned_clause ();
    assert (watching ());
    watch_clause (pr_clause);
    assert (!val (vidx (clause[0])));
    if (proof)
      proof->add_derived_ipr_clause (pr_clause, witness);
    clause.clear ();
  } else {
    assert (candidate.size () == 1);
    assert (!val (vidx (candidate[0])));
    ipr_assign (candidate[0], 0); // but how to pass witness here? well it's obviously the candidate itself
  }

  stats.ipr.pruned++;
  LOG ("ipr pruning clause added");
  report ('U', 2);
}

/*------------------------------------------------------------------------*/

void Internal::ipr_prune () {
  assert (mode & SEARCH);
  START (ipr);
  stats.ipr.runs++;

  vector<vector<int>> buckets;
  ipr_build_candidates (buckets);

  backtrack (), conflict = 0;

  mode = IPR;

  for (int bucket_idx = buckets.size () - 1; bucket_idx >= 0; bucket_idx--) {
    const auto &bucket = buckets[bucket_idx];
    if (bucket.empty ())
      continue;

    stats.ipr.tested++;
    assert (!level && !conflict);

    if (!ipr_propagate ()) {
      learn_empty_clause ();
      break;
    }

    if (!ipr_propagate_negation (bucket)) {
      if (conflict)
        ipr_analyze (); // derives learned RUP clause and backtracks to 0
      else
        backtrack (0); // candidate already satisfied by a level-0 unit
      continue;
    }

    vector<int> witness;
#ifdef DEEP_STATS
    ipr_deep_stats.record_attempt (bucket_idx, (int) bucket.size ());
#endif
    ipr_compute_and_solve_reduct (bucket, witness);

    backtrack (0), conflict = 0;

    if (witness.empty ())
      continue;

#ifdef DEEP_STATS
    ipr_deep_stats.record_success (bucket_idx, (int) bucket.size ());
#endif
    ipr_learn_clause (bucket, witness);
  }

  STOP (ipr);
  mode = SEARCH;
}

bool Internal::ipr_pruning () {

  if (!opts.ipr)
    return false;

  if (max_partition < 2)
    return false;

  if (!level)
    return false;

  if (ipr_counter-- > 0)
    return false;
  ipr_counter = (int) opts.iprinterval - 1;

  return true;
}

} // namespace CaDiCaL
