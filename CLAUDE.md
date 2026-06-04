## Git Safety Rule — Save Before Editing

Before applying ANY code changes to files in this project, follow this protocol:

1. Run `git status` to check for local uncommitted changes
2. If there are uncommitted changes (modified, added, or deleted files):
   a. Run `git add -A` to stage all local changes
   b. Write a short paragraph (2–4 sentences) summarizing what the local changes appear
      to be about — inferred from the filenames and diffs. Use this as the commit message body.
   c. Commit with the format:
      ```
      save work

      <short paragraph describing what the local changes were about>
      ```
3. Verify the working tree is clean (`git status` shows nothing to commit)
4. Only then proceed with the requested changes
5. After completing your changes, commit them with the format:
      ```
      [claude]: <short imperative summary>

      <short paragraph describing what was changed and why>
      ```

This allows clear separation between my local work and Claude's changes in git history.

---

## Code Style

- Follow the existing conventions in the codebase — don't introduce new patterns without asking
- Prefer small, focused commits over large sweeping changes
- If a task touches more than 5 files, pause and confirm the approach before proceeding

---

## Planning Rule

For any non-trivial task (new feature, refactor, bug that spans multiple files):

1. Draft a plan first — list affected files, proposed changes, and any risks
2. Do NOT start implementing until the plan is confirmed
3. Use the phrase "ready to implement" only after the plan has been reviewed

---

## What to Avoid

- Do not auto-install packages without asking first
- Do not delete files without explicit confirmation
- Do not modify `.env`, secrets, or config files unless specifically asked
- Do not change unrelated files while fixing a scoped issue

---

## Project-Specific Context
This is a submodule repository which implements a SAT solvers and is part of a Bounded Model Checker (BMC) project.

This is the CaDiCaL - an open source SAT solver which I'm using to develop a new algorithm/feature that I am devoloping
in my Master's thesis. The new algorithm is called IPR. It is based on the idea of pruning models of the SAT problem by
introducing prunging clauses that preserve satisfiability. I call them IPR clauses. For a clause to be IPR, we must find
it an IPR witness - which witnesses its redundany w.r.t. to the SAT formula in theory. The way I check if a claude
candidate is an IPR is by constructing a reduct formula directly from the current formula in the solver and solving it.
If the reduct is satisfiable, then I extract from it the IPR witness and add the IPR clause to the formula, and otherwise,
if the reduct is unsatisfiable, I conclude that the check failed and the candidate it not an IPR clause.

### Reduct Construction (ipr_compute_and_solve_reduct)

The candidate clause c is a disjunction of negated trail literals: c = {-x1, ..., -xk}.
The corresponding cube α = {x1, ..., xk} (the negation of c) is what we assign in the sub-solver.

For every irredundant, non-garbage clause C in the main formula:
- C is **satisfied by α** if C contains at least one xi (a literal whose negation is in c).
  In code: `satisfied |= (marked(l) < 0)`, i.e., some literal l in C has its negation in c.
- If not satisfied, skip (C is irrelevant to the reduct).
- If satisfied: add to the sub-solver the **touched** part of C — all literals of C whose
  variable appears anywhere in c (regardless of polarity). This includes both literals that
  are in c directly (-xi) and literals whose negation is in c (xi). The untouched part
  (variables not shared with c at all) is excluded from the reduct clause.

If `opts.iprfilter` is on, before adding a satisfied clause we first check whether its
untouched part is already implied by BCP under the current assignment — that is, the
conjunction of the main formula and α. If the untouched part is implied, the clause is
satisfied regardless of the sub-solver's choices for the touched part, so it can be safely
filtered out of the reduct without affecting correctness.

The witness is the subset of c that is set to true in the sub-solver's satisfying assignment.

Please, find ../../CLAUDE.md for additional context.

## Testing
Should be done with the BMC project which is at ../../ relative to this submodule.
You can always test yourself quickly with ~/DS/BMC/build/bmc ~/buffer.aig --start 25 --end 25 --ipr
This submodule is at ~/DS/BMC/solvers/cadical/.

## Building
You can always build the BMC project with cmake --build ~/DS/BMC/build -j32
To configure it for Debug use: cd ~/DS/BMC/; make clean; cmake -S . -B build/ -DCMAKE_BUILD_TYPE=Debug;
To configure it for Release use: cd ~/DS/BMC/; make clean; cmake -S . -B build/ -DCMAKE_BUILD_TYPE=Release;

---

## Notes

- If something is unclear, ask before acting — especially for destructive operations
- Prefer reversible actions over irreversible ones
- When in doubt, do less and confirm
- Interview me when asked for any task to make sure you fully understand my request
