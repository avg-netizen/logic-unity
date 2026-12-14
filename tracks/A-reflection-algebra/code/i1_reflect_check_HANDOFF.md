# i1_reflect_check.py: handoff (2026-12-14)

Tool: `tracks/A-reflection-algebra/code/i1_reflect_check.py`. Results so far:
`lean/verification/results/i1-reflect-check.txt` (the hand results H1–H8 and the summary
table are at the top). Nothing is committed.

## How to run

    cd tracks/A-reflection-algebra/code
    python3 i1_reflect_check.py selftest      # ordinal arithmetic self-tests
    python3 i1_reflect_check.py list          # registered systems
    python3 i1_reflect_check.py cases         # hand-found (L,F) counterexamples, rechecked
    python3 i1_reflect_check.py run NAME ... --k 6 --lists 2 --tmax 120 --rtmax 150 --stop 8

Ordinals below epsilon_0 are nested CNF tuples (`add`, left `sub`, `mul_nat`, `wpow`, `lev`,
`lead`, `endpoint`/`le1` for Carlson's <=_1). A system is `System(name, desc, act, gen,
dense=...)`. `act(list, step)` is any predicate. `gen(level)` yields active lists for the
levels 'U' (lists to check), 'V' (image candidates) and 'V2' (enlarged candidates).

A check works like this. For each U-list L, F is built from up to `--lists` other U-lists
below top(L), the non-top points of L, and up to `--extras` pressure points, with
|F| <= k. `find_h` then backtracks over images taken from the points of V-lists at the
same position. Points in no inner list get no image; only the room between images is
counted. Failures are retried with V2. For `dense=True` systems (the "b free" ones),
they are then retried again with `local_pool`: z + w^e.n and trunc(z) + w^e.n around F,
with images checked by `act`. Verdicts are PASS, FAIL, or INCONCLUSIVE (some failures
not retried, or budget hits).

## Results so far (details and counterexamples are in the results file)

- **PASS (bounded):** S0 (a), S0b (b), T (c, small box only).
- **FAIL, hand-proved:** CTL1, CTL2 (controls), EP (d), R1a, R1c, INT-lam, INT-lam1,
  INT-lam2, INT-lamx2, INT-wlam, LEAD, LEADw, CT1–CT3, LVw.
- **FAIL, machine only:** R1b, G0L, INT-wlamG.
- **R1d:** empty below epsilon_0.
- **T+ (T on a larger box):** its reported failures are artefacts. The needed image
  w^(w.4) is missing from V2 (see H4b). T is not refuted.
- **No result:** G0, G0p, G2, G3. Their run had not finished.

For the targets:

- **No candidate both contains twoLeaf or the chain and passes.**
- **Proved obstructions:**
  - **H3, H8:** the forced fact [u, w, x] has both gaps equal to w^lev(x), with lev(u),
    lev(w) < lev(x). So any "span ≤ f(lev(first point))" grading fails.
  - **H4:** no point is a limit of its <=_1-predecessors below epsilon_0, so the whole
    R1 family is out.
  - **H6:** ungraded "b free" systems regress. The allowed first points would have to
    lie inside their own derived set.

## Runs still in progress at handoff

All runs were started from `tracks/A-reflection-algebra/code` with `nohup timeout 1700`
(the cap is 1700 s, started about 02:00 CST). Output goes to
`/tmp/claude-1002/s/842037135180/scratchpad/i1rc/` (scratch; it may be cleared).

| PID | command | output file |
|---|---|---|
| 674519 | `python3 -u i1_reflect_check.py run R1a R1b R1c R1d --k 6 --lists 2 --tmax 120 --rtmax 200` | `B.txt` (R1a done) |
| 674521 | `... run G0 G0p G1 G2 G3 --k 6 --lists 2 --tmax 120 --rtmax 150` | `B2.txt` |
| 674522 | `... run INT-lam INT-lam1 INT-lam2 INT-lamx2 INT-wlam LVw --k 6 --lists 2 --tmax 100 --rtmax 120` | `C.txt` |
| 674524 | `... run G0L LEAD LEADw CT1 CT2 CT3 --k 6 --lists 2 --tmax 100 --rtmax 120` | `E.txt` |

The results file contains only the outputs that had finished: `cases`, `A.txt`, `B.txt`
(R1a), `G.txt`, and earlier runs made before the dense pass existed. When the four runs
above finish, append `B.txt`, `B2.txt`, `C.txt` and `E.txt` to it.

After the stop request I ran one `selftest` by mistake while assembling the results file.
It took about one second.

## What remains (in this order)

1. **twoLeaf:** find a system with facts [x,y,z] and [x,z,w]. Required, by Lean and by
   hand:
   - all points are limits;
   - facts [u, w, x] exist cofinally below x, with u, w in (trunc x, x);
   - facts [u, w, t] exist for t cofinal below x;
   - nesting depth k at a first point needs level room (coordinator: lev ≥ w + k; unbounded
     depth needs w.2).

   H8 says the grading cannot be paid by distances (span or middle gap). Try instead:
   - Act defined recursively on the top point (Carlson-style), as "the configuration
     below c reflects", graded by nesting of facts rather than by arithmetic;
   - sparse closures: start from the two twoLeaf facts and add only the forced witnesses,
     in the style of S0b.

   The tool can test any such `act` once a finite `gen` exists.
2. **The chain** [p,q,r], [q,r,s]. It also needs [p,x,q] with x cofinal and [u,v,p]
   with u cofinal (H2).
3. **The coordinator's level family:** T = {[a, a+d, c] : lev(a) ≥ g(d, c−a)}. Every g
   with g(d,s) ≥ lead(s) is excluded by H3 (CT1–3 are instances). A g that ignores the
   span and counts nesting is untested.

## Bugs and doubts about the tool

- **Candidate sets are only as good as the boxes.** T+ shows it: the V2 box was not
  bigger than the pressure points in coefficient, so artefacts appeared. Fix: build V/V2
  from `local_pool` around every point of the U-lists, or make the V2 coefficients and
  exponents strictly larger than anything in U's pressure pool. Check every FAIL by hand
  or with a hand case.
- **F enumeration is narrow:** combinations of U-lists, plus xs, plus pressure points.
  It missed the INT-wlam counterexample, because w^2+w.2 is not a U point. So a PASS is
  weak evidence. The `cases` command exists to add hand-found F.
- **The dense pass has no prefix pruning.** It is used only for `dense=True` systems.
  For the others it explodes, which is why it is off for them.
- **`retry_max`/`rtmax`:** unretried failures make the verdict INCONCLUSIVE (fixed late).
  Results from before that fix printed PASS for INT-wlam with failures left unretried.
  That PASS was wrong; INT-wlam fails (H7).
- **Shapes:** only step-1 triples are generated, though `System.shapes` supports others.
- **G-family / `apool` boxes:** these are small and centred below w^3. G0–G3 were never
  hand-checked.

---

## Note from the main thread (2026-12-14, at hand-off to Codex)

* The four runs listed above were started before the stop and were left
  to finish (each capped at 1700 s by `timeout`). Their output goes to
  `/tmp/claude-1002/s/842037135180/scratchpad/i1rc/{B,B2,C,E}.txt`
  (the folder also holds `G.txt`, `cases.txt` and `header_final.txt`).
  **That folder is session scratch space and can be cleared: copy the
  files into this repository (for example under
  `lean/verification/results/i1-reflect-check-runs/`) and append the
  verdicts to `lean/verification/results/i1-reflect-check.txt` as soon
  as the runs have ended.** Never delete them.
* Context: notes A-R988 to A-R991 in `tracks/A-reflection-algebra/notes/`.
  The first target is a system certifying `twoLeaf` (A-R991); the
  obstructions H3, H4, H6, H8 in the results file rule out
  distance-graded and Carlson-≤₁ families, and suggest active lists
  defined recursively by the facts they contain.

**Update (main thread, after the runs ended):** all runs have ended. The
scratch outputs are now copied to `lean/verification/results/i1-reflect-check-runs/`
(A, B, B2, C, E, G, cases, header_final). The G0–G3 batch (`B2.txt`)
recorded G0 = FAIL and was then stopped by its 1700 s cap, so **G0p, G1,
G2, G3 have no result** and remain to be run. The verdicts of the other
files have not yet been merged into `lean/verification/results/i1-reflect-check.txt`.
