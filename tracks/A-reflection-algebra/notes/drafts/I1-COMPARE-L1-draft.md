# I1-COMPARE-L1 (draft): term comparison past S, cofinal in L(1)

2026-12-14 · Claude subagent (Lean), Candidate A, component 6. Follows A-R1019 (InF5, S) and
A-R1024 (transfinite Veblen codes, L(1)). New files only:
`lean/LogicUnity/CrossRepo/DeepTermCompare6{,Arith,Tapes,Copy}.lean` (1,296 lines; each
checked with `lake env lean` and built as a module; `#print axioms` = propext,
Classical.choice, Quot.sound; no `sorry`, no `native_decide`).

## Results

**1. InF5 pointed at the new codes (PROVED, `DeepTermCompare6.lean`).** `nf6 = ofFin ∘ nf5c`.
`nf6_spec`, `cmp6_spec`, `cmp6_rank`, `cmp6_eq_cmp5` (agrees with A-R1019's comparator),
closure `move_inF6`/`lim_inF6` (inherited), `cofinal6`/`cofinal6_code` for transfinite codes,
`acc_code_of_acc_rows6`, `wo_S_of_bare_ranked6`: if every `root (bareUnit d)` has a well-founded
call tree, the transfinite code order is well-founded on every code of value below S, with every
called root inside the computable fragment.

**2. Cantor addition on the transfinite codes (PROVED, `DeepTermCompare6Arith.lean`).** `plus`,
`plus_spec` (port of the finitary `plus`).

**3. Past S: the tapes of n pairs (PROVED, `DeepTermCompare6Tapes.lean`).**
* General law (`depths_iff_fixAll`, `least_first`, `supE_eq_first`): for a limit position `P`,
  fixing every depth `D i (ω^·)`, `i < P`, is fixing `ω^·` and every diagonal below `P`; the
  first such point lies above every `y ≤ P` below L(1) (otherwise it would be a positive ordinal
  fixed by all diagonals below itself, below `LV = L(1)`). So `supE P (action 0) y = φ(1@P)(0)`.
* `om_val`: for **every** Items term `i` of value below L(1),
  `(om i).val = φ(1@ω^ω^(i.val))(0)`. Hence `v (n+1) = φ(1@u n)(0)` (`v_succ_eq_sec`) and
  `⨆ v n = ⨆ u n = L(1)` (`iSup_v`, `iSup_u`): exact ranks of the tapes are cofinal in L(1).
* Fragment `InT` (`nfT`): Cantor sums, `om`, `omega` over accepted terms; units, markers and
  copy heads from `InF6`. `nfT_spec`, `cmpT_spec`, `cmpT_rank`, `inF6_inT`; tapes and their roots
  are in it with explicit codes `vC` (`vC (n+1) = atom [(ω^ω^(vC n), 1)] 0`);
  `tapes_cofinal_code`: every normal form is `less` than the code of some tape root.
* Transfer at L(1): `acc_code_of_acc_rows_semT` (any root), **`wo_L1_of_tapes_ranked`**: if every
  tape root `root (oms n)` has a well-founded call tree, the executable order on the whole
  notation below L(1) is well-founded; `wo_L1` closes it with `Term.rank`.

**4. Copy heads with nodes under them (PROVED, `DeepTermCompare6Copy.lean`).**
* `nextFix P y`: executable; `nextFix_spec`: the code of the least point of `φ(1@P)` above `y`
  (node `ω^e·n+r` defers to `e`; atom with head position below `P` defers to its largest
  component, by `absorb`; a point `φ(1@P)(ι)` or a fixed point gives `φ(1@P)(ι+1)`).
* `copyUnit_least`: `unit i (mark nil (copy nil k))` with `k.val ≠ 0` has value the least point
  of `φ(1@ω^(k.val))` above `i.val`.
* Fragment `InU` ⊇ `InT` (`inT_inU`): `nfU_spec`, `cmpU_spec`, `cmpU_rank`, `copy_inU`;
  **`om_move_inU`**: the four-call move of `om i` stays in the fragment.

## Where it stops (the exact obstacle)

Comparison, cofinality and the transfer reach L(1), but the transfer past S is **semantic** (the
cofinality step uses `Move.agree`/`Lim.converges` on arbitrary roots, as A-R1015 at S), not
through a call-closed computable fragment. The computable call-closed fragment still ends at S.

`nested_is_call` / `nested_not_inU` (PROVED, kernel `decide` for the second): the fragment
term `t2 = unit nil (mark nil (copy nil (node k₁ nil)))`, `k₁ = node nil nil`, has a leaf limit
(`Lim.copyLeaf`) whose second approximant `root (unit nil (mark nil (copy (copy nil k₁) k₁))))`
is called from `root t2` and is not in `InU`. This is no corner case (paper argument, not
formalized): the call tree of the tape with n ≥ 2 pairs reaches such terms. Inside the kids of
the copy unit made from `om (om nil)`, the item `unit nil (mark nil (bareB N))` has calls down to
`unit nil nil`, which moves to `node nil nil`; the leaf limit of the kids `node nil (node nil nil)`
gives `node k₁ nil`, and `copyLeaf` then nests the copy heads. (The tape with one pair stays in
`InF5` plus `om nil` and its copy unit.) The blocking lemma is a **copy-forest state of transfinite depth**: the
transfinite analogue of `DeepTermCompare4.CS`/`CInv` together with `VeblenLink`'s calibration
of `it (B (d+1)) α g`, i.e. for `lit γ` (DeepCalibration) and a calibrated `g`:

* one marker, copy chain body (stem `lit γ`, `γ = Σ ω^{a_j}` by `deepStem_lit`): the value is
  the next point of `φ(1@P(γ))` with `P(γ) = γ` for γ finite or limit and `γ+1` otherwise
  (CONJECTURE in this form; it needs "fixed points of `D β (ω^·)` = points fixed by `ω^·` and all
  diagonals up to and including β"; only `⊆ FixAll β` (`D_fix_closed`) and `⊇ FixAll (β+1)`
  (`first_fix`, `D_le_sec`) are proved). `nextFix` already computes that value.
* node-headed copy bodies (`Move.copy` turns `copy b nil` into `node b s`): `it (lit γ) (ω^v)`
  needs the next point of `Sec P F c` for coefficients `c > 1` (a `nextPt P c y`, `nextFix`
  generalized), and then mixed markers and tails: Klammersymbol states with several entries
  and a computable next-value over them (transfinite `nextK`/`iotaK`/`normA`).

Highest ordinal reached by the call-closed computable fragment: S (unchanged). Highest reached
by the computable comparison with values cofinal: L(1) (tapes). Transfer to L(1): PROVED via the
semantic route only.

## Not reached

Part 2 (linearity of the transfinite `less` by syntax alone, as `FiniteArityVeblenOrder` below
S): not attempted.
