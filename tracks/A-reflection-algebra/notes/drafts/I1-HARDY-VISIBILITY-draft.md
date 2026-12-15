# Hardy visibility (moving sweep, lemma L1) — draft

2026-12-15 · one session, from `I1-MOVING-SWEEP-draft.md` §3 L1. Head at writing: `444fa3d`.
New Lean only: `lean/LogicUnity/CrossRepo/HardyVisibility.lean`, `HardyVisibilityValid.lean`,
`HardyVisibilityStd.lean` (1139 lines; `lake build LogicUnity.CrossRepo.HardyVisibilityStd`
succeeds; no `sorry`, no `native_decide`; every `#print axioms` = `propext, Classical.choice,
Quot.sound`). No existing file edited. Uncommitted.

Grades: **PROVED** = kernel-checked here; **CONJECTURE** = argued on paper only.

## 0. Result in brief

- **PROVED, all of φ(ω,0), conditional form.** For *any* system of fundamental sequences that
  has the Bachmann property on a region `α < B` and is dominated by the term rule
  (`fs (t3 x) m ≤ t3 (E3 m x)` on limit terms, "Dom"):
  `Top x`, `t3 x < B`, `Computes (pat3 x) m v` ⇒ `H_(t3 x)(m) ≤ v` (`hardy_le_output`).
- **PROVED, unconditionally below ε₁.** The standard Wainer system (ω^(d+1)[n] = ω^d·(n+1),
  ω^c[n] = ω^(c[n]), ε₀[n] = ω↑↑(n+1)) is a Bachmann system below ε₁ (`Std.bachmann`), and
  `E3` dominates it on every limit term of value < ε₁ (`Std.dom_std`). Hence
  `hardy_visibility_eps1`: `H_(t3 x)(m) ≤ f(pat3 x, m)` for every `Top x` with `t3 x < ε₁`.
  This covers the halting fragment ε₀·ω^ω and more.
- **PROVED, side result.** `valid_pat3`: every whole-pattern tape `pat3 x` (`Top x`) is a valid
  BLP (`RawBLPWellFormed.Valid`). This was not in the repo, and `pow_output_le_F` needs it.
- **PROVED, the F corollary.** `hardy_F_eps1`: for every `H : Leveled`,
  `2^(H_(t3 x)(m)) ≤ sig H (uL (m + (pat3 x).length))` when `t3 x < ε₁`. With total Laver F
  (`hardy_F_of_rank_eps1`): every α < ε₁ is the rank of a valid tape P with
  `2^(H_α(m)) ≤ F(m + |P|)` for all m > 0. This takes Qi's lower bound on Laver's F from below
  ε₀ up to ε₁. It includes H_(ε₀) itself, so if F is total it eventually dominates every
  PA-provably total function.
- **CONJECTURE, the rest up to φ(ω,0).** I found no failing constructor (§3). What is left is
  the Veblen part of the system and the closed forms of unit values. No counterexample
  candidate was found.

Part A of the sweep's plan (f ≥ H^E along `E3`) was not formalized as a separate statement. The
proof goes by direct induction on Qi's computation. The Bachmann descent replaces H^E: a
term-level H^E would need its own monotonicity in m, which is the same Bachmann content.

## 1. The abstract theorem (`HardyVisibility.lean`)

- `hardy fs α n`: H_0 n = n, H_(β+1) n = H_β(n+1), H_λ n = H_(λ[n]) n (Ordinal.limitRecOn).
- `FundSys`: `fs`, a region `B`; for limits λ < B: λ[n] < λ, λ[n] ≤ λ[n+1], and
  **Bachmann** in the form `λ[n] < β < λ`, β limit ⇒ `λ[n] ≤ β[n]` (implied by the classical
  `≤ β[0]` form).
- `reach_of_between`: Bachmann ⇒ every β ∈ [λ[n], λ) descends to λ[n] by n-steps.
- `hardy_facts` (one induction): H_α is monotone in n, and monotone along n-descents.
  `hardy_limit_le`: λ[n] ≤ β < λ ⇒ H_λ(n) ≤ H_β(n).
- `hardy_le_output`, by induction on `Computes`. The raw case of `pat3 x` fixes the term's
  shape (`top_shape`, `case_pat3_*`). In the **successor** case
  H_(α+1)(m) = H_α(m+1) ≤ H_α(g 1) ≤ g 2 ≤ g(2^m) = v (2^m ≥ 2 iterations,
  `input_lt_output`, H monotone). In the **limit** case, `E_pat3` identifies the child, Dom
  gives λ[m] ≤ t3(E3 m x) < λ (`E3_facts`), and `hardy_limit_le` applies. **Transient**:
  `M_pat3`, `val_M3`.
- `Dom S` is the only hypothesis that mentions `E3`.

## 2. Below ε₁ (`HardyVisibilityStd.lean`)

- `Canon α ζ c` := α = ζ + ω^c ∧ ω^c ∣ ζ (the last Cantor term). `exists_canon`,
  `canon_unique` (via `isSuccPrelimit_iff_omega0_dvd`). `fs` is defined by well-founded
  recursion on the canonical pair. `fs_canon` gives α[n] = ζ + (ω^c)[n].
- `fixed_eq_eps0`: below ε₁ the only c with ω^c = c is ε₀ (from `nfp_le_fp`).
- Bachmann (`bachmann`). Write β = ζ + β′, with β′ ∈ ((ω^c)[n], ω^c). The canonical pair of β
  is the one for β′ shifted by ζ (`canon_add`). There are three cases:
  successor exponent (`gap`: a multiple of ω^(c″+1) cannot be passed by adding ω^(c″));
  c = ε₀ (`eps_case`, by induction on n using monotonicity); and a limit exponent below
  its power (`exp_gt` plus induction at c; the sub-case c″ = ε₀ is excluded by `above_eps0`).
- Domination (`dom_std`), by induction on the term.
  `child i (child c' nil)`: (t_i + ω^(t_c'+1))[m] ≤ t_i + ω^(t_c')·(m+1) ≤ t_i + ω^(t_c')·2^m
  (`fs_add_le` handles absorption).
  `child i k`, Lim3 k: by induction on k, through `prin_le_opow_fs`.
  `unit i (child l' d)`: the value is a fixed point of ω^· (`Hier_fixed`, using
  `opow_le_op3`: every forest operator is ≥ ω^·). Below ε₁ it is therefore ε₀. The E3 child is
  ≥ ω↑↑(m+1): from `iter_ge_T` with 2^m ≥ m+1 iterates (d = nil), or from `Hier_ge_T` after
  `E3_child_form` (d ≠ nil).
- Calibration: `fs_omega` (ω[n] = n+1), `hardy_omega` (H_ω(n) = 2n+1), `fs_eps0`.

## 3. Beyond ε₁: what remains (CONJECTURE)

There are two lemmas. Everything else is generic.

1. **(V1) Veblen system.** Extend `fs` at fixed points c = φ(k+1, b) (k < ω):
   φ(k+1,0)[n] = φ(k,·)^(n+1)(0), φ(k+1,b+1)[n] = φ(k,·)^(n+1)(φ(k+1,b)+1),
   φ(k+1,λ)[n] = φ(k+1, λ[n]). Use Mathlib's `invVeblen₁/₂` for the normal form. Bachmann
   should follow the `eps_case`/`above_eps0` template with φ(k,·)-iterates in place of T. I
   expect no new idea, only volume.
2. **(V2) Closed forms at units.** Dom at `unit i (child l' d)` needs the value
   Hier(op l')(ω^(t d))(t i) as φ(k+1, γ) with γ explicit enough to compare γ[m] with
   the index of the E3 child. The repo's ladder (`Hier_closed`, `S_veblen`, `D_succ_eq`,
   `Hier_add`) supplies this for the marker operators D_k. General forests are
   Hier-compositions of D_k, via `Hier_add`.
   - Paper check on the hard-looking cases, all fine because of the 2^m-fold blocks:
     - leaf limit row over markers: D^(2^m)(t_i) ≥ φ(k+1)^(m+1)(φ(k+2,b)+1).
     - t_i = φ(k+2,b) exactly: D_(k+1)(x) = φ(k+1, x·2) > φ(k+1, x+1), via `D_succ_eq` with
       β = x+1.
     - absorbed bases: ε_(β+ω^c) with β < ω^c.
   - Failing constructor: **none found**. `tr`/Hier only enters through M3, which preserves
     the value, and through the operators above.

The sweep's halting fragment ε₀·ω^ω lies inside ε₁, so the second halting alternative is
met and exceeded. The first (all Top x) is reduced to V1+V2.

## 4. Caveats

- H uses the n+1 conventions. With n-conventions the statements shift by one; the 2^m ≥ m+1
  margin absorbs either.
- "Dominates every PA-provably total function" is the standard Hardy/Wainer reading of H_(ε₀)
  [lit, from memory]. It holds only under total F (I3). Nothing here is unconditional about F.
- `lake build` of the new modules also replayed upstream modules that other agents had
  touched. No upstream file was changed.
