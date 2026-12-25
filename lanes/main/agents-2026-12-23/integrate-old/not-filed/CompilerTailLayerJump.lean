import LogicUnity.CrossRepo.DotCompilerOmegaPowerJump
import LogicUnity.CrossRepo.RnSharpTargetBound
import R1Calculator.Correctness

/-!
# Uniform Order-2 Epsilon-Index Jump (`tailLayer` / `uniformJump`) below `ε_(ε₀)`

Addresses the `COMPILER` target in `ROADMAP.md`:
one computable operation `uniformJump (c : ℕ) (a : ONote) : ℕ` taking an exact
order-2 epsilon atom `ExactAtom c β` and a normalized jump-size notation `a`
(`0 ≤ a.repr < ε₀`) and producing an exact order-2 epsilon atom for
`ε_(β + ω ^ a.repr)` whenever `β + ω ^ a.repr < φ(2, 0)`.

Iterating `uniformJump` over the Cantor normal form of any `β < ε₀` yields a
uniform computable exact order-2 compiler for all `ε_β` (`β < ε₀`) and all
notations below `ε_(ε₀)` (advancing the `COMPILER` frontier from `ε_(ω^(ω+1))`
to `ε_(ε₀)`).
-/

namespace LogicUnity.CrossRepo.CompilerTailLayerJump

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnRootsEps RnCodedMinima RnGeneralCoreHierarchy
open RnSerialCalibration RnTopPointUnconditional RnSharpTargetBound
open DotCompilerSerialAll DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse
open DotCompilerEpsilonSuccessor DotCompilerNextBand DotCompilerNextPair
open DotCompilerOmegaLimit DotCompilerFiniteStrip DotCompilerFiniteLevel
open DotCompilerOmegaEndpoint DotCompilerOmegaPowerJump
open EffectiveSelfIndexedEpsilon
open scoped Ordinal

set_option maxRecDepth 2400

private abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

private abbrev r1Rows : Rows := canon (· ≤ 1) false
private theorem hR1 : presents (· ≤ 1) false r1Rows := presents_canon (· ≤ 1) false

/-! ### 0. Pure-`R₁` diagram reflection helpers -/

/-- Equal `{≤, r1Rows 1}` atomic types on the first `N` slots. -/
private def SameType1 (N : ℕ) (u w : ℕ → O) : Prop :=
  ∀ i < N, ∀ j < N, (u i ≤ u j ↔ w i ≤ w j) ∧ (r1Rows 1 (u i) (u j) ↔ r1Rows 1 (w i) (w j))

private abbrev ev1 (p : Mx) (v : ℕ → O) : Prop := p.eval r1Rows (· ≤ 1) false v

private theorem ev1_congr :
    ∀ (p : Mx) (m : ℕ) (u w : ℕ → O), p.inScope m → SameType1 m u w →
      (ev1 p u ↔ ev1 p w)
  | .eqn i j, _, u, w, hs, h => by
      simp only [ev1, OriginalProblems.Patterns.Matrix.eval]
      rw [le_antisymm_iff, le_antisymm_iff, (h i hs.1 j hs.2).1, (h j hs.2 i hs.1).1]
  | .le i j, _, _, _, hs, h => (h i hs.1 j hs.2).1
  | .row k i j, _, u, w, hs, h => by
      simp only [ev1, OriginalProblems.Patterns.Matrix.eval]
      rcases (show k = 0 ∨ k = 1 ∨ 1 < k by omega) with rfl | rfl | hk
      · rw [hR1.1, hR1.1]
        exact and_congr_right fun _ => (h i hs.1 j hs.2).1
      · exact and_congr_right fun _ => (h i hs.1 j hs.2).2
      · have hnk : ¬ k ≤ 1 := by omega
        simp [hnk]
  | .neg p, m, u, w, hs, h => not_congr (ev1_congr p m u w hs h)
  | .conj p q, m, u, w, hs, h =>
      and_congr (ev1_congr p m u w hs.1 h) (ev1_congr q m u w hs.2 h)
  | .add _ _ _, _, _, _, _, _ => by simp [ev1, OriginalProblems.Patterns.Matrix.eval]

private theorem ev1_conjL (v : ℕ → O) : ∀ l : List Mx, ev1 (conjL l) v ↔ ∀ p ∈ l, ev1 p v
  | [] => iff_of_true (le_refl (v 0)) (fun _ h => absurd h List.not_mem_nil)
  | p :: ps => by
      change ev1 p v ∧ ev1 (conjL ps) v ↔ _
      rw [ev1_conjL v ps, List.forall_mem_cons]

private theorem ev1_lit (b : Bool) (p : Mx) (v : ℕ → O) :
    ev1 (lit b p) v ↔ (ev1 p v ↔ b = true) := by
  cases b <;> simp [lit, ev1, OriginalProblems.Patterns.Matrix.eval]

private def cell1 (i j : ℕ) (b : Bool × Bool) : Mx :=
  .conj (lit b.1 (.le i j)) (lit b.2 (.row 1 i j))

private noncomputable def diag1 (N : ℕ) (u : ℕ → O) : Mx :=
  conjL ((pairsN N).map fun (i, j) =>
    cell1 i.1 j.1 (decide (u i.1 ≤ u j.1), decide (r1Rows 1 (u i.1) (u j.1))))

private theorem diag1_scope {N : ℕ} (hN : 0 < N) (u : ℕ → O) : (diag1 N u).inScope N := by
  apply conjL_scope hN
  intro p hp
  rcases List.mem_map.1 hp with ⟨⟨i, j⟩, _, rfl⟩
  exact ⟨lit_scope _ ⟨i.2, j.2⟩, lit_scope _ ⟨i.2, j.2⟩⟩

private theorem ev1_diag1_iff {N : ℕ} (u w : ℕ → O) :
    ev1 (diag1 N u) w ↔ SameType1 N u w := by
  rw [diag1, ev1_conjL]
  constructor
  · intro h i hi j hj
    have hmem := h _ (List.mem_map.2 ⟨(⟨i, hi⟩, ⟨j, hj⟩), mem_pairsN _ _, rfl⟩)
    rcases hmem with ⟨h1, h2⟩
    change ev1 (lit _ _) w at h1 h2
    rw [ev1_lit] at h1 h2
    simp only [ev1, OriginalProblems.Patterns.Matrix.eval, le_refl, true_and,
      decide_eq_true_eq] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · intro h p hp
    rcases List.mem_map.1 hp with ⟨⟨i, j⟩, _, rfl⟩
    refine ⟨?_, ?_⟩
    · change ev1 (lit _ _) w
      rw [ev1_lit]; simp only [ev1, OriginalProblems.Patterns.Matrix.eval, decide_eq_true_eq]
      exact (h i.1 i.2 j.1 j.2).1.symm
    · change ev1 (lit _ _) w
      rw [ev1_lit]
      simp only [ev1, OriginalProblems.Patterns.Matrix.eval, le_refl, true_and, decide_eq_true_eq]
      exact (h i.1 i.2 j.1 j.2).2.symm

/-- Given `r1Rows 1 u v` with parameters `vp` below `u` and witnesses `a` below `v`,
reflects `a` to `a'` below `u` preserving the full `{≤, r1Rows 1}` atomic type with `vp`. -/
private theorem r1_reflect_sameType {u v : O} (huv : r1Rows 1 u v)
    {m n : ℕ} (a : Fin m → O) (ha : ∀ t, a t < v)
    (vp : ℕ → O) (hvp : ∀ i < n, vp i < u) :
    ∃ a' : Fin m → O, (∀ t, a' t < u) ∧
      SameType1 (m + n)
        (fun i => if h : i < m then a ⟨i, h⟩ else vp (i - m))
        (fun i => if h : i < m then a' ⟨i, h⟩ else vp (i - m)) := by
  by_cases hmn : m + n = 0
  · refine ⟨fun t => (by have := t.2; omega : False).elim,
      fun t => (by have := t.2; omega : False).elim,
      fun i hi => (by omega : False).elim⟩
  · let W (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else vp (i - m)
    let p : Mx := .neg (diag1 (m + n) W)
    have hs : p.inScope (m + n) := diag1_scope (by omega) W
    have hkey := ((hR1.2 1 one_pos le_rfl u v).1 huv).2 [m] (by simp) n p (by simpa using hs) vp hvp
    have hsat : ∃ b : Fin m → O, (∀ t, b t < v) ∧ ¬ ev1 p (fun i => if h : i < m then b ⟨i, h⟩ else vp (i - m)) := by
      refine ⟨a, ha, ?_⟩
      change ¬ ¬ ev1 (diag1 (m + n) W) W
      rw [not_not, ev1_diag1_iff]
      exact fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨a', ha', hna'⟩ := hkey.2 hsat
    refine ⟨a', ha', ?_⟩
    have hda' : ev1 (diag1 (m + n) W) (fun i => if h : i < m then a' ⟨i, h⟩ else vp (i - m)) := by
      by_contra h
      exact hna' h
    exact (ev1_diag1_iff W _).1 hda'

/-- Symmetric version for `rows 1 u v` in `R₂`: reflects `a` below `v` into `< u` preserving
the full `{≤, rows 1, rows 2}` atomic type with parameters `vp` below `u`. -/
private theorem r2_row1_reflect_sameType {r : Rows} (hr : presents (· ≤ 2) false r)
    {u v : O} (huv : r 1 u v)
    {m n : ℕ} (a : Fin m → O) (ha : ∀ t, a t < v)
    (vp : ℕ → O) (hvp : ∀ i < n, vp i < u) :
    ∃ a' : Fin m → O, (∀ t, a' t < u) ∧
      SameType r (m + n)
        (fun i => if h : i < m then a ⟨i, h⟩ else vp (i - m))
        (fun i => if h : i < m then a' ⟨i, h⟩ else vp (i - m)) := by
  by_cases hmn : m + n = 0
  · refine ⟨fun t => (by have := t.2; omega : False).elim,
      fun t => (by have := t.2; omega : False).elim,
      fun i hi => (by omega : False).elim⟩
  · let W (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else vp (i - m)
    let p : Mx := .neg (diag (tbl r (m + n) W))
    have hs : p.inScope (m + n) := diag_scope (by omega) _
    have hkey := ((hr.2 1 one_pos (by decide) u v).1 huv).2 [m] (by simp) n p (by simpa using hs) vp hvp
    have hsat : ∃ b : Fin m → O, (∀ t, b t < v) ∧ ¬ ev r p (fun i => if h : i < m then b ⟨i, h⟩ else vp (i - m)) := by
      refine ⟨a, ha, ?_⟩
      change ¬ ¬ ev r (diag (tbl r (m + n) W)) W
      rw [not_not, ev_diag]
    obtain ⟨a', ha', hna'⟩ := hkey.2 hsat
    refine ⟨a', ha', ?_⟩
    have hda' : ev r (diag (tbl r (m + n) W)) (fun i => if h : i < m then a' ⟨i, h⟩ else vp (i - m)) := by
      by_contra h
      exact hna' h
    have htbl := (ev_diag (tbl r (m + n) W) _).1 hda'
    intro i hi j hj
    have hij := congrFun (congrFun htbl ⟨i, hi⟩) ⟨j, hj⟩
    simp only [tbl, Prod.mk.injEq, decide_eq_decide] at hij
    exact ⟨hij.1.symm, hij.2.1.symm, hij.2.2.symm⟩

/-! ### 1. Tail isolation and pure-`R₁` transfer on `(Y, Y + ξ]` for `ξ < ε₀` -/

section TailTransfer

variable {r : Rows} {E : O}
private noncomputable abbrev X (E : O) : O := E * ω
private noncomputable abbrev Y (E : O) : O := E * ω + E

/-- Low-to-tail `rows 1` characterization: for any `0 < w` with `r 1 X (Y + w)` and any `u ≤ Y`,
`r 1 u (Y + w)` holds iff `u ≤ X ∧ r 1 u X`. -/
theorem tail_rowOne_low (hr : presents (· ≤ 2) false r) (D : Data r E) (A : AvoidSupply r E)
    {w u : O} (hw : 0 < w) (xr : r 1 (X E) (Y E + w)) (hu : u ≤ Y E) :
    r 1 u (Y E + w) ↔ u ≤ X E ∧ r 1 u (X E) := by
  have hXY : X E < Y E := lt_add_pos _ D.pos
  have hYw : Y E < Y E + w := lt_add_of_pos_right _ hw
  constructor
  · intro h
    by_cases ux : u ≤ X E
    · exact ⟨ux, RnUpperWitness.rows1_between' hr ux (hXY.le.trans hYw.le) h⟩
    · have xu := lt_of_not_ge ux
      exfalso
      rcases hu.lt_or_eq with uy | rfl
      · have eq := Ordinal.add_sub_cancel_of_le xu.le
        have hd0 : 0 < u - X E := (add_lt_add_iff_left _).1 (by rwa [add_zero, eq])
        have hd : u - X E < E := (add_lt_add_iff_left _).1 (eq ▸ uy)
        apply Data.interior_not_to_end hr D A hd0 hd
        exact eq.symm ▸ RnUpperWitness.rows1_between' hr uy.le hYw.le h
      · have bad : ¬ r 1 (Y E) (Y E + 1) := by
          have hp := pair_of_cover_supply hr D A
          refine RnSigmaExactUnconditional.not_rows1_succ_of_least_rowTwo hr hXY hp ?_
          intro t hxt hty
          have eq := Ordinal.add_sub_cancel_of_le hxt.le
          have h0 : 0 < t - X E := (add_lt_add_iff_left _).1 (by rwa [add_zero, eq])
          have lt : t - X E < E := (add_lt_add_iff_left _).1 (eq ▸ hty)
          exact eq ▸ D.noBefore hr A _ lt h0
        exact bad (RnUpperWitness.rows1_between' hr le_self_add (Order.add_one_le_of_lt hYw) h)
  · rintro ⟨_, h⟩
    exact RnUpperWitness.rows1_trans' hr h xr

/-- Low-to-tail `rows 2` exclusion: no `u ≤ Y` can reach `Y + w` (`w > 0`) in row 2
when `X` has no fork above `Y`. -/
theorem tail_noRowTwo_low (hr : presents (· ≤ 2) false r) (D : Data r E) (A : AvoidSupply r E)
    (nf : ∀ z, X E < z → r 2 (X E) z → z = Y E)
    {w u : O} (hw : 0 < w) (xr : r 1 (X E) (Y E + w)) (hu : u ≤ Y E) :
    ¬ r 2 u (Y E + w) := by
  intro h
  have hYw : Y E < Y E + w := lt_add_of_pos_right _ hw
  obtain ⟨ux, hux⟩ := (tail_rowOne_low hr D A hw xr hu).1 (rows2_rows1 hr h)
  rcases ux.lt_or_eq with q | rfl
  · obtain ⟨k, hk, rfl⟩ := D.reacher_eq hr q le_rfl (D.hYmul_omega u q) q hux
    exact D.root_noRow2 hr hk (hu.trans_lt hYw)
      (fun v hv hvz => RnUpperWitness.rows1_between' hr hv hvz.le (rows2_rows1 hr h)) h
  · exact hYw.ne (nf (Y E + w) ((lt_add_pos _ D.pos).trans hYw) h).symm

/-- Simultaneous pure-`R₁` transfer and row-2 exclusion on `(Y, Y + ξ]` for any `ξ < ε₀`:
1. For all `0 < u ≤ v ≤ ξ`: `r 1 (Y + u) (Y + v) ↔ r1Rows 1 u v`.
2. For all `0 < v ≤ ξ` and all `u < Y + v`: `¬ r 2 u (Y + v)`. -/
theorem tail_pureR1_and_noRowTwo (hr : presents (· ≤ 2) false r) (D : Data r E) (A : AvoidSupply r E)
    (nf : ∀ z, X E < z → r 2 (X E) z → z = Y E)
    {ξ : O} (hξ : ξ < ε₀) (xr : r 1 (X E) (Y E + ξ)) :
    ∀ v ≤ ξ,
      (∀ u, 0 < u → u ≤ v → (r 1 (Y E + u) (Y E + v) ↔ r1Rows 1 u v)) ∧
      (0 < v → ∀ u < Y E + v, ¬ r 2 u (Y E + v)) := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro hvξ
    have hv_eps : v < ε₀ := hvξ.trans_lt hξ
    have xrv : r 1 (X E) (Y E + v) :=
      RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
        ((add_le_add_iff_left _).2 hvξ) xr
    have hlt_r1 : ∀ x < v, ∀ y < v, (r 1 (Y E + x) (Y E + y) ↔ r1Rows 1 x y) := by
      intro x hx y hy
      by_cases hy0 : y = 0
      · subst hy0
        by_cases hx0 : x = 0
        · subst hx0
          simp only [add_zero]
          exact iff_of_true (rows_refl hr one_pos (by decide) _)
            (row_reflexive hR1 one_pos le_rfl _)
        · have hxpos : 0 < x := pos_of_ne_zero hx0
          exact iff_of_false
            (fun h => (lt_add_of_pos_right (Y E) hxpos).not_ge
              (presented_row_le hr (by decide : 1 ≤ 2) (by simpa using h)))
            (fun h => hxpos.not_ge (presented_row_le hR1 le_rfl h))
      · have hypos : 0 < y := pos_of_ne_zero hy0
        by_cases hx0 : x = 0
        · subst hx0
          simp only [add_zero]
          have hxy : r 1 (X E) (Y E + y) :=
            RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
              ((add_le_add_iff_left _).2 (hy.le.trans hvξ)) xr
          refine iff_of_false ?_ ?_
          · intro h
            have hle := ((tail_rowOne_low hr D A hypos hxy le_rfl).1 h).1
            exact (lt_add_pos (X E) D.pos).not_ge hle
          · intro h
            have hr1 := (RnSemanticPresentation.canonical_first_iff 0 y).1 h
            exact hypos.ne' ((R1Calculator.PureR1.R1_zero_iff y).1 hr1)
        · have hxpos : 0 < x := pos_of_ne_zero hx0
          rcases le_or_gt x y with hxy | hyx
          · exact (ih y hy (hy.le.trans hvξ)).1 x hxpos hxy
          · exact iff_of_false
              (fun h => ((add_lt_add_iff_left (Y E)).2 hyx).not_ge
                (presented_row_le hr (by decide : 1 ≤ 2) h))
              (fun h => hyx.not_ge (presented_row_le hR1 le_rfl h))
    have hno2 : 0 < v → ∀ u < Y E + v, ¬ r 2 u (Y E + v) := by
      intro hv0 u huv h2
      by_cases huY : u ≤ Y E
      · exact tail_noRowTwo_low hr D A nf hv0 xrv huY h2
      · have hYu : Y E < u := lt_of_not_ge huY
        apply no_unbounded_pureR1_chains_below_epsilon hv_eps
        intro n
        obtain ⟨f, hf, huf, hedge⟩ :=
          higher_target_late_chains hr (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
            (by decide : 2 ≤ 2) huv h2 n u huv
        have hmono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (fun i => (hedge i).1)
        have hYf (i : Fin (n + 1)) : Y E < f i :=
          hYu.trans (huf.trans_le (hmono.monotone (Fin.zero_le i)))
        have hshift (i : Fin (n + 1)) : Y E + (f i - Y E) = f i :=
          Ordinal.add_sub_cancel_of_le (hYf i).le
        have hbound (i : Fin (n + 1)) : f i - Y E < v := by
          apply (add_lt_add_iff_left (Y E)).1
          rw [hshift]
          exact hf i
        let g : Fin n → O := fun i => f i.castSucc - Y E
        refine ⟨g, ?_, ?_, ?_⟩
        · intro i j hij
          apply (add_lt_add_iff_left (Y E)).1
          change Y E + (f i.castSucc - Y E) < Y E + (f j.castSucc - Y E)
          rw [hshift, hshift]
          exact hmono hij
        · intro i
          exact ⟨pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr (hYf i.castSucc)),
            hbound i.castSucc⟩
        · intro i j hij
          have he := hlt_r1 (g i) (hbound i.castSucc) (g j) (hbound j.castSucc)
          change r 1 (Y E + (f i.castSucc - Y E)) (Y E + (f j.castSucc - Y E)) ↔ _ at he
          rw [hshift, hshift] at he
          exact (RnSemanticPresentation.canonical_first_iff (g i) (g j)).1
            (he.1 (rowOne_chain_all hr (by decide : 1 ≤ 2) f
              (fun k => (hedge k).2) j.castSucc i.castSucc hij))
    refine ⟨?_, hno2⟩
    intro u hu0 huv
    constructor
    · intro hruv
      rw [hR1.2 1 one_pos le_rfl u v]
      refine ⟨huv, ?_⟩
      intro blocks hlen n p hs vp hvp
      match blocks, hlen with
      | [], _ => exact Iff.rfl
      | [m], _ =>
        constructor
        · rintro ⟨a, ha, hna⟩
          exact ⟨a, fun t => (ha t).trans_le huv, hna⟩
        · rintro ⟨a, ha, hna⟩
          let aS (t : Fin m) : O := Y E + a t
          let vpS (i : ℕ) : O := if i < n then Y E + vp i else Y E
          have haS : ∀ t, aS t < Y E + v := fun t => (add_lt_add_iff_left _).2 (ha t)
          have hvpS : ∀ i < n + 1, vpS i < Y E + u := by
            intro i hi
            dsimp [vpS]
            split_ifs with h
            · exact (add_lt_add_iff_left _).2 (hvp i h)
            · exact lt_add_of_pos_right _ hu0
          obtain ⟨b', hb', hst⟩ := r2_row1_reflect_sameType hr hruv aS haS vpS hvpS
          have hYb' : ∀ t : Fin m, Y E ≤ b' t := by
            intro t
            have hle := (hst (m + n) (by omega) t.1 (by omega)).1
            dsimp only at hle
            simp only [dif_neg (show ¬ m + n < m by omega), dif_pos t.2, vpS,
              Nat.add_sub_cancel_left, lt_irrefl, ↓reduceIte, aS] at hle
            exact hle.1 le_self_add
          let a' (t : Fin m) : O := b' t - Y E
          have ha' : ∀ t, a' t < u := fun t => by
            apply (add_lt_add_iff_left (Y E)).1
            rw [Ordinal.add_sub_cancel_of_le (hYb' t)]
            exact hb' t
          refine ⟨a', ha', ?_⟩
          intro hp'
          apply hna
          have hs' : p.inScope (m + n) := by simpa using hs
          refine (ev1_congr p (m + n) _ _ hs' ?_).2 hp'
          intro i hi j hj
          have hst_ij := hst i (by omega) j (by omega)
          dsimp only at hst_ij ⊢
          have hW1 (k : ℕ) (hk : k < m + n) :
              (if h : k < m then aS ⟨k, h⟩ else vpS (k - m)) =
              Y E + (if h : k < m then a ⟨k, h⟩ else vp (k - m)) := by
            by_cases km : k < m
            · simp [aS, km]
            · simp [vpS, km, show k - m < n by omega]
          have hW2 (k : ℕ) (hk : k < m + n) :
              (if h : k < m then b' ⟨k, h⟩ else vpS (k - m)) =
              Y E + (if h : k < m then a' ⟨k, h⟩ else vp (k - m)) := by
            by_cases km : k < m
            · simp only [dif_pos km, a', Ordinal.add_sub_cancel_of_le (hYb' ⟨k, km⟩)]
            · simp [vpS, km, show k - m < n by omega]
          have hlt1 (k : ℕ) (hk : k < m + n) :
              (if h : k < m then a ⟨k, h⟩ else vp (k - m)) < v := by
            by_cases km : k < m
            · simpa [km] using ha ⟨k, km⟩
            · simpa [km] using (hvp (k - m) (by omega)).trans_le huv
          have hlt2 (k : ℕ) (hk : k < m + n) :
              (if h : k < m then a' ⟨k, h⟩ else vp (k - m)) < v := by
            by_cases km : k < m
            · simpa [km] using (ha' ⟨k, km⟩).trans_le huv
            · simpa [km] using (hvp (k - m) (by omega)).trans_le huv
          rw [hW1 i hi, hW1 j hj, hW2 i hi, hW2 j hj] at hst_ij
          refine ⟨?_, ?_⟩
          · exact (add_le_add_iff_left (Y E)).symm.trans (hst_ij.1.trans (add_le_add_iff_left (Y E)))
          · exact (hlt_r1 _ (hlt1 i hi) _ (hlt1 j hj)).symm.trans
              (hst_ij.2.1.trans (hlt_r1 _ (hlt2 i hi) _ (hlt2 j hj)))
      | _ :: _ :: _, hl => exact absurd hl (by simp)
    · intro hr1uv
      rw [hr.2 1 one_pos (by decide : 1 ≤ 2) (Y E + u) (Y E + v)]
      refine ⟨(add_le_add_iff_left _).2 huv, ?_⟩
      intro blocks hlen n p hs vp hvp
      match blocks, hlen with
      | [], _ => exact Iff.rfl
      | [m], _ =>
        constructor
        · rintro ⟨a, ha, hna⟩
          exact ⟨a, fun t => (ha t).trans_le ((add_le_add_iff_left _).2 huv), hna⟩
        · rintro ⟨a, ha, hna⟩
          let haH (t : Fin m) : O := if Y E < a t then a t - Y E else 0
          let hvpH (i : ℕ) : O := if i < n then (if Y E < vp i then vp i - Y E else 0) else 0
          have haH_lt : ∀ t, haH t < v := fun t => by
            dsimp [haH]
            split_ifs with h
            · apply (add_lt_add_iff_left (Y E)).1
              rw [Ordinal.add_sub_cancel_of_le h.le]
              exact ha t
            · exact hu0.trans_le huv
          have hvpH_lt : ∀ i < n + 1, hvpH i < u := fun i hi => by
            dsimp [hvpH]
            split_ifs with h1 h2
            · apply (add_lt_add_iff_left (Y E)).1
              rw [Ordinal.add_sub_cancel_of_le h2.le]
              exact hvp i h1
            · exact hu0
            · exact hu0
          obtain ⟨h', hh', hst1⟩ := r1_reflect_sameType hr1uv haH haH_lt hvpH hvpH_lt
          let a' (t : Fin m) : O := if Y E < a t then Y E + h' t else a t
          have hpos_h' : ∀ t : Fin m, Y E < a t → 0 < h' t := by
            intro t ht
            have h0_lt : 0 < haH t := by
              simp only [haH, if_pos ht]
              exact pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr ht)
            have hle := (hst1 t.1 (by omega) (m + n) (by omega)).1
            dsimp only at hle
            simp only [dif_pos t.2, dif_neg (show ¬ m + n < m by omega), hvpH,
              Nat.add_sub_cancel_left, lt_irrefl, ↓reduceIte] at hle
            exact lt_of_not_ge (fun hle0 => h0_lt.not_ge (hle.2 hle0))
          have ha'_lt : ∀ t, a' t < Y E + u := fun t => by
            dsimp [a']
            split_ifs with h
            · exact (add_lt_add_iff_left _).2 (hh' t)
            · exact (le_of_not_gt h).trans_lt (lt_add_of_pos_right _ hu0)
          refine ⟨a', ha'_lt, ?_⟩
          intro hp'
          apply hna
          have hs' : p.inScope (m + n) := by simpa using hs
          let W1 (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else vp (i - m)
          let W2 (i : ℕ) : O := if h : i < m then a' ⟨i, h⟩ else vp (i - m)
          let H1 (i : ℕ) : O := if h : i < m then haH ⟨i, h⟩ else hvpH (i - m)
          let H2 (i : ℕ) : O := if h : i < m then h' ⟨i, h⟩ else hvpH (i - m)
          have hW_high (i : ℕ) (hi : i < m + n) :
              (W1 i ≤ Y E → W2 i = W1 i) ∧
              (Y E < W1 i → 0 < H1 i ∧ H1 i < v ∧ W1 i = Y E + H1 i ∧
                            0 < H2 i ∧ H2 i < v ∧ W2 i = Y E + H2 i) := by
            by_cases im : i < m
            · simp only [W1, W2, H1, H2, dif_pos im, a', haH]
              refine ⟨fun h => by rw [if_neg (not_lt_of_ge h)], fun h => ?_⟩
              rw [if_pos h, if_pos h]
              have hp1 : 0 < a ⟨i, im⟩ - Y E := pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr h)
              have hlt1 : a ⟨i, im⟩ - Y E < v := by
                apply (add_lt_add_iff_left (Y E)).1
                rw [Ordinal.add_sub_cancel_of_le h.le]; exact ha ⟨i, im⟩
              exact ⟨hp1, hlt1, (Ordinal.add_sub_cancel_of_le h.le).symm,
                hpos_h' ⟨i, im⟩ h, (hh' ⟨i, im⟩).trans_le huv, rfl⟩
            · have hin : i - m < n := by omega
              simp only [W1, W2, H1, H2, dif_neg im, hvpH, if_pos hin]
              refine ⟨fun _ => trivial, fun h => ?_⟩
              rw [if_pos h]
              have hp1 : 0 < vp (i - m) - Y E := pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr h)
              have hlt1 : vp (i - m) - Y E < v := by
                apply (add_lt_add_iff_left (Y E)).1
                rw [Ordinal.add_sub_cancel_of_le h.le]
                exact (hvp (i - m) hin).trans_le ((add_le_add_iff_left _).2 huv)
              exact ⟨hp1, hlt1, (Ordinal.add_sub_cancel_of_le h.le).symm,
                hp1, hlt1, (Ordinal.add_sub_cancel_of_le h.le).symm⟩
          refine (eval_congr hr p (m + n) W1 W2 hs' ?_).2 hp'
          intro i hi j hj
          rcases le_or_gt (W1 i) (Y E) with hiL | hiH <;>
          rcases le_or_gt (W1 j) (Y E) with hjL | hjH
          · rw [(hW_high i hi).1 hiL, (hW_high j hj).1 hjL]
            exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
          · obtain ⟨hp1, hlt1, eq1, hp2, hlt2, eq2⟩ := (hW_high j hj).2 hjH
            rw [(hW_high i hi).1 hiL, eq1, eq2]
            have x1 : r 1 (X E) (Y E + H1 j) :=
              RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                ((add_le_add_iff_left _).2 (hlt1.le.trans hvξ)) xr
            have x2 : r 1 (X E) (Y E + H2 j) :=
              RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                ((add_le_add_iff_left _).2 (hlt2.le.trans hvξ)) xr
            refine ⟨iff_of_true (hiL.trans le_self_add) (hiL.trans le_self_add),
              (tail_rowOne_low hr D A hp1 x1 hiL).trans (tail_rowOne_low hr D A hp2 x2 hiL).symm,
              iff_of_false (tail_noRowTwo_low hr D A nf hp1 x1 hiL)
                (tail_noRowTwo_low hr D A nf hp2 x2 hiL)⟩
          · obtain ⟨hp1, _, eq1, hp2, _, eq2⟩ := (hW_high i hi).2 hiH
            rw [eq1, eq2, (hW_high j hj).1 hjL]
            have h1 : Y E + H1 i > W1 j := hjL.trans_lt (lt_add_of_pos_right _ hp1)
            have h2 : Y E + H2 i > W1 j := hjL.trans_lt (lt_add_of_pos_right _ hp2)
            exact ⟨iff_of_false h1.not_ge h2.not_ge,
              iff_of_false (fun q => h1.not_ge (presented_row_le hr (by decide) q))
                (fun q => h2.not_ge (presented_row_le hr (by decide) q)),
              iff_of_false (fun q => h1.not_ge (presented_row_le hr le_rfl q))
                (fun q => h2.not_ge (presented_row_le hr le_rfl q))⟩
          · obtain ⟨hp1i, hlt1i, eq1i, hp2i, hlt2i, eq2i⟩ := (hW_high i hi).2 hiH
            obtain ⟨hp1j, hlt1j, eq1j, hp2j, hlt2j, eq2j⟩ := (hW_high j hj).2 hjH
            rw [eq1i, eq1j, eq2i, eq2j]
            have hst_ij := hst1 i (by omega) j (by omega)
            have hle_iff : Y E + H1 i ≤ Y E + H1 j ↔ Y E + H2 i ≤ Y E + H2 j :=
              (add_le_add_iff_left (Y E)).trans (hst_ij.1.trans (add_le_add_iff_left (Y E)).symm)
            have hr1_iff : r 1 (Y E + H1 i) (Y E + H1 j) ↔ r 1 (Y E + H2 i) (Y E + H2 j) :=
              (hlt_r1 _ hlt1i _ hlt1j).trans (hst_ij.2.trans (hlt_r1 _ hlt2i _ hlt2j).symm)
            have hr2_iff : r 2 (Y E + H1 i) (Y E + H1 j) ↔ r 2 (Y E + H2 i) (Y E + H2 j) := by
              have hA : r 2 (Y E + H1 i) (Y E + H1 j) ↔ H1 i = H1 j := by
                constructor
                · intro h
                  have hle := (add_le_add_iff_left (Y E)).1 (presented_row_le hr le_rfl h)
                  rcases hle.lt_or_eq with hlt | heq
                  · exact ((ih (H1 j) hlt1j (hlt1j.le.trans hvξ)).2 hp1j _
                      ((add_lt_add_iff_left _).2 hlt) h).elim
                  · exact heq
                · intro heq; rw [heq]; exact rows_refl hr two_pos le_rfl _
              have hB : r 2 (Y E + H2 i) (Y E + H2 j) ↔ H2 i = H2 j := by
                constructor
                · intro h
                  have hle := (add_le_add_iff_left (Y E)).1 (presented_row_le hr le_rfl h)
                  rcases hle.lt_or_eq with hlt | heq
                  · exact ((ih (H2 j) hlt2j (hlt2j.le.trans hvξ)).2 hp2j _
                      ((add_lt_add_iff_left _).2 hlt) h).elim
                  · exact heq
                · intro heq; rw [heq]; exact rows_refl hr two_pos le_rfl _
              rw [hA, hB, le_antisymm_iff, le_antisymm_iff, hst_ij.1, (hst1 j (by omega) i (by omega)).1]
            exact ⟨hle_iff, hr1_iff, hr2_iff⟩
      | _ :: _ :: _, hl => exact absurd hl (by simp)

/-! ### 2. General `ξ`-strip reflection (`strip_lh` and `strip_succ`) -/

/-- Limit-and-`R₁`-jump strip reach: if `lam` is a limit ordinal `< ε₀`, `ξ < ε₀`,
`r1Rows 1 lam ξ`, and `r 1 X (Y + δ)` holds for all `δ < lam`, then `r 1 X (Y + ξ)`. -/
theorem strip_lh (hr : presents (· ≤ 2) false r) (D : Data r E) (A : AvoidSupply r E)
    (nf : ∀ z, X E < z → r 2 (X E) z → z = Y E)
    {lam ξ : O} (hlam : Order.IsSuccLimit lam) (hξ : ξ < ε₀)
    (h1 : r1Rows 1 lam ξ) (hbelow : ∀ δ < lam, r 1 (X E) (Y E + δ)) :
    r 1 (X E) (Y E + ξ) := by
  have hreach_lam : r 1 (X E) (Y E + lam) := by
    have hx : X E < Y E + lam := (lt_add_pos _ D.pos).trans_le le_self_add
    refine Proofs.N61.rowOne_right_at_limit hr (by decide) hx ?_ ?_
    · intro q hq
      exact ⟨q + 1, (isSuccLimit_add (Y E) hlam).succ_lt hq, lt_add_one q⟩
    · intro z h1z h2z
      by_cases h : z ≤ Y E
      · exact RnUpperWitness.rows1_between' hr h1z h
          (by simpa only [add_zero] using hbelow 0 hlam.bot_lt)
      · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_ge h)
        have hd : z - Y E < lam := (add_lt_add_iff_left _).1 (eq ▸ h2z)
        rw [← eq]
        exact hbelow _ hd
  suffices ∀ ξ' ≤ ξ, r 1 (X E) (Y E + ξ') from this ξ le_rfl
  intro ξ'
  induction ξ' using WellFoundedLT.induction with
  | ind ξ' ih =>
    intro hξ'
    rcases le_or_gt ξ' lam with hle | hgt
    · exact RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
        ((add_le_add_iff_left _).2 hle) hreach_lam
    · have hr1_lam_ξ' : r1Rows 1 lam ξ' :=
        rowOne_between hR1 le_rfl hgt.le hξ' h1
      have hXle : X E ≤ Y E + ξ' := le_self_add.trans le_self_add
      rw [hr.2 1 one_pos (by decide : 1 ≤ 2) (X E) (Y E + ξ')]
      refine ⟨hXle, ?_⟩
      intro blocks hlen n p hs vp hvp
      match blocks, hlen with
      | [], _ => exact Iff.rfl
      | [m], _ =>
        constructor
        · rintro ⟨a, ha, hna⟩
          exact ⟨a, fun t => (ha t).trans_le hXle, hna⟩
        · rintro ⟨a, ha, hna⟩
          let haH (t : Fin m) : O := if Y E < a t then a t - Y E else 0
          have haH_lt : ∀ t, haH t < ξ' := fun t => by
            dsimp [haH]
            split_ifs with h
            · apply (add_lt_add_iff_left (Y E)).1
              rw [Ordinal.add_sub_cancel_of_le h.le]
              exact ha t
            · exact hlam.bot_lt.trans hgt
          let vp0 : ℕ → O := fun _ => 0
          have hvp0 : ∀ i < 1, vp0 i < lam := fun _ _ => hlam.bot_lt
          obtain ⟨h', hh', hst1⟩ := r1_reflect_sameType hr1_lam_ξ' haH haH_lt vp0 hvp0
          have hpos_h' : ∀ t : Fin m, Y E < a t → 0 < h' t := by
            intro t ht
            have h0_lt : 0 < haH t := by
              simp only [haH, if_pos ht]
              exact pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr ht)
            have hle := (hst1 t.1 (by omega) m (by omega)).1
            dsimp only at hle
            simp only [dif_pos t.2, dif_neg (show ¬ m < m by omega), vp0] at hle
            exact lt_of_not_ge (fun hle0 => h0_lt.not_ge (hle.2 hle0))
          let δ : O := (Finset.univ.sup h') + 1
          have hδ_lt : δ < lam :=
            hlam.succ_lt ((Finset.sup_lt_iff (show (⊥ : O) < lam from hlam.bot_lt)).2
              (fun t _ => hh' t))
          let μ : O := max (Finset.univ.sup haH) δ
          have hμ_lt : μ < ξ' := by
            refine max_lt ?_ (hδ_lt.trans hgt)
            exact (Finset.sup_lt_iff (show (⊥ : O) < ξ' from hlam.bot_lt.trans hgt)).2
              (fun t _ => haH_lt t)
          have hxrμ : r 1 (X E) (Y E + μ) := ih μ hμ_lt (hμ_lt.le.trans hξ')
          have hTμ := tail_pureR1_and_noRowTwo hr D A nf (hμ_lt.trans (hξ'.trans_lt hξ)) hxrμ
          let a' (t : Fin m) : O := if Y E < a t then Y E + h' t else a t
          have ha'_lt : ∀ t, a' t < Y E + δ := fun t => by
            dsimp [a']
            split_ifs with h
            · exact (add_lt_add_iff_left _).2
                ((Finset.le_sup (f := h') (Finset.mem_univ t)).trans_lt (lt_add_one _))
            · exact (le_of_not_gt h).trans_lt (lt_add_of_pos_right _ (zero_lt_one.trans_le le_add_self))
          have hs' : p.inScope (m + n) := by simpa using hs
          let W1 (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else vp (i - m)
          let W2 (i : ℕ) : O := if h : i < m then a' ⟨i, h⟩ else vp (i - m)
          have hst_r : SameType r (m + n) W1 W2 := by
            intro i hi j hj
            have hlow_vp (k : ℕ) (hk : k < m + n) (hkm : ¬ k < m) : W1 k ≤ Y E := by
              simp only [W1, dif_neg hkm]
              exact (hvp (k - m) (by omega)).le.trans le_self_add
            have hW_case (k : ℕ) (hk : k < m + n) :
                (W1 k ≤ Y E → W2 k = W1 k) ∧
                (Y E < W1 k → ∃ tk : Fin m, k = tk.1 ∧
                  0 < haH tk ∧ haH tk ≤ μ ∧ W1 k = Y E + haH tk ∧
                  0 < h' tk ∧ h' tk ≤ μ ∧ W2 k = Y E + h' tk) := by
              by_cases km : k < m
              · refine ⟨fun h => ?_, fun h => ?_⟩
                · have hle : a ⟨k, km⟩ ≤ Y E := by simpa [W1, km] using h
                  simp [W1, W2, a', km, not_lt_of_ge hle]
                · have ht : Y E < a ⟨k, km⟩ := by simpa [W1, km] using h
                  refine ⟨⟨k, km⟩, rfl, ?_, ?_, ?_, hpos_h' ⟨k, km⟩ ht, ?_, ?_⟩
                  · simp only [haH, if_pos ht]
                    exact pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr ht)
                  · exact (Finset.le_sup (f := haH) (Finset.mem_univ ⟨k, km⟩)).trans (le_max_left _ _)
                  · simp only [W1, dif_pos km, haH, if_pos ht]
                    exact (Ordinal.add_sub_cancel_of_le ht.le).symm
                  · exact ((Finset.le_sup (f := h') (Finset.mem_univ ⟨k, km⟩)).trans
                      (le_self_add)).trans (le_max_right _ _)
                  · simp only [W2, dif_pos km, a', if_pos ht]
              · exact ⟨fun _ => by simp [W1, W2, km], fun h => (h.not_ge (hlow_vp k hk km)).elim⟩
            rcases le_or_gt (W1 i) (Y E) with hiL | hiH <;>
            rcases le_or_gt (W1 j) (Y E) with hjL | hjH
            · rw [(hW_case i hi).1 hiL, (hW_case j hj).1 hjL]
              exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
            · obtain ⟨tj, _, hp1, hle1, eq1, hp2, hle2, eq2⟩ := (hW_case j hj).2 hjH
              rw [(hW_case i hi).1 hiL, eq1, eq2]
              have x1 : r 1 (X E) (Y E + haH tj) :=
                RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                  ((add_le_add_iff_left _).2 hle1) hxrμ
              have x2 : r 1 (X E) (Y E + h' tj) :=
                RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                  ((add_le_add_iff_left _).2 hle2) hxrμ
              refine ⟨iff_of_true (hiL.trans le_self_add) (hiL.trans le_self_add),
                (tail_rowOne_low hr D A hp1 x1 hiL).trans (tail_rowOne_low hr D A hp2 x2 hiL).symm,
                iff_of_false (tail_noRowTwo_low hr D A nf hp1 x1 hiL)
                  (tail_noRowTwo_low hr D A nf hp2 x2 hiL)⟩
            · obtain ⟨ti, _, hp1, _, eq1, hp2, _, eq2⟩ := (hW_case i hi).2 hiH
              rw [eq1, eq2, (hW_case j hj).1 hjL]
              have h1' : W1 j < Y E + haH ti := hjL.trans_lt (lt_add_of_pos_right _ hp1)
              have h2' : W1 j < Y E + h' ti := hjL.trans_lt (lt_add_of_pos_right _ hp2)
              exact ⟨iff_of_false h1'.not_ge h2'.not_ge,
                iff_of_false (fun q => h1'.not_ge (presented_row_le hr (by decide) q))
                  (fun q => h2'.not_ge (presented_row_le hr (by decide) q)),
                iff_of_false (fun q => h1'.not_ge (presented_row_le hr le_rfl q))
                  (fun q => h2'.not_ge (presented_row_le hr le_rfl q))⟩
            · obtain ⟨ti, rfl, hp1i, hle1i, eq1i, hp2i, hle2i, eq2i⟩ := (hW_case i hi).2 hiH
              obtain ⟨tj, rfl, hp1j, hle1j, eq1j, hp2j, hle2j, eq2j⟩ := (hW_case j hj).2 hjH
              rw [eq1i, eq1j, eq2i, eq2j]
              have hst_ij := hst1 ti.1 (by omega) tj.1 (by omega)
              simp only [dif_pos ti.2, dif_pos tj.2] at hst_ij
              have hle_iff : Y E + haH ti ≤ Y E + haH tj ↔ Y E + h' ti ≤ Y E + h' tj :=
                (add_le_add_iff_left (Y E)).trans (hst_ij.1.trans (add_le_add_iff_left (Y E)).symm)
              have hr1_iff : r 1 (Y E + haH ti) (Y E + haH tj) ↔ r 1 (Y E + h' ti) (Y E + h' tj) := by
                rcases le_or_gt (haH ti) (haH tj) with hle1 | hgt1
                · have hle2 : h' ti ≤ h' tj := hst_ij.1.1 hle1
                  exact ((hTμ (haH tj) hle1j).1 _ hp1i hle1).trans
                    (hst_ij.2.trans ((hTμ (h' tj) hle2j).1 _ hp2i hle2).symm)
                · have hgt2 : h' tj < h' ti := lt_of_not_ge (fun h => hgt1.not_ge (hst_ij.1.2 h))
                  exact iff_of_false
                    (fun q => ((add_lt_add_iff_left _).2 hgt1).not_ge
                      (presented_row_le hr (by decide) q))
                    (fun q => ((add_lt_add_iff_left _).2 hgt2).not_ge
                      (presented_row_le hr (by decide) q))
              have hr2_iff : r 2 (Y E + haH ti) (Y E + haH tj) ↔ r 2 (Y E + h' ti) (Y E + h' tj) := by
                have hA : r 2 (Y E + haH ti) (Y E + haH tj) ↔ haH ti = haH tj := by
                  constructor
                  · intro h
                    have hle := (add_le_add_iff_left (Y E)).1 (presented_row_le hr le_rfl h)
                    rcases hle.lt_or_eq with hlt | heq
                    · exact ((hTμ (haH tj) hle1j).2 hp1j _ ((add_lt_add_iff_left _).2 hlt) h).elim
                    · exact heq
                  · intro heq; rw [heq]; exact rows_refl hr two_pos le_rfl _
                have hB : r 2 (Y E + h' ti) (Y E + h' tj) ↔ h' ti = h' tj := by
                  constructor
                  · intro h
                    have hle := (add_le_add_iff_left (Y E)).1 (presented_row_le hr le_rfl h)
                    rcases hle.lt_or_eq with hlt | heq
                    · exact ((hTμ (h' tj) hle2j).2 hp2j _ ((add_lt_add_iff_left _).2 hlt) h).elim
                    · exact heq
                  · intro heq; rw [heq]; exact rows_refl hr two_pos le_rfl _
                have hst_ji := hst1 tj.1 (by omega) ti.1 (by omega)
                simp only [dif_pos ti.2, dif_pos tj.2] at hst_ji
                rw [hA, hB, le_antisymm_iff, le_antisymm_iff, hst_ij.1, hst_ji.1]
              exact ⟨hle_iff, hr1_iff, hr2_iff⟩
          have hna' : ¬ ev r p W2 := fun hp' => hna ((eval_congr hr p (m + n) W1 W2 hs' hst_r).2 hp')
          have hkey := ((hr.2 1 one_pos (by decide) (X E) (Y E + δ)).1 (hbelow δ hδ_lt)).2
            [m] (by simp) n p hs vp hvp
          exact hkey.2 ⟨a', ha'_lt, hna'⟩
      | _ :: _ :: _, hl => exact absurd hl (by simp)

/-- Cofinal smaller native pairs with no-fork and `ξ`-reach (for `ξ < ε₀`). -/
def CofinalReachGen (r : Rows) (E ξ : O) : Prop :=
  ∀ d < E, ∃ e : O, d < e ∧ e < E ∧ Data r e ∧ AvoidSupply r e ∧
    (∀ z, e * ω < z → r 2 (e * ω) z → z = e * ω + e) ∧
    r 1 (e * ω) (e * ω + e + ξ)

private inductive FitsGen (E e : O) (K : ℕ) (ξ : O) : O → Prop
  | low {u : O} : u < E * (K : O) → FitsGen E e K ξ u
  | middle {d : O} : d < e → FitsGen E e K ξ (X E + d)
  | tail {t : O} : t ≤ ξ → FitsGen E e K ξ (Y E + t)

private noncomputable def clipGen (E e : O) (K : ℕ) (u : O) : O :=
  if u < X E then u
  else if u < Y E then E * (K : O) + (e * ω + (u - X E))
  else E * (K : O) + (e * ω + e + (u - Y E))

private theorem clipGen_low (D : Data r E) {e : O} {K : ℕ} {u : O} (h : u < E * (K : O)) :
    clipGen E e K u = u := by
  have hx : u < X E := h.trans (D.mul_nat_lt_omega K)
  simp [clipGen, hx]

private theorem clipGen_middle {e : O} {K : ℕ} {d : O} (hd : d < e) (he : e < E) :
    clipGen E e K (X E + d) = E * (K : O) + (e * ω + d) := by
  have h1 : ¬ X E + d < X E := not_lt_of_ge le_self_add
  have h2 : X E + d < Y E := (add_lt_add_iff_left _).2 (hd.trans he)
  simp [clipGen, h1, h2]

private theorem clipGen_tail {e : O} {K : ℕ} {t : O} :
    clipGen E e K (Y E + t) = E * (K : O) + (e * ω + e + t) := by
  have h1 : ¬ Y E + t < X E := not_lt_of_ge (le_self_add.trans le_self_add)
  have h2 : ¬ Y E + t < Y E := not_lt_of_ge le_self_add
  simp [clipGen, h1, h2]

private theorem clipGen_bound (D : Data r E) {e : O} {K : ℕ} {ξ : O}
    (hr : e * ω + e + ξ < E) {u : O} (hu : FitsGen E e K ξ u) (he : e < E) :
    clipGen E e K u < X E := by
  cases hu with
  | low h =>
    rw [clipGen_low D h]
    exact h.trans (D.mul_nat_lt_omega K)
  | @middle d hd =>
    rw [clipGen_middle hd he]
    have hlt : e * ω + d < E :=
      ((add_lt_add_iff_left _).2 hd).trans_le (le_self_add.trans hr.le)
    calc E * (K : O) + (e * ω + d)
        < E * (K : O) + E := (add_lt_add_iff_left _).2 hlt
      _ = E * ((K + 1 : ℕ) : O) := by rw [Nat.cast_add, Nat.cast_one, mul_add_one]
      _ < X E := D.mul_nat_lt_omega (K + 1)
  | @tail t ht =>
    rw [clipGen_tail]
    have hlt : e * ω + e + t < E :=
      ((add_le_add_iff_left _).2 ht).trans_lt hr
    calc E * (K : O) + (e * ω + e + t)
        < E * (K : O) + E := (add_lt_add_iff_left _).2 hlt
      _ = E * ((K + 1 : ℕ) : O) := by rw [Nat.cast_add, Nat.cast_one, mul_add_one]
      _ < X E := D.mul_nat_lt_omega (K + 1)

/-- General `ξ`-strip successor step (`ξ < ε₀`): if `r 1 X (Y + ξ)` and smaller no-fork
native pairs with `ξ`-reach are cofinal below `E`, then `r 1 X (Y + ξ + 1)`. -/
theorem strip_succ (hr : presents (· ≤ 2) false r)
    (D : Data r E) (A : AvoidSupply r E)
    (nfE : ∀ z, X E < z → r 2 (X E) z → z = Y E)
    {ξ : O} (hξ : ξ < ε₀) (C : CofinalReachGen r E ξ)
    (mul : IsPrincipal (· * ·) E) (hw : ω + 1 < E) (heps : ε₀ ≤ E)
    (hBig : r 1 (X E) (Y E + ξ)) :
    r 1 (X E) (Y E + ξ + 1) := by
  have hXY : X E ≤ Y E + ξ + 1 := le_self_add.trans (le_self_add.trans le_self_add)
  rw [hr.2 1 one_pos (by decide : 1 ≤ 2) (X E) (Y E + ξ + 1)]
  refine ⟨hXY, ?_⟩
  intro blocks hlen n p hs vp hvp
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a, ha, hna⟩
      exact ⟨a, fun t => (ha t).trans_le hXY, hna⟩
    · rintro ⟨a, ha, hna⟩
      let W (i : ℕ) : O := if h : i < m then a ⟨i, h⟩ else vp (i - m)
      have hW : ∀ i < m + n, W i ≤ Y E + ξ := fun i hi => by
        dsimp [W]
        split_ifs with h
        · exact Order.lt_add_one_iff.1 (ha ⟨i, h⟩)
        · exact (hvp _ (by omega)).le.trans (le_self_add.trans le_self_add)
      let low := (Finset.range (m + n)).filter (fun i => W i < X E)
      let mid := (Finset.range (m + n)).filter (fun i => X E ≤ W i ∧ W i < Y E)
      have xl : low.sup W < X E :=
        (Finset.sup_lt_iff (show (⊥ : O) < X E from zero_lt_one.trans D.one_lt_mul_omega)).2
          (fun i hi => (Finset.mem_filter.1 hi).2)
      have xm : mid.sup (fun i => W i - X E) < E :=
        (Finset.sup_lt_iff (show (⊥ : O) < E from D.pos)).2 (fun i hi =>
          sub_lt_of_lt_add' (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2)
      obtain ⟨k, hk⟩ := D.exists_block_above xl
      let K := k + 1
      have hK : 1 ≤ K := by dsimp [K]; omega
      obtain ⟨e, hm, he, De, Ae, nfe, hSmall⟩ := C _ xm
      have hrE : e * ω + e + ξ < E := by
        have h1 : e * ω + e < E := by rw [← mul_add_one]; exact mul he hw
        exact D.ap h1 (hξ.trans_le heps)
      have fits : ∀ i < m + n, FitsGen E e K ξ (W i) := fun i hi => by
        by_cases q : W i < X E
        · exact .low ((Finset.le_sup (f := W)
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, q⟩)).trans_lt hk)
        · by_cases t : W i < Y E
          · have H : W i - X E < e := ((Finset.le_sup (f := fun i => W i - X E))
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, le_of_not_gt q, t⟩)).trans_lt hm
            exact (Ordinal.add_sub_cancel_of_le (le_of_not_gt q)) ▸ FitsGen.middle H
          · have hYle : Y E ≤ W i := le_of_not_gt t
            have ht : W i - Y E ≤ ξ := (add_le_add_iff_left (Y E)).1
              (by rw [Ordinal.add_sub_cancel_of_le hYle]; exact hW i hi)
            exact (Ordinal.add_sub_cancel_of_le hYle) ▸ FitsGen.tail ht
      have hTE := tail_pureR1_and_noRowTwo hr D A nfE hξ hBig
      have hTe := tail_pureR1_and_noRowTwo hr De Ae nfe hξ hSmall
      have hEK_lt_X : E * (K : O) < X E := D.mul_nat_lt_omega K
      have rEY : r 1 (E * (K : O)) (Y E + ξ) :=
        RnUpperWitness.rows1_trans' hr (D.chain_omega hr hK) hBig
      have hCrossTo : ∀ {u y : O}, u < E * (K : O) → E * (K : O) ≤ y → r 1 (E * (K : O)) y →
          (r 1 u y ↔ r 1 u (E * (K : O))) ∧ ¬ r 2 u y := by
        intro u y hu hy ry
        have cmp : r 1 u y ↔ r 1 u (E * (K : O)) :=
          ⟨fun h => RnUpperWitness.rows1_between' hr hu.le hy h,
           fun h => RnUpperWitness.rows1_trans' hr h ry⟩
        refine ⟨cmp, fun h => ?_⟩
        have one := rows2_rows1 hr h
        obtain ⟨j, hj, rfl⟩ := D.reacher_eq hr hu le_rfl (D.hYmul_nat u hu)
          (hu.trans hEK_lt_X) (cmp.1 one)
        exact D.root_noRow2 hr hj (hu.trans_le hy)
          (fun z hz hz' => RnUpperWitness.rows1_between' hr hz hz'.le one) h
      have hCross : ∀ {u z o : O}, u < E * (K : O) → X E ≤ z → z ≤ Y E + ξ → o < E →
          (u ≤ z ↔ u ≤ E * (K : O) + o) ∧
          (r 1 u z ↔ r 1 u (E * (K : O) + o)) ∧
          (r 2 u z ↔ r 2 u (E * (K : O) + o)) := by
        intro u z o hu hz hzY ho
        have r1z := RnUpperWitness.rows1_between' hr (hEK_lt_X.le.trans hz) hzY rEY
        have p := hCrossTo hu (hEK_lt_X.le.trans hz) r1z
        have q := hCrossTo hu le_self_add ((D.blocks hr K hK).2 _ ho)
        exact ⟨iff_of_true ((hu.trans hEK_lt_X).le.trans hz) (hu.le.trans le_self_add),
          p.1.trans q.1.symm, iff_of_false p.2 q.2⟩
      have hShiftAtom : ∀ {x y : O}, 0 < x → x ≤ y →
          (r 1 x y ↔ r 1 (E * (K : O) + x) (E * (K : O) + y)) ∧
          (r 2 x y ↔ r 2 (E * (K : O) + x) (E * (K : O) + y)) := by
        intro x y hx hxy
        have h := D.shift_pos hr hK hx hxy
        exact ⟨h.1.symm, h.2.symm⟩
      have hclip_type : ∀ {u v : O}, FitsGen E e K ξ u → FitsGen E e K ξ v →
          (u ≤ v ↔ clipGen E e K u ≤ clipGen E e K v) ∧
          (r 1 u v ↔ r 1 (clipGen E e K u) (clipGen E e K v)) ∧
          (r 2 u v ↔ r 2 (clipGen E e K u) (clipGen E e K v)) := by
        intro u v hu hv
        have hrev : ∀ {a b a' b' : O}, b < a → b' < a' →
            (a ≤ b ↔ a' ≤ b') ∧ (r 1 a b ↔ r 1 a' b') ∧ (r 2 a b ↔ r 2 a' b') := fun h1 h2 =>
          ⟨iff_of_false h1.not_ge h2.not_ge,
            iff_of_false (fun q => h1.not_ge (presented_row_le hr (by decide) q))
              (fun q => h2.not_ge (presented_row_le hr (by decide) q)),
            iff_of_false (fun q => h1.not_ge (presented_row_le hr le_rfl q))
              (fun q => h2.not_ge (presented_row_le hr le_rfl q))⟩
        have hew_pos : 0 < e * ω := zero_lt_one.trans De.one_lt_mul_omega
        cases hu with
        | low hu =>
          cases hv with
          | low hv =>
            rw [clipGen_low D hu, clipGen_low D hv]
            exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
          | @middle f hv =>
            rw [clipGen_low D hu, clipGen_middle hv he]
            have hfE : e * ω + f < E :=
              ((add_lt_add_iff_left _).2 hv).trans_le (le_self_add.trans hrE.le)
            exact hCross hu le_self_add
              (((add_lt_add_iff_left _).2 (hv.trans he)).le.trans le_self_add) hfE
          | @tail t hv =>
            rw [clipGen_low D hu, clipGen_tail]
            have htE : e * ω + e + t < E := ((add_le_add_iff_left _).2 hv).trans_lt hrE
            exact hCross hu (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 hv) htE
        | @middle d hu =>
          cases hv with
          | low hv =>
            rw [clipGen_middle hu he, clipGen_low D hv]
            exact hrev ((hv.trans hEK_lt_X).trans_le le_self_add) (hv.trans_le le_self_add)
          | @middle f hv =>
            rw [clipGen_middle hu he, clipGen_middle hv he]
            rcases le_or_gt d f with hdf | hfd
            · have ht := positiveTailIso hr D A De Ae he d f hdf hv
              have hs := hShiftAtom (hew_pos.trans_le le_self_add) ((add_le_add_iff_left _).2 hdf)
              exact ⟨(add_le_add_iff_left _).trans ((add_le_add_iff_left _).trans (add_le_add_iff_left _)).symm,
                ht.1.trans hs.1, ht.2.trans hs.2⟩
            · exact hrev ((add_lt_add_iff_left _).2 hfd)
                ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 hfd))
          | @tail t hv =>
            rw [clipGen_middle hu he, clipGen_tail]
            have hs := hShiftAtom (hew_pos.trans_le le_self_add)
              (((add_lt_add_iff_left _).2 hu).le.trans (le_self_add (b := t)))
            have hXrE : r 1 (X E) (Y E + t) :=
              RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                ((add_le_add_iff_left _).2 hv) hBig
            have hXre : r 1 (e * ω) (e * ω + e + t) :=
              RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                ((add_le_add_iff_left _).2 hv) hSmall
            refine ⟨iff_of_true (((add_lt_add_iff_left _).2 (hu.trans he)).le.trans le_self_add)
              ((add_le_add_iff_left _).2 (((add_lt_add_iff_left _).2 hu).le.trans le_self_add)), ?_, ?_⟩
            · by_cases hd0 : d = 0
              · subst hd0
                simp only [add_zero] at hs ⊢
                exact (iff_of_true hXrE hXre).trans hs.1
              · have hdpos : 0 < d := pos_of_ne_zero hd0
                refine (iff_of_false ?_ ?_).trans hs.1
                · intro h
                  exact Data.interior_not_to_end hr D A hdpos (hu.trans he)
                    (RnUpperWitness.rows1_between' hr ((add_lt_add_iff_left _).2 (hu.trans he)).le le_self_add h)
                · intro h
                  exact Data.interior_not_to_end hr De Ae hdpos hu
                    (RnUpperWitness.rows1_between' hr ((add_lt_add_iff_left _).2 hu).le le_self_add h)
            · by_cases hd0 : d = 0
              · subst hd0
                simp only [add_zero] at hs ⊢
                by_cases ht0 : t = 0
                · subst ht0
                  simp only [add_zero] at hs ⊢
                  exact (iff_of_true (pair_of_cover_supply hr D A)
                    (pair_of_cover_supply hr De Ae)).trans hs.2
                · have htpos : 0 < t := pos_of_ne_zero ht0
                  exact (iff_of_false (tail_noRowTwo_low hr D A nfE htpos hXrE le_self_add)
                    (tail_noRowTwo_low hr De Ae nfe htpos hXre le_self_add)).trans hs.2
              · have hdpos : 0 < d := pos_of_ne_zero hd0
                refine (iff_of_false ?_ ?_).trans hs.2
                · intro h
                  exact Data.interior_not_to_end hr D A hdpos (hu.trans he)
                    (RnUpperWitness.rows1_between' hr ((add_lt_add_iff_left _).2 (hu.trans he)).le
                      le_self_add (rows2_rows1 hr h))
                · intro h
                  exact Data.interior_not_to_end hr De Ae hdpos hu
                    (RnUpperWitness.rows1_between' hr ((add_lt_add_iff_left _).2 hu).le
                      le_self_add (rows2_rows1 hr h))
        | @tail s hu =>
          cases hv with
          | low hv =>
            rw [clipGen_tail, clipGen_low D hv]
            exact hrev ((hv.trans hEK_lt_X).trans_le (le_self_add.trans le_self_add))
              (hv.trans_le le_self_add)
          | @middle f hv =>
            rw [clipGen_tail, clipGen_middle hv he]
            exact hrev (((add_lt_add_iff_left _).2 (hv.trans he)).trans_le le_self_add)
              ((add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 hv).trans_le le_self_add))
          | @tail t hv =>
            rw [clipGen_tail, clipGen_tail]
            rcases le_or_gt s t with hst | hts
            · have hs := hShiftAtom
                (hew_pos.trans_le ((le_self_add (b := e)).trans (le_self_add (b := s))))
                ((add_le_add_iff_left (e * ω + e)).2 hst)
              refine ⟨(add_le_add_iff_left _).trans
                ((add_le_add_iff_left _).trans (add_le_add_iff_left _)).symm, ?_, ?_⟩
              · by_cases hs0 : s = 0
                · subst hs0
                  by_cases ht0 : t = 0
                  · subst ht0
                    simp only [add_zero] at hs ⊢
                    exact (iff_of_true (rows_refl hr one_pos (by decide) _)
                      (rows_refl hr one_pos (by decide) _)).trans hs.1
                  · have htpos : 0 < t := pos_of_ne_zero ht0
                    simp only [add_zero] at hs ⊢
                    have hXrE : r 1 (X E) (Y E + t) :=
                      RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                        ((add_le_add_iff_left _).2 hv) hBig
                    have hXre : r 1 (e * ω) (e * ω + e + t) :=
                      RnUpperWitness.rows1_between' hr (le_self_add.trans le_self_add)
                        ((add_le_add_iff_left _).2 hv) hSmall
                    refine (iff_of_false ?_ ?_).trans hs.1
                    · intro h
                      exact (lt_add_pos (X E) D.pos).not_ge ((tail_rowOne_low hr D A htpos hXrE le_rfl).1 h).1
                    · intro h
                      exact (lt_add_pos (e * ω) De.pos).not_ge ((tail_rowOne_low hr De Ae htpos hXre le_rfl).1 h).1
                · have hspos : 0 < s := pos_of_ne_zero hs0
                  exact (((hTE t hv).1 s hspos hst).trans ((hTe t hv).1 s hspos hst).symm).trans hs.1
              · rcases hst.lt_or_eq with hlt | rfl
                · have htpos : 0 < t := (bot_le : (0 : O) ≤ s).trans_lt hlt
                  exact (iff_of_false ((hTE t hv).2 htpos _ ((add_lt_add_iff_left _).2 hlt))
                    ((hTe t hv).2 htpos _ ((add_lt_add_iff_left _).2 hlt))).trans hs.2
                · exact (iff_of_true (rows_refl hr two_pos le_rfl _)
                    (rows_refl hr two_pos le_rfl _)).trans hs.2
            · exact hrev ((add_lt_add_iff_left _).2 hts)
                ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 hts))
      let a' (t : Fin m) := clipGen E e K (a t)
      have hab : ∀ t, a' t < X E := fun t => by
        have hfit := fits t.val (by have := t.2; omega)
        have eq : W t.val = a t := by simp [W, t.2]
        exact clipGen_bound D hrE (eq ▸ hfit) he
      refine ⟨a', hab, ?_⟩
      intro hp
      apply hna
      change ev r p W
      have hs' : p.inScope (m + n) := by simpa using hs
      have st : SameType r (m + n) W (fun i => clipGen E e K (W i)) :=
        fun i hi j hj => hclip_type (fits i hi) (fits j hj)
      refine (eval_congr hr p _ _ _ hs' st).2 ?_
      change ev r p (fun i => if h : i < m then a' ⟨i, h⟩ else vp (i - m)) at hp
      have eqq (i : ℕ) (hi : i < m + n) :
          (if h : i < m then a' ⟨i, h⟩ else vp (i - m)) = clipGen E e K (W i) := by
        by_cases im : i < m
        · simp [W, a', im]
        · have q := hvp (i - m) (by omega)
          change vp (i - m) < X E at q
          simp [W, im, clipGen, q]
      exact (eval_congr_eq hr p hs' eqq).1 hp
  | _ :: _ :: _, hl => exact absurd hl (by simp)

end TailTransfer

/-! ### 3. Uniform operation `tailLayer`, `jumpTail`, `uniformJump`, and `R₁`-reflection -/

/-- General order-2 layer operation taking a base code `c` and a pure-`R₁` tail code `t`:
- vertex `0` is the root `a`, with `rel 1 0 j` for all `j` and `rel 2 0 (size c + 1)`,
- vertices `1 .. size c` carry a copy of `c`,
- vertex `size c + 1` is the row-2 target `b`,
- vertices `size c + 2 .. size c + size t + 1` carry a copy of the pure-`R₁` tail `t`. -/
def tailLayer (c t : ℕ) : ℕ :=
  encodeMatrix 2 (size c + size t + 2) fun k i j =>
    decide (i = j) ||
    decide (i = 0 ∧ (k = 1 ∨ (k = 2 ∧ j = size c + 1))) ||
    (decide (1 ≤ i ∧ i ≤ size c ∧ 1 ≤ j ∧ j ≤ size c) && rawRowBit c k (i - 1) (j - 1)) ||
    (decide (k = 1 ∧ size c + 2 ≤ i ∧ size c + 2 ≤ j) &&
      rawRowBit t 1 (i - (size c + 2)) (j - (size c + 2)))

theorem tailLayer_size (c t : ℕ) : size (tailLayer c t) = size c + size t + 2 :=
  size_encodeMatrix _ _ _

theorem tailLayer_rel {c t k i j : ℕ} (hp : 1 ≤ k) (hk : k ≤ 2)
    (hi : i < size c + size t + 2) (hj : j < size c + size t + 2) :
    rel (tailLayer c t) k i j ↔
      i = j ∨
      (i = 0 ∧ (k = 1 ∨ (k = 2 ∧ j = size c + 1))) ∨
      (1 ≤ i ∧ i ≤ size c ∧ 1 ≤ j ∧ j ≤ size c ∧ rel c k (i - 1) (j - 1)) ∨
      (k = 1 ∧ size c + 2 ≤ i ∧ size c + 2 ≤ j ∧ rel t 1 (i - (size c + 2)) (j - (size c + 2))) := by
  rw [tailLayer, rel_encodeMatrix _ _ _ hp hk hi hj]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    rawRowBit_spec _ _ _ _ (by omega : k ≠ 0), rawRowBit_spec _ _ _ _ (by decide : (1 : ℕ) ≠ 0)]
  tauto

private theorem tailLayer_order {c t k i j : ℕ} (hc : pattern 2 c) (ht : PureR1Code t)
    (hk : k ≤ 2) (hi : i < size c + size t + 2) (hj : j < size c + size t + 2)
    (h : rel (tailLayer c t) k i j) : i ≤ j := by
  by_cases hk0 : k = 0
  · simpa only [hk0, rel, if_true] using h
  · rcases (tailLayer_rel (by omega) hk hi hj).1 h with rfl | ⟨rfl, _⟩ |
        ⟨hi1, his, hj1, hjs, hr⟩ | ⟨_, hi2, hj2, hr⟩
    · exact le_rfl
    · exact Nat.zero_le _
    · have hle := pattern_rel_le hc k hk (by omega) (by omega) hr
      omega
    · have hle := pattern_rel_le ht.1 1 (by decide) (by omega) (by omega) hr
      omega

theorem tailLayer_pattern {c t : ℕ} (hc : pattern 2 c) (ht : PureR1Code t) :
    pattern 2 (tailLayer c t) := by
  refine ⟨by rw [tailLayer_size]; omega, ?_⟩
  intro k hk x hx y hy z hz
  rw [tailLayer_size] at hx hy hz
  have kp : 1 ≤ k + 1 := by omega
  have kq : k + 1 ≤ 2 := by omega
  refine ⟨(tailLayer_rel kp kq hx hx).2 (Or.inl rfl), ?_, ?_, ?_⟩
  · -- Downward monotonicity
    intro h
    by_cases hk0 : k = 0
    · simpa only [hk0, rel, if_true] using tailLayer_order hc ht kq hx hy h
    · have hk1 : k = 1 := by omega
      subst hk1
      rcases (tailLayer_rel (by decide) le_rfl hx hy).1 h with rfl | ⟨rfl, _⟩ |
          ⟨hx1, hxs, hy1, hys, hr⟩ | ⟨h12, _, _, _⟩
      · exact (tailLayer_rel le_rfl (by decide) hx hy).2 (Or.inl rfl)
      · exact (tailLayer_rel le_rfl (by decide) hx hy).2 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
      · exact (tailLayer_rel le_rfl (by decide) hx hy).2
          (Or.inr (Or.inr (Or.inl ⟨hx1, hxs, hy1, hys,
            (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).2.1 hr⟩)))
      · omega
  · -- Transitivity
    intro hxy hyz
    have hle_xy := tailLayer_order hc ht kq hx hy hxy
    have hle_yz := tailLayer_order hc ht kq hy hz hyz
    rcases (tailLayer_rel kp kq hx hy).1 hxy with rfl | ⟨rfl, hkx⟩ |
        ⟨hx1, hxs, hy1, hys, hrc1⟩ | ⟨hk1, hx2, hy2, hrt1⟩
    · exact hyz
    · rcases hkx with hk1 | ⟨hk2, rfl⟩
      · exact (tailLayer_rel kp kq hx hz).2 (Or.inr (Or.inl ⟨rfl, Or.inl hk1⟩))
      · rcases (tailLayer_rel kp kq hy hz).1 hyz with rfl | ⟨h0, _⟩ |
            ⟨hy1, hys, _, _, _⟩ | ⟨hk1, _, _, _⟩
        · exact (tailLayer_rel kp kq hx hz).2 (Or.inr (Or.inl ⟨rfl, Or.inr ⟨hk2, rfl⟩⟩))
        · omega
        · omega
        · omega
    · rcases (tailLayer_rel kp kq hy hz).1 hyz with rfl | ⟨h0, _⟩ |
          ⟨_, _, hz1, hzs, hrc2⟩ | ⟨_, hy2, _, _⟩
      · exact hxy
      · omega
      · exact (tailLayer_rel kp kq hx hz).2
          (Or.inr (Or.inr (Or.inl ⟨hx1, hxs, hz1, hzs,
            (hc.2 k hk (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1 hrc1 hrc2⟩)))
      · omega
    · rcases (tailLayer_rel kp kq hy hz).1 hyz with rfl | ⟨h0, _⟩ |
          ⟨_, hys, _, _, _⟩ | ⟨_, _, hz2, hrt2⟩
      · exact hxy
      · omega
      · omega
      · exact (tailLayer_rel kp kq hx hz).2
          (Or.inr (Or.inr (Or.inr ⟨hk1, hx2, hz2,
            (ht.1.2 0 (by decide) (x - (size c + 2)) (by omega)
              (y - (size c + 2)) (by omega) (z - (size c + 2)) (by omega)).2.2.1 hrt1 hrt2⟩)))
  · -- Betweenness
    intro hxy hyz hxz
    have hle_xy := tailLayer_order hc ht (by omega) hx hy hxy
    have hle_yz := tailLayer_order hc ht (by omega) hy hz hyz
    rcases (tailLayer_rel kp kq hx hz).1 hxz with rfl | ⟨rfl, hkx⟩ |
        ⟨hx1, hxs, hz1, hzs, hrc⟩ | ⟨hk1, hx2, hz2, hrt⟩
    · have : x = y := by omega
      subst this
      exact (tailLayer_rel kp kq hx hy).2 (Or.inl rfl)
    · rcases hkx with hk1 | ⟨hk2, rfl⟩
      · exact (tailLayer_rel kp kq hx hy).2 (Or.inr (Or.inl ⟨rfl, Or.inl hk1⟩))
      · have hk1 : k = 1 := by omega
        subst hk1
        rcases (tailLayer_rel le_rfl (by decide) hy hz).1 hyz with rfl | ⟨rfl, _⟩ |
            ⟨_, _, _, hzs, _⟩ | ⟨_, _, hz2, _⟩
        · exact (tailLayer_rel (by decide) le_rfl hx hy).2 (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
        · exact (tailLayer_rel (by decide) le_rfl hx hy).2 (Or.inl rfl)
        · omega
        · omega
    · have hy1 : 1 ≤ y := by omega
      have hys : y ≤ size c := by omega
      by_cases hk0 : k = 0
      · subst hk0
        exact (tailLayer_rel le_rfl (by decide) hx hy).2
          (Or.inr (Or.inr (Or.inl ⟨hx1, hxs, hy1, hys,
            (hc.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
              (show rel c 0 (x - 1) (y - 1) by change x - 1 ≤ y - 1; omega)
              (show rel c 0 (y - 1) (z - 1) by change y - 1 ≤ z - 1; omega) hrc⟩)))
      · have hk1 : k = 1 := by omega
        subst hk1
        have hxy1 : rel c 1 (x - 1) (y - 1) := by
          rcases (tailLayer_rel le_rfl (by decide) hx hy).1 hxy with rfl | ⟨h0, _⟩ |
              ⟨_, _, _, _, hr⟩ | ⟨_, hx2, _, _⟩
          · exact (hc.2 0 (by decide) (x - 1) (by omega) (x - 1) (by omega) (x - 1) (by omega)).1
          · omega
          · exact hr
          · omega
        have hyz1 : rel c 1 (y - 1) (z - 1) := by
          rcases (tailLayer_rel le_rfl (by decide) hy hz).1 hyz with rfl | ⟨h0, _⟩ |
              ⟨_, _, _, _, hr⟩ | ⟨_, hy2, _, _⟩
          · exact (hc.2 0 (by decide) (y - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).1
          · omega
          · exact hr
          · omega
        exact (tailLayer_rel (by decide) le_rfl hx hy).2
          (Or.inr (Or.inr (Or.inl ⟨hx1, hxs, hy1, hys,
            (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
              hxy1 hyz1 hrc⟩)))
    · have hy2 : size c + 2 ≤ y := by omega
      have hk0 : k = 0 := by omega
      subst hk0
      exact (tailLayer_rel le_rfl (by decide) hx hy).2
        (Or.inr (Or.inr (Or.inr ⟨rfl, hx2, hy2,
          (ht.1.2 0 (by decide) (x - (size c + 2)) (by omega)
            (y - (size c + 2)) (by omega) (z - (size c + 2)) (by omega)).2.2.2
            (show rel t 0 (x - (size c + 2)) (y - (size c + 2)) by change x - (size c + 2) ≤ y - (size c + 2); omega)
            (show rel t 0 (y - (size c + 2)) (z - (size c + 2)) by change y - (size c + 2) ≤ z - (size c + 2); omega) hrt⟩)))

theorem tailLayer_hasZeroEdge (c t : ℕ) : HasZeroEdge (tailLayer c t) :=
  ⟨size c + 1, by omega, by rw [tailLayer_size]; omega,
    (tailLayer_rel le_rfl (by decide) (by omega) (by omega)).2
      (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩

theorem tailLayer_pair (c t : ℕ) : rel (tailLayer c t) 2 0 (size c + 1) :=
  (tailLayer_rel (by decide) le_rfl (by omega) (by omega)).2
    (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))

theorem tailLayer_span (c t : ℕ) : rel (tailLayer c t) 1 0 (size c + size t + 1) :=
  (tailLayer_rel le_rfl (by decide) (by omega) (by omega)).2
    (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))

/-- The pure-`R₁` tail code for any nonzero `ONote` `a < ε₀`:
- finite `n ≥ 1` maps to `tailCode n` (`n` isolated points),
- infinite `a ≥ ω` maps to `compileONote a` (which has `HasZeroEdge` and `canonicalValue 2 = lhVal a.repr`). -/
def jumpTail : ONote → ℕ
  | .zero => pointCode
  | .oadd .zero n _ => tailCode (n : ℕ)
  | x@(.oadd (.oadd _ _ _) _ _) => compileONote x

/-- The single uniform computable jump operation taking an order-2 epsilon atom `c` and a
jump-size notation `a : ONote` (`0 ≤ a.repr < ε₀`) as input:
- `a = 0` (`ω^0 = 1`) applies `succCode c`,
- `0 < a.repr < ε₀` applies `tailLayer c (jumpTail a)`. -/
def uniformJump (c : ℕ) (a : ONote) : ℕ :=
  match a with
  | .zero => succCode c
  | .oadd _ _ _ => tailLayer c (jumpTail a)

theorem jumpTail_pureR1 (a : NONote) : PureR1Code (jumpTail a.val) := by
  cases ha : a.val with
  | zero => simpa [jumpTail] using pointCode_pureR1
  | oadd e n t =>
    cases e with
    | zero => simpa [jumpTail] using tailCode_pureR1 n.pos
    | oadd d m u =>
      simpa [jumpTail, ha] using compileONote_pureR1 a

theorem jumpTail_size_pos (a : NONote) : 0 < size (jumpTail a.val) :=
  (jumpTail_pureR1 a).1.1

/-- Build a `rows`-cover of `tailLayer c t` from an inner cover `g` of `c` in `(a, b)`,
a row-2 edge `a <₂ b`, a pure-`R₁` tail cover `h` of `t` above `b`, and `rows 1 a (h last)`. -/
theorem tailLayer_cover {c t : ℕ} {a b : O}
    {g : Fin (size c) → O} {h : Fin (size t) → O}
    (ht : PureR1Code t)
    (hg : covers rows 2 c g) (hh : covers rows 2 t h)
    (ha : ∀ i, a < g i) (hb : ∀ i, g i < b)
    (ab : a < b) (bh : b < h ⟨0, ht.1.1⟩)
    (r2 : rows 2 a b) (r1 : rows 1 a (h ⟨size t - 1, Nat.sub_lt ht.1.1 one_pos⟩)) :
    ∃ f : Fin (size (tailLayer c t)) → O, covers rows 2 (tailLayer c t) f ∧
      f ⟨0, by rw [tailLayer_size]; omega⟩ = a ∧
      f ⟨size (tailLayer c t) - 1, by rw [tailLayer_size]; omega⟩ =
        h ⟨size t - 1, Nat.sub_lt ht.1.1 one_pos⟩ := by
  have hts : 0 < size t := ht.1.1
  have hsz : size (tailLayer c t) = size c + size t + 2 := tailLayer_size c t
  let f (i : Fin (size (tailLayer c t))) : O :=
    if h0 : i.1 = 0 then a
    else if hc : i.1 ≤ size c then g ⟨i.1 - 1, by omega⟩
    else if hb' : i.1 = size c + 1 then b
    else h ⟨i.1 - (size c + 2), by have hi := lt_of_lt_of_eq i.2 hsz; omega⟩
  have hf0 : f ⟨0, by omega⟩ = a := rfl
  have hflast : f ⟨size (tailLayer c t) - 1, by omega⟩ =
      h ⟨size t - 1, Nat.sub_lt hts one_pos⟩ := by
    dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  have hmono : StrictMono f := by
    intro i j hij
    have hi : i.1 < size c + size t + 2 := lt_of_lt_of_eq i.2 hsz
    have hj : j.1 < size c + size t + 2 := lt_of_lt_of_eq j.2 hsz
    have hj0 : j.1 ≠ 0 := by omega
    dsimp only [f]
    by_cases hi0 : i.1 = 0
    · rw [dif_pos hi0, dif_neg hj0]
      by_cases hjc : j.1 ≤ size c
      · rw [dif_pos hjc]; exact ha _
      · rw [dif_neg hjc]
        by_cases hjb : j.1 = size c + 1
        · rw [dif_pos hjb]; exact ab
        · rw [dif_neg hjb]
          exact ab.trans (bh.trans_le (hh.1.monotone (show (⟨0, hts⟩ : Fin (size t)) ≤ _ from Nat.zero_le _)))
    · rw [dif_neg hi0, dif_neg hj0]
      by_cases hic : i.1 ≤ size c
      · rw [dif_pos hic]
        by_cases hjc : j.1 ≤ size c
        · rw [dif_pos hjc]; exact hg.1 (show i.1 - 1 < j.1 - 1 by omega)
        · rw [dif_neg hjc]
          by_cases hjb : j.1 = size c + 1
          · rw [dif_pos hjb]; exact hb _
          · rw [dif_neg hjb]
            exact (hb _).trans (bh.trans_le (hh.1.monotone (show (⟨0, hts⟩ : Fin (size t)) ≤ _ from Nat.zero_le _)))
      · rw [dif_neg hic, dif_neg (show ¬ j.1 ≤ size c by omega)]
        by_cases hib : i.1 = size c + 1
        · rw [dif_pos hib, dif_neg (show j.1 ≠ size c + 1 by omega)]
          exact bh.trans_le (hh.1.monotone (show (⟨0, hts⟩ : Fin (size t)) ≤ _ from Nat.zero_le _))
        · rw [dif_neg hib, dif_neg (show j.1 ≠ size c + 1 by omega)]
          exact hh.1 (show i.1 - (size c + 2) < j.1 - (size c + 2) by omega)
  refine ⟨f, ⟨hmono, ?_⟩, hf0, hflast⟩
  intro k hk i j hrel
  rcases Nat.eq_zero_or_pos k with rfl | hkp
  · exact hmono.monotone (show i ≤ j from hrel)
  have hi : i.1 < size c + size t + 2 := lt_of_lt_of_eq i.2 hsz
  have hj : j.1 < size c + size t + 2 := lt_of_lt_of_eq j.2 hsz
  rcases (tailLayer_rel hkp hk hi hj).1 hrel with heq | ⟨hi0, hk1 | ⟨hk2, hjb⟩⟩ |
      ⟨hi1, his, hj1, hjs, hrc⟩ | ⟨hk1, hi2, hj2, hrt⟩
  · obtain rfl : i = j := Fin.ext heq
    exact rows_refl hR hkp hk _
  · subst hk1
    have hfi : f i = a := by dsimp only [f]; rw [dif_pos hi0]
    rw [hfi]
    have hle1 : a ≤ f j := hf0 ▸ hmono.monotone (show (⟨0, by omega⟩ : Fin (size (tailLayer c t))) ≤ j from Nat.zero_le _)
    have hle2 : f j ≤ h ⟨size t - 1, Nat.sub_lt hts one_pos⟩ :=
      hflast ▸ hmono.monotone (show j ≤ ⟨size (tailLayer c t) - 1, by omega⟩ by
        change j.1 ≤ size (tailLayer c t) - 1; omega)
    exact RnUpperWitness.rows1_between' hR hle1 hle2 r1
  · subst hk2
    have hfi : f i = a := by dsimp only [f]; rw [dif_pos hi0]
    have hfj : f j = b := by
      dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hjb]
    rw [hfi, hfj]; exact r2
  · have hfi : f i = g ⟨i.1 - 1, by omega⟩ := by
      dsimp only [f]; rw [dif_neg (by omega), dif_pos his]
    have hfj : f j = g ⟨j.1 - 1, by omega⟩ := by
      dsimp only [f]; rw [dif_neg (by omega), dif_pos hjs]
    rw [hfi, hfj]; exact hg.2 k hk _ _ hrc
  · subst hk1
    have hfi : f i = h ⟨i.1 - (size c + 2), by omega⟩ := by
      dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    have hfj : f j = h ⟨j.1 - (size c + 2), by omega⟩ := by
      dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    rw [hfi, hfj]; exact hh.2 1 (by decide) _ _ hrt

/-- Extract the inner cover of `c` and the pure-`R₁` tail cover of `t` from a cover of `tailLayer c t`. -/
theorem tailLayer_unpack {c t : ℕ} (hc : pattern 2 c) (ht : PureR1Code t)
    {f : Fin (size (tailLayer c t)) → O} (hf : covers rows 2 (tailLayer c t) f) :
    let a := f ⟨0, by rw [tailLayer_size]; omega⟩
    let b := f ⟨size c + 1, by rw [tailLayer_size]; omega⟩
    let g : Fin (size c) → O := fun i => f ⟨i.1 + 1, by have := i.2; rw [tailLayer_size]; omega⟩
    let h : Fin (size t) → O := fun i => f ⟨i.1 + (size c + 2), by have := i.2; rw [tailLayer_size]; omega⟩
    covers rows 2 c g ∧ covers rows 2 t h ∧
    (∀ i, a < g i) ∧ (∀ i, g i < b) ∧ a < b ∧ b < h ⟨0, ht.1.1⟩ ∧
    rows 2 a b ∧ rows 1 a (h ⟨size t - 1, Nat.sub_lt ht.1.1 one_pos⟩) ∧
    h ⟨size t - 1, Nat.sub_lt ht.1.1 one_pos⟩ =
      f ⟨size (tailLayer c t) - 1, by rw [tailLayer_size]; omega⟩ := by
  have hts : 0 < size t := ht.1.1
  have hsz : size (tailLayer c t) = size c + size t + 2 := tailLayer_size c t
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j hij => hf.1 (by change i.1 + 1 < j.1 + 1; omega), ?_⟩
    intro k hk i j hrel
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · exact hf.1.monotone (by change i.1 + 1 ≤ j.1 + 1; exact Nat.add_le_add_right hrel 1)
    have hi : i.1 + 1 < size c + size t + 2 := by have := i.2; omega
    have hj : j.1 + 1 < size c + size t + 2 := by have := j.2; omega
    exact hf.2 k hk ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
      ((tailLayer_rel hkp hk hi hj).2
        (Or.inr (Or.inr (Or.inl ⟨by omega, by have := i.2; omega, by omega, by have := j.2; omega,
          by simpa using hrel⟩))))
  · refine ⟨fun i j hij => hf.1 (by change i.1 + (size c + 2) < j.1 + (size c + 2); omega), ?_⟩
    intro k hk i j hrel
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · exact hf.1.monotone (by change i.1 + (size c + 2) ≤ j.1 + (size c + 2); exact Nat.add_le_add_right hrel _)
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have hi : i.1 + (size c + 2) < size c + size t + 2 := by have := i.2; omega
      have hj : j.1 + (size c + 2) < size c + size t + 2 := by have := j.2; omega
      exact hf.2 1 (by decide) ⟨i.1 + (size c + 2), by omega⟩ ⟨j.1 + (size c + 2), by omega⟩
        ((tailLayer_rel le_rfl (by decide) hi hj).2
          (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega, by simpa using hrel⟩))))
    · have heq : i.1 = j.1 := (ht.2 i.1 j.1 i.2 j.2).1 hrel
      have : i = j := Fin.ext heq
      subst this; exact rows_refl hR two_pos le_rfl _
  · intro i; exact hf.1 (by change 0 < i.1 + 1; omega)
  · intro i; exact hf.1 (by change i.1 + 1 < size c + 1; have := i.2; omega)
  · exact hf.1 (by change 0 < size c + 1; omega)
  · exact hf.1 (by change size c + 1 < 0 + (size c + 2); omega)
  · exact hf.2 2 le_rfl ⟨0, by omega⟩ ⟨size c + 1, by omega⟩ (tailLayer_pair c t)
  · have hidx : (⟨size t - 1 + (size c + 2), by omega⟩ : Fin (size (tailLayer c t))) =
        ⟨size c + size t + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
    rw [hidx]
    exact hf.2 1 (by decide) ⟨0, by omega⟩ ⟨size c + size t + 1, by omega⟩ (tailLayer_span c t)
  · congr 1; apply Fin.ext; dsimp; omega

/-! ### 3b. Pure-`R₁` cover reflection (`compileONote_reflect_lt` and `jumpTail_reflect_lt`) -/

/-- A `rows`-cover of `tailCode n` inside `(lo, hi)` when `hi` is a limit ordinal and `lo < hi`. -/
private theorem tailCode_cover_in_limit {n : ℕ} (hn : 0 < n) {lo hi : O}
    (hlim : Order.IsSuccLimit hi) (hlo : lo < hi) :
    ∃ h : Fin (size (tailCode n)) → O, covers rows 2 (tailCode n) h ∧
      lo < h ⟨0, by rw [tailCode_size]; exact hn⟩ ∧
      h ⟨size (tailCode n) - 1, by rw [tailCode_size]; omega⟩ < hi := by
  have hsz : size (tailCode n) = n := tailCode_size n
  let h : Fin (size (tailCode n)) → O := fun i => lo + ((i.1 + 1 : ℕ) : O)
  have hmono : StrictMono h := fun i j hij =>
    (add_lt_add_iff_left lo).2 (by exact_mod_cast Nat.add_lt_add_right hij 1)
  have hcov : covers rows 2 (tailCode n) h := by
    refine ⟨hmono, ?_⟩
    intro k hk i j hrel
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · exact hmono.monotone (show i ≤ j from hrel)
    have heq : i.1 = j.1 :=
      (tailCode_rel hkp hk (lt_of_lt_of_eq i.2 hsz) (lt_of_lt_of_eq j.2 hsz)).1 hrel
    obtain rfl : i = j := Fin.ext heq
    exact rows_refl hR hkp hk _
  have hlt_hi : ∀ m : ℕ, lo + (m : O) < hi := by
    intro m
    induction m with
    | zero => simpa using hlo
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hlim.succ_lt ih
  refine ⟨h, hcov, ?_, ?_⟩
  · dsimp [h]; exact lt_add_of_pos_right lo (by norm_cast)
  · dsimp [h]; exact hlt_hi _

/-- Concatenate two covers of `c₁` and `c₂` into a cover of `serialCat c₁ c₂`. -/
private theorem serialCat_cover {c₁ c₂ : ℕ} (h₁ : pattern 2 c₁) (h₂ : pattern 2 c₂)
    {g₁ : Fin (size c₁) → O} {g₂ : Fin (size c₂) → O}
    (hg₁ : covers rows 2 c₁ g₁) (hg₂ : covers rows 2 c₂ g₂)
    (hgap : g₁ ⟨size c₁ - 1, Nat.sub_lt h₁.1 one_pos⟩ < g₂ ⟨0, h₂.1⟩) :
    ∃ g : Fin (size (serialCat c₁ c₂)) → O, covers rows 2 (serialCat c₁ c₂) g ∧
      g ⟨0, by rw [serialCat_size]; have := h₁.1; omega⟩ = g₁ ⟨0, h₁.1⟩ ∧
      g ⟨size (serialCat c₁ c₂) - 1, by rw [serialCat_size]; have := h₁.1; have := h₂.1; omega⟩ =
        g₂ ⟨size c₂ - 1, Nat.sub_lt h₂.1 one_pos⟩ := by
  have hs₁ := h₁.1
  have hs₂ := h₂.1
  have hsz : size (serialCat c₁ c₂) = size c₁ + size c₂ := serialCat_size c₁ c₂
  let g (i : Fin (size (serialCat c₁ c₂))) : O :=
    if hi : i.1 < size c₁ then g₁ ⟨i.1, hi⟩
    else g₂ ⟨i.1 - size c₁, by have hi' := lt_of_lt_of_eq i.2 hsz; omega⟩
  have hmono : StrictMono g := by
    intro i j hij
    dsimp only [g]
    by_cases hi : i.1 < size c₁ <;> by_cases hj : j.1 < size c₁
    · rw [dif_pos hi, dif_pos hj]; exact hg₁.1 hij
    · rw [dif_pos hi, dif_neg hj]
      have h1 : g₁ ⟨i.1, hi⟩ ≤ g₁ ⟨size c₁ - 1, Nat.sub_lt hs₁ one_pos⟩ :=
        hg₁.1.monotone (by change i.1 ≤ size c₁ - 1; omega)
      have h2 : g₂ ⟨0, hs₂⟩ ≤ g₂ ⟨j.1 - size c₁, by have hj' := lt_of_lt_of_eq j.2 hsz; omega⟩ :=
        hg₂.1.monotone (show (⟨0, hs₂⟩ : Fin (size c₂)) ≤ _ from Nat.zero_le _)
      exact h1.trans_lt (hgap.trans_le h2)
    · omega
    · rw [dif_neg hi, dif_neg hj]; exact hg₂.1 (show i.1 - size c₁ < j.1 - size c₁ by omega)
  refine ⟨g, ⟨hmono, ?_⟩, ?_, ?_⟩
  · intro k hk i j hrel
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · exact hmono.monotone (show i ≤ j from hrel)
    have hi : i.1 < size c₁ + size c₂ := lt_of_lt_of_eq i.2 hsz
    have hj : j.1 < size c₁ + size c₂ := lt_of_lt_of_eq j.2 hsz
    rcases (serialCat_rel hkp hk hi hj).1 hrel with ⟨hi1, hj1, hr1⟩ | ⟨hi2, hj2, hr2⟩
    · dsimp only [g]; rw [dif_pos hi1, dif_pos hj1]; exact hg₁.2 k hk _ _ hr1
    · dsimp only [g]; rw [dif_neg (not_lt_of_ge hi2), dif_neg (not_lt_of_ge hj2)]
      exact hg₂.2 k hk _ _ hr2
  · dsimp only [g]; rw [dif_pos hs₁]
  · dsimp only [g]
    rw [dif_neg (by omega)]
    congr 1; apply Fin.ext; dsimp; omega

/-- Split a cover of `serialCat c₁ c₂` into covers of `c₁` and `c₂`. -/
private theorem serialCat_split {c₁ c₂ : ℕ} (h₁ : pattern 2 c₁) (h₂ : pattern 2 c₂)
    {g : Fin (size (serialCat c₁ c₂)) → O} (hg : covers rows 2 (serialCat c₁ c₂) g) :
    ∃ (g₁ : Fin (size c₁) → O) (g₂ : Fin (size c₂) → O),
      covers rows 2 c₁ g₁ ∧ covers rows 2 c₂ g₂ ∧
      g₁ ⟨0, h₁.1⟩ = g ⟨0, by rw [serialCat_size]; have := h₁.1; omega⟩ ∧
      g₁ ⟨size c₁ - 1, Nat.sub_lt h₁.1 one_pos⟩ < g₂ ⟨0, h₂.1⟩ ∧
      g₂ ⟨size c₂ - 1, Nat.sub_lt h₂.1 one_pos⟩ =
        g ⟨size (serialCat c₁ c₂) - 1, by rw [serialCat_size]; have := h₁.1; have := h₂.1; omega⟩ := by
  have hs₁ := h₁.1
  have hs₂ := h₂.1
  have hsz : size (serialCat c₁ c₂) = size c₁ + size c₂ := serialCat_size c₁ c₂
  let f₁ : Fin (size c₁) → Fin (size (serialCat c₁ c₂)) := fun i =>
    ⟨i.1, lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)) hsz.symm⟩
  let f₂ : Fin (size c₂) → Fin (size (serialCat c₁ c₂)) := fun i =>
    ⟨i.1 + size c₁, lt_of_lt_of_eq (by have := i.2; omega) hsz.symm⟩
  let g₁ : Fin (size c₁) → O := fun i => g (f₁ i)
  let g₂ : Fin (size c₂) → O := fun i => g (f₂ i)
  refine ⟨g₁, g₂, ?_, ?_, rfl, ?_, ?_⟩
  · refine ⟨fun i j hij => hg.1 (show (f₁ i).1 < (f₁ j).1 from hij), ?_⟩
    intro k hk i j hrel
    dsimp only [g₁]
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hij : i.1 ≤ j.1 := by simpa only [rel, if_true] using hrel
      exact (hR.1 _ _).2 (hg.1.monotone (show (f₁ i).1 ≤ (f₁ j).1 from hij))
    have hcat : rel (serialCat c₁ c₂) k (f₁ i).1 (f₁ j).1 :=
      (serialCat_rel (c₁ := c₁) (c₂ := c₂) hkp hk
        (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _))).2
        (Or.inl ⟨i.2, j.2, hrel⟩)
    exact hg.2 k hk (f₁ i) (f₁ j) hcat
  · refine ⟨fun i j hij => hg.1 (show (f₂ i).1 < (f₂ j).1 from Nat.add_lt_add_right hij (size c₁)), ?_⟩
    intro k hk i j hrel
    dsimp only [g₂]
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · have hij : i.1 ≤ j.1 := by simpa only [rel, if_true] using hrel
      exact (hR.1 _ _).2 (hg.1.monotone (show (f₂ i).1 ≤ (f₂ j).1 from Nat.add_le_add_right hij (size c₁)))
    have hrel' : rel c₂ k (i.1 + size c₁ - size c₁) (j.1 + size c₁ - size c₁) := by
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; exact hrel
    have hcat : rel (serialCat c₁ c₂) k (f₂ i).1 (f₂ j).1 :=
      (serialCat_rel (c₁ := c₁) (c₂ := c₂) hkp hk
        (by have := i.2; omega) (by have := j.2; omega)).2
        (Or.inr ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, hrel'⟩)
    exact hg.2 k hk (f₂ i) (f₂ j) hcat
  · exact hg.1 (show (f₁ ⟨size c₁ - 1, Nat.sub_lt hs₁ one_pos⟩).1 < (f₂ ⟨0, hs₂⟩).1 by
      change size c₁ - 1 < 0 + size c₁; omega)
  · dsimp only [g₂, f₂]; congr 1; apply Fin.ext; dsimp; omega

/-- If `c` has a zero edge, then the first point `g 0` of any `rows`-cover `g` of `c` is a limit ordinal. -/
private theorem limit_first_of_hasZeroEdge {c : ℕ} (hz : HasZeroEdge c)
    {g : Fin (size c) → O} (hg : covers rows 2 c g) :
    Order.IsSuccLimit (g ⟨0, by rcases hz with ⟨_, _, h, _⟩; omega⟩) := by
  rcases hz with ⟨j, hj0, hjs, hrel⟩
  have h1 : rows 1 (g ⟨0, by omega⟩) (g ⟨j, hjs⟩) := hg.2 1 (by decide) ⟨0, by omega⟩ ⟨j, hjs⟩ hrel
  have hlt : g ⟨0, by omega⟩ < g ⟨j, hjs⟩ := hg.1 (show (⟨0, by omega⟩ : Fin (size c)) < ⟨j, hjs⟩ from hj0)
  exact Proofs.N61.strict_row_source_isLimit hR one_pos (by decide) hlt h1

/-- Extract `n` consecutive covers of `c` from a cover of `serialRep c n` (`n ≥ 1`). -/
private theorem serialRep_take {c : ℕ} (hc : pattern 2 c) :
    ∀ {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n),
      ∀ {g : Fin (size (serialRep c n)) → O}, covers rows 2 (serialRep c n) g →
      ∃ (g1 : Fin (size (serialRep c m)) → O) (g2 : Fin (size c) → O),
        covers rows 2 (serialRep c m) g1 ∧ covers rows 2 c g2 ∧
        g1 ⟨0, (serialRep_pattern hc (by omega)).1⟩ = g ⟨0, (serialRep_pattern hc (by omega)).1⟩ ∧
        g1 ⟨size (serialRep c m) - 1, Nat.sub_lt (serialRep_pattern hc (by omega)).1 one_pos⟩ < g2 ⟨0, hc.1⟩ ∧
        g2 ⟨size c - 1, Nat.sub_lt hc.1 one_pos⟩ ≤
          g ⟨size (serialRep c n) - 1, Nat.sub_lt (serialRep_pattern hc (by omega)).1 one_pos⟩
  | m, 0, _, hmn, _, _ => (by omega : False).elim
  | m, 1, hm, hmn, _, _ => (by omega : False).elim
  | m, n + 2, hm, hmn, g, hg => by
    have hpm : pattern 2 (serialRep c m) := serialRep_pattern hc (by omega)
    have hpn1 : pattern 2 (serialRep c (n + 1)) := serialRep_pattern hc (by omega)
    have hpn2 : pattern 2 (serialRep c (n + 2)) := serialRep_pattern hc (by omega)
    change covers rows 2 (serialCat (serialRep c (n + 1)) c) g at hg
    obtain ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast⟩ := serialCat_split hpn1 hc hg
    by_cases hmeq : m = n + 1
    · subst hmeq
      exact ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast.le⟩
    · have hm_lt : m < n + 1 := by omega
      obtain ⟨g1, g2, hg1, hg2, hg10, hgap12, hg2le⟩ := serialRep_take hc hm hm_lt hgL
      refine ⟨g1, g2, hg1, hg2, hg10.trans hgL0, hgap12, ?_⟩
      have hL_le_R : gL ⟨size (serialRep c (n + 1)) - 1, Nat.sub_lt hpn1.1 one_pos⟩ ≤
          gR ⟨size c - 1, Nat.sub_lt hc.1 one_pos⟩ :=
        hgap.le.trans (hgR.1.monotone (show (⟨0, hc.1⟩ : Fin (size c)) ≤ _ from Nat.zero_le _))
      exact hg2le.trans (hL_le_R.trans hgRlast.le)

/-- Extract the first copy of `c` from a cover of `serialRep c n` (`n ≥ 1`). -/
private theorem serialRep_first {c : ℕ} (hc : pattern 2 c) :
    ∀ {n : ℕ} (hn : 1 ≤ n),
      ∀ {g : Fin (size (serialRep c n)) → O}, covers rows 2 (serialRep c n) g →
      ∃ g1 : Fin (size c) → O, covers rows 2 c g1 ∧
        g1 ⟨0, hc.1⟩ = g ⟨0, (serialRep_pattern hc (by omega)).1⟩ ∧
        g1 ⟨size c - 1, Nat.sub_lt hc.1 one_pos⟩ ≤
          g ⟨size (serialRep c n) - 1, Nat.sub_lt (serialRep_pattern hc (by omega)).1 one_pos⟩
  | 0, hn, _, _ => (by omega : False).elim
  | 1, _, g, hg => ⟨g, hg, rfl, le_rfl⟩
  | n + 2, _, g, hg => by
    have hpn1 : pattern 2 (serialRep c (n + 1)) := serialRep_pattern hc (by omega)
    change covers rows 2 (serialCat (serialRep c (n + 1)) c) g at hg
    obtain ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast⟩ := serialCat_split hpn1 hc hg
    obtain ⟨g1, hg1, hg10, hg1le⟩ := serialRep_first hc (by omega : 1 ≤ n + 1) hgL
    refine ⟨g1, hg1, hg10.trans hgL0, ?_⟩
    exact hg1le.trans (hgap.le.trans ((hgR.1.monotone (show (⟨0, hc.1⟩ : Fin (size c)) ≤ _ from Nat.zero_le _)).trans hgRlast.le))

private theorem onote_repr_pos {x : ONote} (hx : x ≠ .zero) : (0 : O) < x.repr := by
  cases x with
  | zero => exact (hx rfl).elim
  | oadd e n t => exact (Ordinal.opow_pos e.repr omega0_pos).trans_le (ONote.omega0_le_oadd e n t)

private theorem cover_cast_bounds {c₁ c₂ : ℕ} (h : c₁ = c₂) (hs₁ : 0 < size c₁) (hs₂ : 0 < size c₂)
    {lo hi : O}
    (hex : ∃ f : Fin (size c₂) → O, covers rows 2 c₂ f ∧
      lo < f ⟨0, hs₂⟩ ∧ f ⟨size c₂ - 1, Nat.sub_lt hs₂ one_pos⟩ < hi) :
    ∃ f : Fin (size c₁) → O, covers rows 2 c₁ f ∧
      lo < f ⟨0, hs₁⟩ ∧ f ⟨size c₁ - 1, Nat.sub_lt hs₁ one_pos⟩ < hi := by
  subst h; exact hex

private theorem covers_cast_eq {c₁ c₂ : ℕ} (h : c₁ = c₂) (hs₁ : 0 < size c₁) (hs₂ : 0 < size c₂)
    {g : Fin (size c₁) → O} (hg : covers rows 2 c₁ g) :
    ∃ g' : Fin (size c₂) → O, covers rows 2 c₂ g' ∧
      g' ⟨0, hs₂⟩ = g ⟨0, hs₁⟩ ∧
      g' ⟨size c₂ - 1, Nat.sub_lt hs₂ one_pos⟩ = g ⟨size c₁ - 1, Nat.sub_lt hs₁ one_pos⟩ := by
  subst h; exact ⟨g, hg, rfl, rfl⟩

private theorem onote_oadd_lt_opow_succ {e : ONote} {n : ℕ+} {t : ONote} (h : (ONote.oadd e n t).NF) :
    (ONote.oadd e n t).repr < ω ^ (e.repr + 1) := by
  have h1 : (ONote.oadd e n t).repr < ω ^ e.repr * ((n : O) + 1) := by
    change ω ^ e.repr * (n : O) + t.repr < ω ^ e.repr * ((n : O) + 1)
    rw [mul_add_one]
    exact (add_lt_add_iff_left _).2 h.snd'.repr_lt
  have h2 : ω ^ e.repr * ((n : O) + 1) < ω ^ (e.repr + 1) := by
    rw [opow_add, opow_one]
    exact (Ordinal.isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
      (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 _)
  exact h1.trans h2

private theorem onote_repr_lt_opow : ∀ {x : ONote}, x.NF → x.repr < ω ^ x.repr
  | .zero, _ => by simp [ONote.repr]
  | .oadd e n t, hx =>
    (onote_oadd_lt_opow_succ hx).trans_le
      (Ordinal.opow_le_opow_right omega0_pos
        ((Order.add_one_le_of_lt (onote_repr_lt_opow hx.fst)).trans (ONote.omega0_le_oadd e n t)))

private theorem onote_nf_inj : ∀ {x y : ONote}, x.NF → y.NF → x.repr = y.repr → x = y
  | .zero, .zero, _, _, _ => rfl
  | .zero, .oadd e n t, _, _, h =>
    ((onote_repr_pos (by simp : ONote.oadd e n t ≠ .zero)).ne' (by simpa [ONote.repr] using h.symm)).elim
  | .oadd e n t, .zero, _, _, h =>
    ((onote_repr_pos (by simp : ONote.oadd e n t ≠ .zero)).ne' (by simpa [ONote.repr] using h)).elim
  | .oadd e₁ n₁ t₁, .oadd e₂ n₂ t₂, h₁, h₂, h => by
    have he : e₁.repr = e₂.repr := by
      rcases lt_trichotomy e₁.repr e₂.repr with hlt | heq | hgt
      · exfalso
        have hlt1 := (onote_oadd_lt_opow_succ h₁).trans_le
          ((Ordinal.opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hlt)).trans
            (ONote.omega0_le_oadd e₂ n₂ t₂))
        exact hlt1.ne h
      · exact heq
      · exfalso
        have hlt2 := (onote_oadd_lt_opow_succ h₂).trans_le
          ((Ordinal.opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hgt)).trans
            (ONote.omega0_le_oadd e₁ n₁ t₁))
        exact hlt2.ne h.symm
    obtain rfl : e₁ = e₂ := onote_nf_inj h₁.fst h₂.fst he
    have hn : (n₁ : ℕ) = (n₂ : ℕ) := by
      rcases lt_trichotomy (n₁ : ℕ) (n₂ : ℕ) with hlt | heq | hgt
      · exfalso
        have hlt1 : (ONote.oadd e₁ n₁ t₁).repr < ω ^ e₁.repr * ((n₁ : O) + 1) := by
          change ω ^ e₁.repr * (n₁ : O) + t₁.repr < ω ^ e₁.repr * ((n₁ : O) + 1)
          rw [mul_add_one]; exact (add_lt_add_iff_left _).2 h₁.snd'.repr_lt
        have hle2 : ω ^ e₁.repr * ((n₁ : O) + 1) ≤ (ONote.oadd e₁ n₂ t₂).repr := by
          have h3 : ((n₁ : O) + 1) ≤ (n₂ : O) := by rw [← Nat.cast_succ]; exact_mod_cast hlt
          exact (mul_le_mul_right h3 _).trans le_self_add
        exact (hlt1.trans_le hle2).ne h
      · exact heq
      · exfalso
        have hlt2 : (ONote.oadd e₁ n₂ t₂).repr < ω ^ e₁.repr * ((n₂ : O) + 1) := by
          change ω ^ e₁.repr * (n₂ : O) + t₂.repr < ω ^ e₁.repr * ((n₂ : O) + 1)
          rw [mul_add_one]; exact (add_lt_add_iff_left _).2 h₂.snd'.repr_lt
        have hle1 : ω ^ e₁.repr * ((n₂ : O) + 1) ≤ (ONote.oadd e₁ n₁ t₁).repr := by
          have h3 : ((n₂ : O) + 1) ≤ (n₁ : O) := by rw [← Nat.cast_succ]; exact_mod_cast hgt
          exact (mul_le_mul_right h3 _).trans le_self_add
        exact (hlt2.trans_le hle1).ne h.symm
    obtain rfl : n₁ = n₂ := PNat.eq hn
    have ht : t₁.repr = t₂.repr := (add_right_inj (ω ^ e₁.repr * (n₁ : O))).1 h
    obtain rfl : t₁ = t₂ := onote_nf_inj h₁.snd h₂.snd ht
    rfl

/-- Master pure-`R₁` cover reflection for `compileONote`:
if `d.repr < a.repr` (`a, d : NONote`) and `g` covers `compileONote a` above `lo`,
then `compileONote d` has a cover `h` strictly inside `(lo, g last)`. -/
theorem compileONote_reflect_lt :
    ∀ (a : NONote) (d : NONote), d.repr < a.repr →
      ∀ {lo : O} {g : Fin (size (compileONote a.val)) → O},
      covers rows 2 (compileONote a.val) g →
      lo < g ⟨0, (compileONote_pattern a).1⟩ →
      ∃ h : Fin (size (compileONote d.val)) → O,
        covers rows 2 (compileONote d.val) h ∧
        lo < h ⟨0, (compileONote_pattern d).1⟩ ∧
        h ⟨size (compileONote d.val) - 1, Nat.sub_lt (compileONote_pattern d).1 one_pos⟩ <
          g ⟨size (compileONote a.val) - 1, Nat.sub_lt (compileONote_pattern a).1 one_pos⟩ := by
  intro a
  -- Induction on `a.repr` (well-founded on `Ordinal`).
  generalize ha_eq : a.repr = α
  induction α using WellFoundedLT.induction generalizing a with
  | ind α ih =>
    intro d hda lo g hg hlo
    rcases a with ⟨ax, hax⟩
    cases ax with
    | zero =>
      simp [NONote.repr, ONote.repr] at ha_eq
      subst ha_eq
      exact (not_lt_zero hda).elim
    | oadd e n t =>
      cases e with
      | zero =>
        have ht0 : t = .zero := by
          by_contra hne
          have h1 : (0 : O) < t.repr := onote_repr_pos hne
          have h2 : t.repr < ω ^ ONote.zero.repr := hax.snd'.repr_lt
          simp only [ONote.repr, Ordinal.opow_zero] at h2
          exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
        subst ht0
        -- `compileONote (.oadd .zero n .zero) = tailCode (n + 1)`
        have hda_nat : d.repr < ((n : ℕ) : O) := by
          have h1 : (ONote.oadd .zero n .zero).repr = ((n : ℕ) : O) := by
            simp [ONote.repr]
          rw [← ha_eq] at hda
          exact h1 ▸ hda
        have hcomp_a : compileONote (.oadd .zero n .zero) = tailCode ((n : ℕ) + 1) :=
          compileONote_nat n .zero
        have hsize_a : size (compileONote (.oadd .zero n .zero)) = (n : ℕ) + 1 := by
          rw [hcomp_a, tailCode_size]
        -- `d` must be `.zero` or `.oadd .zero m .zero` with `m < n`.
        rcases d with ⟨dx, hdx⟩
        cases dx with
        | zero =>
          have hcomp_d : compileONote .zero = pointCode := compileONote_zero
          have hsize_d : size (compileONote .zero) = 1 := by rw [hcomp_d]; exact tailCode_size 1
          have hlt_sz : size (compileONote .zero) < size (compileONote (.oadd .zero n .zero)) := by
            have := n.pos; omega
          let h : Fin (size (compileONote .zero)) → O := fun i =>
            g ⟨i.1, i.2.trans hlt_sz⟩
          refine ⟨h, ⟨fun i j hij => hg.1 hij, ?_⟩, hlo,
            hg.1 (show (⟨size (compileONote .zero) - 1, (Nat.sub_lt (by omega) one_pos).trans hlt_sz⟩ :
              Fin (size (compileONote (.oadd .zero n .zero)))) <
              ⟨size (compileONote (.oadd .zero n .zero)) - 1, Nat.sub_lt (by omega) one_pos⟩ by
              change size (compileONote .zero) - 1 < size (compileONote (.oadd .zero n .zero)) - 1
              omega)⟩
          intro k hk i j hrel
          rcases Nat.eq_zero_or_pos k with rfl | hkp
          · exact hg.1.monotone (show i.1 ≤ j.1 from hrel)
          have heq : i.1 = j.1 := by have := lt_of_lt_of_eq i.2 hsize_d; have := lt_of_lt_of_eq j.2 hsize_d; omega
          obtain rfl : i = j := Fin.ext heq
          exact rows_refl hR hkp hk _
        | oadd de dm dt =>
          cases de with
          | zero =>
            have hdt0 : dt = .zero := by
              by_contra hne
              have h1 : (0 : O) < dt.repr := onote_repr_pos hne
              have h2 : dt.repr < ω ^ ONote.zero.repr := hdx.snd'.repr_lt
              simp only [ONote.repr, Ordinal.opow_zero] at h2
              exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
            subst hdt0
            have hmn : (dm : ℕ) < (n : ℕ) := by
              have : ((dm : ℕ) : O) < ((n : ℕ) : O) := by
                simpa [NONote.repr, ONote.repr] using hda_nat
              exact_mod_cast this
            have hcomp_d : compileONote (.oadd .zero dm .zero) = tailCode ((dm : ℕ) + 1) :=
              compileONote_nat dm .zero
            have hsize_d : size (compileONote (.oadd .zero dm .zero)) = (dm : ℕ) + 1 := by
              rw [hcomp_d, tailCode_size]
            have hlt_sz : size (compileONote (.oadd .zero dm .zero)) <
                size (compileONote (.oadd .zero n .zero)) := by omega
            let h : Fin (size (compileONote (.oadd .zero dm .zero))) → O := fun i =>
              g ⟨i.1, i.2.trans hlt_sz⟩
            refine ⟨h, ⟨fun i j hij => hg.1 hij, ?_⟩, hlo,
              hg.1 (show (⟨size (compileONote (.oadd .zero dm .zero)) - 1, (Nat.sub_lt (by omega) one_pos).trans hlt_sz⟩ :
                Fin (size (compileONote (.oadd .zero n .zero)))) <
                ⟨size (compileONote (.oadd .zero n .zero)) - 1, Nat.sub_lt (by omega) one_pos⟩ by
                change size (compileONote (.oadd .zero dm .zero)) - 1 <
                  size (compileONote (.oadd .zero n .zero)) - 1
                omega)⟩
            intro k hk i j hrel
            rcases Nat.eq_zero_or_pos k with rfl | hkp
            · exact hg.1.monotone (show i.1 ≤ j.1 from hrel)
            have hi' : i.1 < (dm : ℕ) + 1 := lt_of_lt_of_eq i.2 hsize_d
            have hj' : j.1 < (dm : ℕ) + 1 := lt_of_lt_of_eq j.2 hsize_d
            have hrel' : rel (tailCode ((dm : ℕ) + 1)) k i.1 j.1 := hcomp_d ▸ hrel
            have heq : i.1 = j.1 := (tailCode_rel hkp hk hi' hj').1 hrel'
            obtain rfl : i = j := Fin.ext heq
            exact rows_refl hR hkp hk _
          | oadd ded dem deu =>
            exfalso
            have hω : ω ≤ (ONote.oadd (ONote.oadd ded dem deu) dm dt).repr :=
              calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
                _ ≤ ω ^ (ONote.oadd ded dem deu).repr :=
                    Ordinal.opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (onote_repr_pos (by simp)))
                _ ≤ _ := ONote.omega0_le_oadd _ dm dt
            exact (hω.trans_lt hda_nat).not_ge (natCast_lt_omega0 n).le
      | oadd ed em eu =>
        -- `a = .oadd e n t` where `e = .oadd ed em eu` (`e.repr ≥ 1`).
        let e : ONote := .oadd ed em eu
        have he_nf : ONote.NF e := hax.fst
        have ht_nf : ONote.NF t := hax.snd
        have he'_nf : ONote.NF (predOne e) := predOne_nf he_nf
        let pe : NONote := ⟨predOne e, he'_nf⟩
        have hpe_lt_α : pe.repr < α := by
          rw [← ha_eq]
          change (predOne e).repr < (ONote.oadd e n t).repr
          have h1 : (predOne e).repr ≤ e.repr := by
            rw [← one_add_predOne_repr he_nf (by simp [e])]; exact le_add_self
          have h2 : e.repr < ω ^ e.repr := onote_repr_lt_opow he_nf
          exact (h1.trans_lt h2).trans_le (ONote.omega0_le_oadd e n t)
        let ce := compileONote (predOne e)
        have hce_pure : PureR1Code ce := compileONote_pureR1 pe
        let wc := wrapCode ce
        have hwc_pure : PureR1Code wc := wrapCode_pureR1 hce_pure
        have hwc_hz : HasZeroEdge wc := wrapCode_hasZeroEdge hce_pure.1.1
        -- Core Wrap Reflection: any `s < ω^e` embeds strictly inside `(lo', gw 0)` for any cover `gw` of `wc`.
        have hWrap : ∀ (s : ONote) (hs_nf : ONote.NF s), s.repr < ω ^ e.repr →
            ∀ {lo' : O} {gw : Fin (size wc) → O},
            covers rows 2 wc gw → lo' < gw ⟨0, hwc_pure.1.1⟩ →
            ∃ hs : Fin (size (compileONote s)) → O,
              covers rows 2 (compileONote s) hs ∧
              lo' < hs ⟨0, (compileONote_pattern ⟨s, hs_nf⟩).1⟩ ∧
              hs ⟨size (compileONote s) - 1, Nat.sub_lt (compileONote_pattern ⟨s, hs_nf⟩).1 one_pos⟩ <
                gw ⟨0, hwc_pure.1.1⟩ := by
          intro s
          induction s using (WellFounded.induction (measure noteWeight).wf) with
          | h s ihs =>
            intro hs_nf hs_lt lo' gw hgw hlo'
            have hlim0 : Order.IsSuccLimit (gw ⟨0, hwc_pure.1.1⟩) :=
              limit_first_of_hasZeroEdge hwc_hz hgw
            cases s with
            | zero =>
              exact cover_cast_bounds compileONote_zero (compileONote_pattern ⟨.zero, hs_nf⟩).1
                (by change 0 < size (tailCode 1); rw [tailCode_size]; exact one_pos)
                (tailCode_cover_in_limit one_pos hlim0 hlo')
            | oadd se sn st =>
              cases se with
              | zero =>
                have hst0 : st = .zero := by
                  by_contra hne
                  have h1 : (0 : O) < st.repr := onote_repr_pos hne
                  have h2 : st.repr < ω ^ (0 : O) := hs_nf.snd'.repr_lt
                  rw [Ordinal.opow_zero] at h2
                  exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
                subst hst0
                exact cover_cast_bounds (compileONote_nat sn .zero)
                  (compileONote_pattern ⟨.oadd .zero sn .zero, hs_nf⟩).1
                  (by rw [tailCode_size]; exact Nat.succ_pos _)
                  (tailCode_cover_in_limit (Nat.succ_pos _) hlim0 hlo')
              | oadd sed sem seu =>
                let se' : ONote := .oadd sed sem seu
                have hse_nf : ONote.NF se' := hs_nf.fst
                have hst_nf : ONote.NF st := hs_nf.snd
                have hse_lt_e : se'.repr < e.repr := by
                  have h1 : ω ^ se'.repr ≤ (ONote.oadd se' sn st).repr := ONote.omega0_le_oadd se' sn st
                  exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).1 (h1.trans_lt hs_lt)
                let pse : NONote := ⟨predOne se', predOne_nf hse_nf⟩
                have hpse_lt_pe : pse.repr < pe.repr := by
                  have h1 := one_add_predOne_repr hse_nf (by simp [se'])
                  have h2 := one_add_predOne_repr he_nf (by simp [e])
                  exact (add_lt_add_iff_left (1 : O)).1 (by change 1 + (predOne se').repr < 1 + (predOne e).repr; rw [h1, h2]; exact hse_lt_e)
                -- Single-wrap reflection: reflect `wrapCode (compileONote (predOne se'))` into `(lo_k, gw 0)`
                have hOneWrap : ∀ lo_k < gw ⟨0, hwc_pure.1.1⟩,
                    ∃ hw : Fin (size (wrapCode (compileONote (predOne se')))) → O,
                      covers rows 2 (wrapCode (compileONote (predOne se'))) hw ∧
                      lo_k < hw ⟨0, (wrapCode_pureR1 (compileONote_pureR1 pse)).1.1⟩ ∧
                      hw ⟨size (wrapCode (compileONote (predOne se'))) - 1,
                          Nat.sub_lt (wrapCode_pureR1 (compileONote_pureR1 pse)).1.1 one_pos⟩ <
                        gw ⟨0, hwc_pure.1.1⟩ := by
                  intro lo_k hlo_k
                  have hwc_sz : size wc = size ce + 1 := wrapCode_size ce
                  -- Extract cover `gin` of `ce = compileONote (predOne e)` inside `(gw 0, gw last]`
                  let gin : Fin (size ce) → O := fun i =>
                    gw ⟨i.1 + 1, by have := i.2; omega⟩
                  have hgin : covers rows 2 ce gin := by
                    refine ⟨fun i j hij => hgw.1 (by change i.1 + 1 < j.1 + 1; omega), ?_⟩
                    intro k hk i j hrel
                    rcases Nat.eq_zero_or_pos k with rfl | hkp
                    · exact hgw.1.monotone (by change i.1 + 1 ≤ j.1 + 1; exact Nat.add_le_add_right hrel 1)
                    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
                    · exact hgw.2 1 (by decide) ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩
                        ((wrapCode_rel1 (by have := i.2; omega) (by have := j.2; omega)).2
                          (Or.inr ⟨Nat.succ_pos _, Nat.succ_pos _, by simpa using hrel⟩))
                    · have heq : i.1 = j.1 := (hce_pure.2 i.1 j.1 i.2 j.2).1 hrel
                      obtain rfl : i = j := Fin.ext heq
                      exact rows_refl hR two_pos le_rfl _
                  have hgin0 : gw ⟨0, hwc_pure.1.1⟩ < gin ⟨0, hce_pure.1.1⟩ :=
                    hgw.1 (by change 0 < 0 + 1; omega)
                  have hgin_last : gin ⟨size ce - 1, Nat.sub_lt hce_pure.1.1 one_pos⟩ =
                      gw ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩ := by
                    dsimp only [gin]; congr 1; apply Fin.ext; dsimp; have := hce_pure.1.1; omega
                  -- Apply outer IH `ih` to `(pe, pse)` on `gin`!
                  obtain ⟨hu, hhu, hhu0, hhu_lt⟩ := ih pe.repr hpe_lt_α pe rfl pse hpse_lt_pe hgin hgin0
                  rw [hgin_last] at hhu_lt
                  -- Form cover `v` of `wrapCode (compileONote (predOne se'))` starting at `gw 0`, all `< gw last`!
                  let wse := wrapCode (compileONote (predOne se'))
                  have hwse_pure : PureR1Code wse := wrapCode_pureR1 (compileONote_pureR1 pse)
                  have hwse_sz : size wse = size (compileONote (predOne se')) + 1 := wrapCode_size _
                  have hrow0last : rows 1 (gw ⟨0, hwc_pure.1.1⟩) (gw ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩) :=
                    hgw.2 1 (by decide) ⟨0, hwc_pure.1.1⟩ ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩
                      ((wrapCode_rel1 (by dsimp; have := hce_pure.1.1; omega)
                        (by dsimp; have := hce_pure.1.1; omega)).2 (Or.inl rfl))
                  let v : Fin (size wse) → O := fun i =>
                    if hi0 : i.1 = 0 then gw ⟨0, hwc_pure.1.1⟩
                    else hu ⟨i.1 - 1, by change i.1 - 1 < size (compileONote (predOne se')); have := lt_of_lt_of_eq i.2 hwse_sz; omega⟩
                  have hv_lt : ∀ i : Fin (size wse), v i < gw ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩ := by
                    intro i
                    dsimp only [v]
                    split_ifs with hi0
                    · exact hgw.1 (show (⟨0, hwc_pure.1.1⟩ : Fin (size wc)) <
                        ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩ by
                        change 0 < size wc - 1; have := hce_pure.1.1; omega)
                    · have hi_lt : i.1 - 1 < size (compileONote (predOne se')) := by
                        have := lt_of_lt_of_eq i.2 hwse_sz; omega
                      have hsz_pse : 0 < size (compileONote (predOne se')) := (compileONote_pattern pse).1
                      exact (hhu.1.monotone (show (⟨i.1 - 1, hi_lt⟩ :
                        Fin (size (compileONote (predOne se')))) ≤
                        ⟨size (compileONote (predOne se')) - 1, Nat.sub_lt hsz_pse one_pos⟩ by
                        change i.1 - 1 ≤ size (compileONote (predOne se')) - 1; omega)).trans_lt hhu_lt
                  have hv_mono : StrictMono v := by
                    intro i j hij
                    dsimp only [v]
                    by_cases hi0 : i.1 = 0
                    · rw [dif_pos hi0, dif_neg (by omega)]
                      exact hhu0.trans_le (hhu.1.monotone (show (⟨0, (compileONote_pattern pse).1⟩ : Fin _) ≤ _ from Nat.zero_le _))
                    · rw [dif_neg hi0, dif_neg (by omega)]
                      exact hhu.1 (show i.1 - 1 < j.1 - 1 by omega)
                  have hv_cov : covers rows 2 wse v := by
                    refine ⟨hv_mono, ?_⟩
                    intro k hk i j hrel
                    rcases Nat.eq_zero_or_pos k with rfl | hkp
                    · exact (hR.1 _ _).2 (hv_mono.monotone (Fin.le_iff_val_le_val.2 (by simpa only [rel, if_true] using hrel)))
                    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
                    · rcases (wrapCode_rel1 (lt_of_lt_of_eq i.2 hwse_sz)
                          (lt_of_lt_of_eq j.2 hwse_sz)).1 hrel with hi0 | ⟨hi1, hj1, hr1⟩
                      · have hvi : v i = gw ⟨0, hwc_pure.1.1⟩ := by dsimp only [v]; rw [dif_pos hi0]
                        rw [hvi]
                        have h1 : gw ⟨0, hwc_pure.1.1⟩ ≤ v j :=
                          hv_mono.monotone (show (⟨0, hwse_pure.1.1⟩ : Fin (size wse)) ≤ j from Nat.zero_le _)
                        exact RnUpperWitness.rows1_between' hR h1 (hv_lt j).le hrow0last
                      · dsimp only [v]
                        rw [dif_neg (show i.1 ≠ 0 by omega), dif_neg (show j.1 ≠ 0 by omega)]
                        exact hhu.2 1 (by decide) _ _ hr1
                    · have heq : i.1 = j.1 := (hwse_pure.2 i.1 j.1 i.2 j.2).1 hrel
                      obtain rfl : i = j := Fin.ext heq
                      exact rows_refl hR two_pos le_rfl _
                  -- Reflect `v` below `gw 0` with parameter `lo_k < gw 0` using `hrow0last`!
                  let vp : ℕ → O := fun _ => lo_k
                  obtain ⟨hw, hhw_lt, hst⟩ :=
                    r2_row1_reflect_sameType (n := 1) hR hrow0last v hv_lt vp (fun _ _ => hlo_k)
                  have hhw_cov : covers rows 2 wse hw := by
                    refine ⟨?_, ?_⟩
                    · intro i j hij
                      have h1 := (hst i.1 (i.2.trans (Nat.lt_succ_self _)) j.1 (j.2.trans (Nat.lt_succ_self _))).1
                      have h2 := (hst j.1 (j.2.trans (Nat.lt_succ_self _)) i.1 (i.2.trans (Nat.lt_succ_self _))).1
                      simp only [dif_pos i.2, dif_pos j.2, Fin.eta] at h1 h2
                      exact lt_of_le_of_ne (h1.1 (hv_mono hij).le)
                        (fun heq => (hv_mono hij).not_ge (h2.2 heq.symm.le))
                    · intro k hk i j hrel
                      have hst_ij := hst i.1 (i.2.trans (Nat.lt_succ_self _)) j.1 (j.2.trans (Nat.lt_succ_self _))
                      simp only [dif_pos i.2, dif_pos j.2, Fin.eta] at hst_ij
                      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
                      · have hij : i ≤ j := Fin.le_iff_val_le_val.2 (by simpa only [rel, if_true] using hrel)
                        exact (hR.1 _ _).2 (hst_ij.1.1 (hv_mono.monotone hij))
                      · exact hst_ij.2.1.1 (hv_cov.2 1 (by decide) i j hrel)
                      · exact hst_ij.2.2.1 (hv_cov.2 2 le_rfl i j hrel)
                  have hhw_lo : lo_k < hw ⟨0, hwse_pure.1.1⟩ := by
                    have h1 := (hst (size wse) (Nat.lt_succ_self _) 0 (hwse_pure.1.1.trans (Nat.lt_succ_self _))).1
                    have h2 := (hst 0 (hwse_pure.1.1.trans (Nat.lt_succ_self _)) (size wse) (Nat.lt_succ_self _)).1
                    simp only [dif_neg (lt_irrefl _), dif_pos hwse_pure.1.1, vp] at h1 h2
                    have hlo_v0 : lo_k < v ⟨0, hwse_pure.1.1⟩ := by
                      dsimp only [v]; rw [dif_pos rfl]; exact hlo_k
                    exact lt_of_le_of_ne (h1.1 hlo_v0.le)
                      (fun heq => hlo_v0.not_ge (h2.2 heq.symm.le))
                  exact ⟨hw, hhw_cov, hhw_lo, hhw_lt _⟩
                -- Iterate `hOneWrap` `sn` times to get `serialRep (wrapCode ...) sn` inside `(lo', gw 0)`!
                let wse := wrapCode (compileONote (predOne se'))
                have hwse_pure : PureR1Code wse := wrapCode_pureR1 (compileONote_pureR1 pse)
                have hRep : ∀ (m : ℕ) (hm : 1 ≤ m),
                    ∃ hrep : Fin (size (serialRep wse m)) → O,
                      covers rows 2 (serialRep wse m) hrep ∧
                      lo' < hrep ⟨0, (serialRep_pattern hwse_pure.1 (by omega)).1⟩ ∧
                      hrep ⟨size (serialRep wse m) - 1,
                          Nat.sub_lt (serialRep_pattern hwse_pure.1 (by omega)).1 one_pos⟩ <
                        gw ⟨0, hwc_pure.1.1⟩ := by
                  intro m hm
                  induction m with
                  | zero => omega
                  | succ m ihm =>
                    rcases m with _ | m
                    · exact hOneWrap lo' hlo'
                    · obtain ⟨hL, hhL, hhL0, hhL_lt⟩ := ihm (by omega)
                      obtain ⟨hR', hhR', hgap, hhR'_lt⟩ := hOneWrap _ hhL_lt
                      obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                        serialCat_cover (serialRep_pattern hwse_pure.1 (by omega)) hwse_pure.1 hhL hhR' hgap
                      exact ⟨hcat, hhcat, hhcat0.symm ▸ hhL0, hhcat_last.symm ▸ hhR'_lt⟩
                obtain ⟨hterm, hhterm, hhterm0, hhterm_lt⟩ := hRep sn.1 sn.pos
                cases st with
                | zero =>
                  exact cover_cast_bounds (compileONote_oadd_zero (d := sed) (m := sem) (u := seu) (n := sn))
                    (compileONote_pattern ⟨.oadd se' sn .zero, hs_nf⟩).1
                    (serialRep_pattern hwse_pure.1 sn.pos).1
                    ⟨hterm, hhterm, hhterm0, hhterm_lt⟩
                | oadd ste stn sts =>
                  cases ste with
                  | zero =>
                    have hsts0 : sts = .zero := by
                      by_contra hne
                      have h1 : (0 : O) < sts.repr := onote_repr_pos hne
                      have h2 : sts.repr < ω ^ ONote.zero.repr := hst_nf.snd'.repr_lt
                      simp only [ONote.repr, Ordinal.opow_zero] at h2
                      exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
                    subst hsts0
                    obtain ⟨htail, hhtail, hgap, hhtail_lt⟩ :=
                      tailCode_cover_in_limit stn.pos hlim0 hhterm_lt
                    obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                      serialCat_cover (serialRep_pattern hwse_pure.1 sn.pos)
                        (tailCode_pureR1 stn.pos).1 hhterm hhtail hgap
                    exact cover_cast_bounds
                      (compileONote_oadd_nat (d := sed) (m := sem) (u := seu) (n := sn) (k := stn) (s := .zero))
                      (compileONote_pattern ⟨.oadd se' sn (.oadd .zero stn .zero), hs_nf⟩).1
                      (serialCat_pattern (serialRep_pattern hwse_pure.1 sn.pos) (tailCode_pureR1 stn.pos).1).1
                      ⟨hcat, hhcat, hhcat0.symm ▸ hhterm0, hhcat_last.symm ▸ hhtail_lt⟩
                  | oadd std stm stu =>
                    let st' : ONote := .oadd (.oadd std stm stu) stn sts
                    have hst'_lt : st'.repr < ω ^ e.repr :=
                      hs_nf.snd'.repr_lt.trans ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hse_lt_e)
                    have hw_lt : noteWeight st' < noteWeight (.oadd se' sn st') := by
                      simp [noteWeight, st', se']
                    obtain ⟨htail, hhtail, hgap, hhtail_lt⟩ :=
                      ihs st' hw_lt hst_nf hst'_lt hgw hhterm_lt
                    obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                      serialCat_cover (serialRep_pattern hwse_pure.1 sn.pos)
                        (compileONote_pattern ⟨st', hst_nf⟩) hhterm hhtail hgap
                    exact cover_cast_bounds
                      (compileONote_oadd_oadd (d := sed) (m := sem) (u := seu) (n := sn)
                        (td := std) (tm := stm) (tu := stu) (tn := stn) (ts := sts))
                      (compileONote_pattern ⟨.oadd se' sn st', hs_nf⟩).1
                      (serialCat_pattern (serialRep_pattern hwse_pure.1 sn.pos)
                        (compileONote_pattern ⟨st', hst_nf⟩)).1
                      ⟨hcat, hhcat, hhcat0.symm ▸ hhterm0, hhcat_last.symm ▸ hhtail_lt⟩
        -- Now decompose `g` (covering `compileONote (.oadd e n t)`) into `gterm` (`serialRep wc n`) and tail!
        let term := serialRep wc (n : ℕ)
        have hterm_pat : pattern 2 term := serialRep_pattern hwc_pure.1 n.pos
        have hterm_extract :
            ∃ gterm : Fin (size term) → O,
              covers rows 2 term gterm ∧
              gterm ⟨0, hterm_pat.1⟩ = g ⟨0, (compileONote_pattern ⟨.oadd e n t, hax⟩).1⟩ ∧
              (t = .zero →
                gterm ⟨size term - 1, Nat.sub_lt hterm_pat.1 one_pos⟩ =
                  g ⟨size (compileONote (.oadd e n t)) - 1,
                    Nat.sub_lt (compileONote_pattern ⟨.oadd e n t, hax⟩).1 one_pos⟩) ∧
              (t ≠ .zero →
                gterm ⟨size term - 1, Nat.sub_lt hterm_pat.1 one_pos⟩ <
                  g ⟨size (compileONote (.oadd e n t)) - 1,
                    Nat.sub_lt (compileONote_pattern ⟨.oadd e n t, hax⟩).1 one_pos⟩) := by
          cases t with
          | zero =>
            obtain ⟨g', hg', hg'0, hg'last⟩ := covers_cast_eq
              (compileONote_oadd_zero (d := ed) (m := em) (u := eu) (n := n))
              (compileONote_pattern ⟨.oadd e n .zero, hax⟩).1 hterm_pat.1 hg
            exact ⟨g', hg', hg'0, fun _ => hg'last, fun h => (h rfl).elim⟩
          | oadd te tn ts =>
            cases te with
            | zero =>
              obtain ⟨g', hg', hg'0, hg'last⟩ := covers_cast_eq
                (compileONote_oadd_nat (d := ed) (m := em) (u := eu) (n := n) (k := tn) (s := ts))
                (compileONote_pattern ⟨.oadd e n (.oadd .zero tn ts), hax⟩).1
                (serialCat_pattern hterm_pat (tailCode_pureR1 tn.pos).1).1 hg
              obtain ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast⟩ :=
                serialCat_split hterm_pat (tailCode_pureR1 tn.pos).1 hg'
              exact ⟨gL, hgL, hgL0.trans hg'0, fun h => (by simp at h),
                fun _ => hgap.trans_le ((hgR.1.monotone (show (⟨0, (tailCode_pureR1 tn.pos).1.1⟩ : Fin _) ≤ _ from Nat.zero_le _)).trans (hgRlast.trans hg'last).le)⟩
            | oadd td tm tu =>
              let t' : ONote := .oadd (.oadd td tm tu) tn ts
              obtain ⟨g', hg', hg'0, hg'last⟩ := covers_cast_eq
                (compileONote_oadd_oadd (d := ed) (m := em) (u := eu) (n := n)
                  (td := td) (tm := tm) (tu := tu) (tn := tn) (ts := ts))
                (compileONote_pattern ⟨.oadd e n t', hax⟩).1
                (serialCat_pattern hterm_pat (compileONote_pattern ⟨t', ht_nf⟩)).1 hg
              obtain ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast⟩ :=
                serialCat_split hterm_pat (compileONote_pattern ⟨t', ht_nf⟩) hg'
              exact ⟨gL, hgL, hgL0.trans hg'0, fun h => (by simp at h),
                fun _ => hgap.trans_le ((hgR.1.monotone (show (⟨0, (compileONote_pattern ⟨t', ht_nf⟩).1⟩ : Fin _) ≤ _ from Nat.zero_le _)).trans (hgRlast.trans hg'last).le)⟩
        obtain ⟨gterm, hgterm, hgterm0, hgterm_eq, hgterm_lt⟩ := hterm_extract
        have hgterm_le : gterm ⟨size term - 1, Nat.sub_lt hterm_pat.1 one_pos⟩ ≤
            g ⟨size (compileONote (.oadd e n t)) - 1,
              Nat.sub_lt (compileONote_pattern ⟨.oadd e n t, hax⟩).1 one_pos⟩ := by
          by_cases ht0 : t = .zero
          · exact (hgterm_eq ht0).le
          · exact (hgterm_lt ht0).le
        have hlo_term : lo < gterm ⟨0, hterm_pat.1⟩ := hgterm0.symm ▸ hlo
        -- Split on `d.repr < ω^e * n` vs `ω^e * n ≤ d.repr`.
        by_cases hd_small : d.repr < ω ^ e.repr
        · obtain ⟨gw, hgw, hgw0, hgw_le⟩ := serialRep_first hwc_pure.1 n.pos hgterm
          obtain ⟨hd_cov, hhd, hhd0, hhd_lt⟩ := hWrap d.val d.2 hd_small hgw (hgw0.symm ▸ hlo_term)
          have h0_lt_last : gw ⟨0, hwc_pure.1.1⟩ < gw ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩ :=
            hgw.1 (by change 0 < size wc - 1; rw [wrapCode_size]; have := hce_pure.1.1; omega)
          exact ⟨hd_cov, hhd, hhd0, hhd_lt.trans (h0_lt_last.trans_le (hgw_le.trans hgterm_le))⟩
        · -- `ω^e ≤ d.repr < ω^e * n + t`, so `d = .oadd de dn dt` with `de.repr = e.repr` and `dn ≤ n`.
          rcases d with ⟨dx, hdx⟩
          cases dx with
          | zero =>
            exfalso; exact hd_small (opow_pos _ omega0_pos)
          | oadd de dn dt =>
            have hde_le : de.repr ≤ e.repr := by
              by_contra hgt
              have hlt : e.repr < de.repr := lt_of_not_ge hgt
              have h1 : (ONote.oadd e n t).repr < ω ^ de.repr :=
                (onote_oadd_lt_opow_succ hax).trans_le
                  (Ordinal.opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hlt))
              have h1' : α < ω ^ de.repr := ha_eq ▸ h1
              exact hda.not_ge (h1'.le.trans (ONote.omega0_le_oadd de dn dt))
            have hde_ge : e.repr ≤ de.repr := by
              by_contra hlt
              have hlt' : de.repr < e.repr := lt_of_not_ge hlt
              have h1 : (ONote.oadd de dn dt).repr < ω ^ e.repr :=
                (onote_oadd_lt_opow_succ hdx).trans_le
                  (Ordinal.opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hlt'))
              exact hd_small h1
            have hde_eq : de.repr = e.repr := le_antisymm hde_le hde_ge
            have hde_eq_note : de = e := onote_nf_inj hdx.fst he_nf hde_eq
            subst hde_eq_note
            have hdn_le : (dn : ℕ) ≤ (n : ℕ) := by
              by_contra hgt
              have hlt : (n : ℕ) + 1 ≤ (dn : ℕ) := by omega
              have h1 : (ONote.oadd e n t).repr < ω ^ e.repr * ((n : O) + 1) := by
                change ω ^ e.repr * (n : O) + t.repr < ω ^ e.repr * ((n : O) + 1)
                rw [mul_add_one]
                exact (add_lt_add_iff_left _).2 hax.snd'.repr_lt
              have h2 : ω ^ e.repr * ((n : O) + 1) ≤ (ONote.oadd e dn dt).repr := by
                have h3 : ((n : O) + 1) ≤ (dn : O) := by
                  rw [← Nat.cast_succ]; exact_mod_cast hlt
                exact (mul_le_mul_right h3 _).trans le_self_add
              have h1' : α < ω ^ e.repr * ((n : O) + 1) := ha_eq ▸ h1
              exact hda.not_ge (h1'.le.trans h2)
            rcases hdn_le.lt_or_eq with hdn_lt | hdn_eq
            · -- `dn < n`: take first `dn` copies of `wc` plus `(dn+1)`-th copy `gw`!
              obtain ⟨gL, gw, hgL, hgw, hgL0, hgapL, hgw_le⟩ :=
                serialRep_take hwc_pure.1 dn.pos hdn_lt hgterm
              have hlim_gw : Order.IsSuccLimit (gw ⟨0, hwc_pure.1.1⟩) :=
                limit_first_of_hasZeroEdge hwc_hz hgw
              have h0_lt_last : gw ⟨0, hwc_pure.1.1⟩ < gw ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩ :=
                hgw.1 (by change 0 < size wc - 1; rw [wrapCode_size]; have := hce_pure.1.1; omega)
              have hgw_last_le : gw ⟨size wc - 1, Nat.sub_lt hwc_pure.1.1 one_pos⟩ ≤
                  g ⟨size (compileONote (.oadd e n t)) - 1,
                    Nat.sub_lt (compileONote_pattern ⟨.oadd e n t, hax⟩).1 one_pos⟩ :=
                hgw_le.trans hgterm_le
              cases dt with
              | zero =>
                exact cover_cast_bounds
                  (compileONote_oadd_zero (d := ed) (m := em) (u := eu) (n := dn))
                  (compileONote_pattern ⟨.oadd e dn .zero, hdx⟩).1
                  (serialRep_pattern hwc_pure.1 dn.pos).1
                  ⟨gL, hgL, hgL0.symm ▸ hlo_term,
                    hgapL.trans (h0_lt_last.trans_le hgw_last_le)⟩
              | oadd dte dtn dts =>
                cases dte with
                | zero =>
                  have hdts0 : dts = .zero := by
                    by_contra hne
                    have h1 : (0 : O) < dts.repr := onote_repr_pos hne
                    have h2 : dts.repr < ω ^ ONote.zero.repr := hdx.snd.snd'.repr_lt
                    simp only [ONote.repr, Ordinal.opow_zero] at h2
                    exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
                  subst hdts0
                  obtain ⟨htail, hhtail, hgapR, hhtail_lt⟩ :=
                    tailCode_cover_in_limit dtn.pos hlim_gw hgapL
                  obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                    serialCat_cover (serialRep_pattern hwc_pure.1 dn.pos)
                      (tailCode_pureR1 dtn.pos).1 hgL hhtail hgapR
                  exact cover_cast_bounds
                    (compileONote_oadd_nat (d := ed) (m := em) (u := eu) (n := dn) (k := dtn) (s := .zero))
                    (compileONote_pattern ⟨.oadd e dn (.oadd .zero dtn .zero), hdx⟩).1
                    (serialCat_pattern (serialRep_pattern hwc_pure.1 dn.pos) (tailCode_pureR1 dtn.pos).1).1
                    ⟨hcat, hhcat, hhcat0.symm ▸ (hgL0.symm ▸ hlo_term),
                      hhcat_last.symm ▸ (hhtail_lt.trans (h0_lt_last.trans_le hgw_last_le))⟩
                | oadd dtd dtm dtu =>
                  let dt' : ONote := .oadd (.oadd dtd dtm dtu) dtn dts
                  obtain ⟨htail, hhtail, hgapR, hhtail_lt⟩ :=
                    hWrap dt' hdx.snd hdx.snd'.repr_lt hgw hgapL
                  obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                    serialCat_cover (serialRep_pattern hwc_pure.1 dn.pos)
                      (compileONote_pattern ⟨dt', hdx.snd⟩) hgL hhtail hgapR
                  exact cover_cast_bounds
                    (compileONote_oadd_oadd (d := ed) (m := em) (u := eu) (n := dn)
                      (td := dtd) (tm := dtm) (tu := dtu) (tn := dtn) (ts := dts))
                    (compileONote_pattern ⟨.oadd e dn dt', hdx⟩).1
                    (serialCat_pattern (serialRep_pattern hwc_pure.1 dn.pos)
                      (compileONote_pattern ⟨dt', hdx.snd⟩)).1
                    ⟨hcat, hhcat, hhcat0.symm ▸ (hgL0.symm ▸ hlo_term),
                      hhcat_last.symm ▸ (hhtail_lt.trans (h0_lt_last.trans_le hgw_last_le))⟩
            · -- `dn = n`, so `dt.repr < t.repr` (and `t ≠ .zero`).
              have hdn_eq' : dn = n := PNat.eq hdn_eq
              subst hdn_eq'
              have hdt_lt_t : dt.repr < t.repr := by
                have h1 : ω ^ e.repr * (dn : O) + dt.repr < ω ^ e.repr * (dn : O) + t.repr := by
                  rw [← ha_eq] at hda
                  exact hda
                exact (add_lt_add_iff_left _).1 h1
              cases t with
              | zero => exact (not_lt_zero hdt_lt_t).elim
              | oadd te tn ts =>
                cases dt with
                | zero =>
                  exact cover_cast_bounds
                    (compileONote_oadd_zero (d := ed) (m := em) (u := eu) (n := dn))
                    (compileONote_pattern ⟨.oadd e dn .zero, hdx⟩).1 hterm_pat.1
                    ⟨gterm, hgterm, hlo_term, hgterm_lt (by simp)⟩
                | oadd dte dtn dts =>
                  cases te with
                  | zero =>
                    have hts0 : ts = .zero := by
                      by_contra hne
                      have h1 : (0 : O) < ts.repr := onote_repr_pos hne
                      have h2 : ts.repr < ω ^ ONote.zero.repr := ht_nf.snd'.repr_lt
                      simp only [ONote.repr, Ordinal.opow_zero] at h2
                      exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
                    subst hts0
                    -- `t = tn` (finite), so `dt = dtn < tn` (finite).
                    cases dte with
                    | zero =>
                      have hdts0 : dts = .zero := by
                        by_contra hne
                        have h1 : (0 : O) < dts.repr := onote_repr_pos hne
                        have h2 : dts.repr < ω ^ ONote.zero.repr := hdx.snd.snd'.repr_lt
                        simp only [ONote.repr, Ordinal.opow_zero] at h2
                        exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
                      subst hdts0
                      have hdtn_lt : (dtn : ℕ) < (tn : ℕ) := by
                        have : ((dtn : ℕ) : O) < ((tn : ℕ) : O) := by
                          simpa [ONote.repr] using hdt_lt_t
                        exact_mod_cast this
                      obtain ⟨g', hg', hg'0, hg'last⟩ := covers_cast_eq
                        (compileONote_oadd_nat (d := ed) (m := em) (u := eu) (n := dn) (k := tn) (s := .zero))
                        (compileONote_pattern ⟨.oadd e dn (.oadd .zero tn .zero), hax⟩).1
                        (serialCat_pattern hterm_pat (tailCode_pureR1 tn.pos).1).1 hg
                      obtain ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast⟩ :=
                        serialCat_split hterm_pat (tailCode_pureR1 tn.pos).1 hg'
                      have hlt_sz : size (tailCode (dtn : ℕ)) < size (tailCode (tn : ℕ)) := by
                        rw [tailCode_size, tailCode_size]; exact hdtn_lt
                      let hR' : Fin (size (tailCode (dtn : ℕ))) → O := fun i =>
                        gR ⟨i.1, i.2.trans hlt_sz⟩
                      have hhR' : covers rows 2 (tailCode (dtn : ℕ)) hR' := by
                        refine ⟨fun i j hij => hgR.1 hij, ?_⟩
                        intro k hk i j hrel
                        rcases Nat.eq_zero_or_pos k with rfl | hkp
                        · exact (hR.1 _ _).2 (hgR.1.monotone (show (⟨i.1, i.2.trans hlt_sz⟩ : Fin _) ≤ _ from hrel))
                        have heq : i.1 = j.1 :=
                          (tailCode_rel hkp hk (by simpa [tailCode_size] using i.2)
                            (by simpa [tailCode_size] using j.2)).1 hrel
                        obtain rfl : i = j := Fin.ext heq
                        exact rows_refl hR hkp hk _
                      obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                        serialCat_cover hterm_pat (tailCode_pureR1 dtn.pos).1 hgL hhR' hgap
                      exact cover_cast_bounds
                        (compileONote_oadd_nat (d := ed) (m := em) (u := eu) (n := dn) (k := dtn) (s := .zero))
                        (compileONote_pattern ⟨.oadd e dn (.oadd .zero dtn .zero), hdx⟩).1
                        (serialCat_pattern hterm_pat (tailCode_pureR1 dtn.pos).1).1
                        ⟨hcat, hhcat, hhcat0.symm ▸ (hgL0.trans hg'0).symm ▸ hlo, by
                          rw [hhcat_last, ← hg'last, ← hgRlast]
                          exact hgR.1 (by change size (tailCode (dtn : ℕ)) - 1 < size (tailCode (tn : ℕ)) - 1
                                          rw [tailCode_size, tailCode_size]; have := dtn.pos; omega)⟩
                    | oadd dtd dtm dtu =>
                      exfalso
                      have hω : ω ≤ (ONote.oadd (ONote.oadd dtd dtm dtu) dtn dts).repr :=
                        calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
                          _ ≤ ω ^ (ONote.oadd dtd dtm dtu).repr :=
                              Ordinal.opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (onote_repr_pos (by simp)))
                          _ ≤ _ := ONote.omega0_le_oadd _ dtn dts
                      have htn_lt : (ONote.oadd .zero tn .zero).repr < ω := by
                        simpa [ONote.repr] using natCast_lt_omega0 tn
                      exact (hω.trans_lt hdt_lt_t).not_ge htn_lt.le
                  | oadd td tm tu =>
                    let t' : ONote := .oadd (.oadd td tm tu) tn ts
                    obtain ⟨g', hg', hg'0, hg'last⟩ := covers_cast_eq
                      (compileONote_oadd_oadd (d := ed) (m := em) (u := eu) (n := dn)
                        (td := td) (tm := tm) (tu := tu) (tn := tn) (ts := ts))
                      (compileONote_pattern ⟨.oadd e dn t', hax⟩).1
                      (serialCat_pattern hterm_pat (compileONote_pattern ⟨t', ht_nf⟩)).1 hg
                    obtain ⟨gL, gR, hgL, hgR, hgL0, hgap, hgRlast⟩ :=
                      serialCat_split hterm_pat (compileONote_pattern ⟨t', ht_nf⟩) hg'
                    cases dte with
                    | zero =>
                      have hdts0 : dts = .zero := by
                        by_contra hne
                        have h1 : (0 : O) < dts.repr := onote_repr_pos hne
                        have h2 : dts.repr < ω ^ ONote.zero.repr := hdx.snd.snd'.repr_lt
                        simp only [ONote.repr, Ordinal.opow_zero] at h2
                        exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
                      subst hdts0
                      have ht'_hz : HasZeroEdge (compileONote t') :=
                        (compileONote_spec t' ht_nf).2.1 (by intro _ _; simp [t']) (by simp [t'])
                      have hlim_gR : Order.IsSuccLimit (gR ⟨0, (compileONote_pattern ⟨t', ht_nf⟩).1⟩) :=
                        limit_first_of_hasZeroEdge ht'_hz hgR
                      obtain ⟨htail, hhtail, hgapR, hhtail_lt⟩ :=
                        tailCode_cover_in_limit dtn.pos hlim_gR hgap
                      obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                        serialCat_cover hterm_pat (tailCode_pureR1 dtn.pos).1 hgL hhtail hgapR
                      have h0_lt_last : gR ⟨0, (compileONote_pattern ⟨t', ht_nf⟩).1⟩ <
                          gR ⟨size (compileONote t') - 1, Nat.sub_lt (compileONote_pattern ⟨t', ht_nf⟩).1 one_pos⟩ := by
                        rcases ht'_hz with ⟨j, hj0, hjs, _⟩
                        exact hgR.1 (by change 0 < size (compileONote t') - 1; omega)
                      exact cover_cast_bounds
                        (compileONote_oadd_nat (d := ed) (m := em) (u := eu) (n := dn) (k := dtn) (s := .zero))
                        (compileONote_pattern ⟨.oadd e dn (.oadd .zero dtn .zero), hdx⟩).1
                        (serialCat_pattern hterm_pat (tailCode_pureR1 dtn.pos).1).1
                        ⟨hcat, hhcat, hhcat0.symm ▸ (hgL0.trans hg'0).symm ▸ hlo, by
                          rw [hhcat_last, ← hg'last, ← hgRlast]
                          exact hhtail_lt.trans h0_lt_last⟩
                    | oadd dtd dtm dtu =>
                      let dt' : ONote := .oadd (.oadd dtd dtm dtu) dtn dts
                      have ht'_lt_α : t'.repr < α := by
                        rw [← ha_eq]
                        have h1 : t'.repr < ω ^ e.repr := hax.snd'.repr_lt
                        exact h1.trans_le (ONote.omega0_le_oadd e dn t')
                      obtain ⟨htail, hhtail, hgapR, hhtail_lt⟩ :=
                        ih t'.repr ht'_lt_α ⟨t', ht_nf⟩ rfl ⟨dt', hdx.snd⟩ hdt_lt_t hgR hgap
                      obtain ⟨hcat, hhcat, hhcat0, hhcat_last⟩ :=
                        serialCat_cover hterm_pat (compileONote_pattern ⟨dt', hdx.snd⟩) hgL hhtail hgapR
                      exact cover_cast_bounds
                        (compileONote_oadd_oadd (d := ed) (m := em) (u := eu) (n := dn)
                          (td := dtd) (tm := dtm) (tu := dtu) (tn := dtn) (ts := dts))
                        (compileONote_pattern ⟨.oadd e dn dt', hdx⟩).1
                        (serialCat_pattern hterm_pat (compileONote_pattern ⟨dt', hdx.snd⟩)).1
                        ⟨hcat, hhcat, hhcat0.symm ▸ (hgL0.trans hg'0).symm ▸ hlo,
                          hhcat_last.symm ▸ (hgRlast.trans hg'last).symm ▸ hhtail_lt⟩

/-- Direct corollary for `jumpTail`: for all `0 < d.repr < a.repr`, any cover `g` of `jumpTail a`
above `lo` yields a cover `h` of `jumpTail d` strictly inside `(lo, g last)`. -/
theorem jumpTail_reflect_lt {a d : NONote} (hd0 : 0 < d.repr) (hda : d.repr < a.repr)
    {lo : O} {g : Fin (size (jumpTail a.val)) → O}
    (hg : covers rows 2 (jumpTail a.val) g) (hlo : lo < g ⟨0, jumpTail_size_pos a⟩) :
    ∃ h : Fin (size (jumpTail d.val)) → O,
      covers rows 2 (jumpTail d.val) h ∧
      lo < h ⟨0, jumpTail_size_pos d⟩ ∧
      h ⟨size (jumpTail d.val) - 1, Nat.sub_lt (jumpTail_size_pos d) one_pos⟩ <
        g ⟨size (jumpTail a.val) - 1, Nat.sub_lt (jumpTail_size_pos a) one_pos⟩ := by
  rcases a with ⟨ax, hax⟩
  rcases d with ⟨dx, hdx⟩
  cases ax with
  | zero => exact (not_lt_zero (hd0.trans hda)).elim
  | oadd ae an at' =>
    cases ae with
    | zero =>
      have hat0 : at' = .zero := by
        by_contra hne
        have h1 : (0 : O) < at'.repr := onote_repr_pos hne
        have h2 : at'.repr < ω ^ ONote.zero.repr := hax.snd'.repr_lt
        simp only [ONote.repr, Ordinal.opow_zero] at h2
        exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
      subst hat0
      cases dx with
      | zero => exact (lt_irrefl _ hd0).elim
      | oadd de dn dt =>
        cases de with
        | zero =>
          have hdt0 : dt = .zero := by
            by_contra hne
            have h1 : (0 : O) < dt.repr := onote_repr_pos hne
            have h2 : dt.repr < ω ^ ONote.zero.repr := hdx.snd'.repr_lt
            simp only [ONote.repr, Ordinal.opow_zero] at h2
            exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le
          subst hdt0
          have hmn : (dn : ℕ) < (an : ℕ) := by
            have : ((dn : ℕ) : O) < ((an : ℕ) : O) := by
              simpa [NONote.repr, ONote.repr] using hda
            exact_mod_cast this
          simp only [jumpTail] at hg hlo ⊢
          have hsz_d : size (tailCode (dn : ℕ)) = (dn : ℕ) := tailCode_size _
          have hsz_a : size (tailCode (an : ℕ)) = (an : ℕ) := tailCode_size _
          have hlt_sz : size (tailCode (dn : ℕ)) < size (tailCode (an : ℕ)) := by omega
          let h : Fin (size (tailCode (dn : ℕ))) → O := fun i =>
            g ⟨i.1, i.2.trans hlt_sz⟩
          have hpos_d : 0 < size (tailCode (dn : ℕ)) := by rw [hsz_d]; exact dn.pos
          have hpos_a : 0 < size (tailCode (an : ℕ)) := by rw [hsz_a]; exact an.pos
          refine ⟨h, ⟨fun i j hij => hg.1 hij, ?_⟩, hlo,
            hg.1 (show (⟨size (tailCode (dn : ℕ)) - 1, (Nat.sub_lt hpos_d one_pos).trans hlt_sz⟩ :
              Fin (size (tailCode (an : ℕ)))) <
              ⟨size (tailCode (an : ℕ)) - 1, Nat.sub_lt hpos_a one_pos⟩ by
              change size (tailCode (dn : ℕ)) - 1 < size (tailCode (an : ℕ)) - 1; omega)⟩
          intro k hk i j hrel
          rcases Nat.eq_zero_or_pos k with rfl | hkp
          · exact hg.1.monotone (show i.1 ≤ j.1 from hrel)
          have heq : i.1 = j.1 :=
            (tailCode_rel hkp hk (by simpa [tailCode_size] using i.2)
              (by simpa [tailCode_size] using j.2)).1 hrel
          obtain rfl : i = j := Fin.ext heq
          exact rows_refl hR hkp hk _
        | oadd ded dem deu =>
          exfalso
          have hω : ω ≤ (ONote.oadd (ONote.oadd ded dem deu) dn dt).repr :=
            calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
              _ ≤ ω ^ (ONote.oadd ded dem deu).repr :=
                  Ordinal.opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (onote_repr_pos (by simp)))
              _ ≤ _ := ONote.omega0_le_oadd _ dn dt
          have han_lt : (ONote.oadd .zero an .zero).repr < ω := by
            simpa [ONote.repr] using natCast_lt_omega0 an
          exact (hω.trans_lt hda).not_ge han_lt.le
    | oadd aed aem aeu =>
      -- `a ≥ ω`, so `jumpTail a = compileONote a`.
      let a' : ONote := .oadd (.oadd aed aem aeu) an at'
      have ha_eq : jumpTail a' = compileONote a' := rfl
      cases dx with
      | zero => exact (lt_irrefl _ hd0).elim
      | oadd de dn dt =>
        cases de with
        | zero =>
          -- `d = dn` (finite `≥ 1`), `a' ≥ ω` has `HasZeroEdge`, so `g 0` is a limit ordinal!
          have ha_hz : HasZeroEdge (compileONote a') :=
            (compileONote_spec a' hax).2.1 (by intro _ _; simp [a']) (by simp [a'])
          have hlim0 : Order.IsSuccLimit (g ⟨0, (compileONote_pattern ⟨a', hax⟩).1⟩) :=
            limit_first_of_hasZeroEdge ha_hz hg
          obtain ⟨h, hh, hh0, hh_lt⟩ := tailCode_cover_in_limit dn.pos hlim0 hlo
          have h0_lt_last : g ⟨0, (compileONote_pattern ⟨a', hax⟩).1⟩ <
              g ⟨size (compileONote a') - 1, Nat.sub_lt (compileONote_pattern ⟨a', hax⟩).1 one_pos⟩ := by
            rcases ha_hz with ⟨j, hj0, hjs, _⟩
            exact hg.1 (by change 0 < size (compileONote a') - 1; omega)
          exact ⟨h, hh, hh0, hh_lt.trans h0_lt_last⟩
        | oadd ded dem deu =>
          -- Both `a'` and `d'` are `≥ ω`, so `jumpTail = compileONote` on both!
          exact compileONote_reflect_lt ⟨a', hax⟩ ⟨.oadd (.oadd ded dem deu) dn dt, hdx⟩ hda hg hlo

#print axioms r1_reflect_sameType
#print axioms r2_row1_reflect_sameType
#print axioms tail_pureR1_and_noRowTwo
#print axioms strip_lh
#print axioms strip_succ
#print axioms tailLayer_pattern
#print axioms tailLayer_cover
#print axioms tailLayer_unpack
#print axioms compileONote_reflect_lt
#print axioms jumpTail_reflect_lt

end LogicUnity.CrossRepo.CompilerTailLayerJump
