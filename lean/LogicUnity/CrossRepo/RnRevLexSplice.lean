import Mathlib.Data.DFinsupp.WellFounded
import LogicUnity.CrossRepo.RnSerialMinima

/-!
# Reverse-lexicographic least covers and the splice law

For any finite positive diagram `P` and any finite family of strict anchors,
the reverse-lexicographically least anchored cover exists whenever some
anchored cover exists (`revLexMinLo_cov`). It is characterized coordinatewise
by downward `sInf` recursion (`revLexMinOf_eq_sInf`): each coordinate is the
least value of that coordinate among covers agreeing with it at every later
index.

Splice law (`splice_obstruction`): if a cover `f` lies below the revlex
minimum `α` somewhere, then at the greatest such index `k` some proper
required row-two edge crosses from `≤ k` to `> k` and `α j < f j` at its
target. Row-one edges crossing the cut survive the plain splice by right
convexity.

Main theorem (`revLexMinLo_isLeast`): under `presents` with rows 1 and 2
allowed, for every coverable diagram whose proper row-two edges are
adjacent, whose row-two pairs have no outgoing proper requirements past the
pair, and in which row-one sources of a pair's source also reach its target,
the revlex minimum is the unique pointwise least cover, absolutely and above
any finite family of anchors. The reflection step uses
`RnFiniteDiagramCap.finite_diagram_iff` along the crossing row-two edge with
the earlier coordinates and the anchors as parameters.

All statements concern positive covers; absent edges are not negations.
Hand blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-revlex-splice-unit-forest-minima.md`.
-/

namespace LogicUnity.CrossRepo.RnRevLex

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnFiniteDiagramCap
open LogicUnity.CrossRepo.RnSerialMinima
open Proofs.N61

/-! ### 1. Reverse-lexicographic minima of sets of finite ordinal vectors -/

/-- Strict reverse-lexicographic order: `x` is below `y` when they agree
above some index, where `x` is strictly smaller. -/
def RevLexLT {n : ℕ} (x y : Fin n → Ord) : Prop :=
  Pi.Lex (Function.swap (· < · : Fin n → Fin n → Prop)) (fun {_} a b => a < b) x y

theorem revLex_wf (n : ℕ) : WellFounded (@RevLexLT n) := by
  haveI : IsStrictTotalOrder (Fin n) (Function.swap (· < · : Fin n → Fin n → Prop)) :=
    inferInstance
  exact Pi.Lex.wellFounded (Function.swap (· < · : Fin n → Fin n → Prop))
    (fun _ => Ordinal.lt_wf)

/-- The reverse-lexicographically least element of a set of vectors
(an arbitrary value on the empty set). -/
noncomputable def revLexMinOf {n : ℕ} (S : Set (Fin n → Ord)) : Fin n → Ord := by
  classical
  exact if h : S.Nonempty then (revLex_wf n).min S h else fun _ => 0

theorem revLexMinOf_mem {n : ℕ} {S : Set (Fin n → Ord)} (h : S.Nonempty) :
    revLexMinOf S ∈ S := by
  classical
  unfold revLexMinOf
  rw [dif_pos h]
  exact (revLex_wf n).min_mem S h

/-- Minimality at each index given every later coordinate. -/
theorem revLexMinOf_min_at {n : ℕ} {S : Set (Fin n → Ord)} {f : Fin n → Ord}
    (hf : f ∈ S) (m : Fin n) (hagree : ∀ r, m < r → f r = revLexMinOf S r) :
    revLexMinOf S m ≤ f m := by
  classical
  by_contra hlt
  have hne : S.Nonempty := ⟨f, hf⟩
  have hrev : RevLexLT f (revLexMinOf S) := ⟨m, fun j hj => hagree j hj, lt_of_not_ge hlt⟩
  unfold revLexMinOf at hrev
  rw [dif_pos hne] at hrev
  exact (revLex_wf n).not_lt_min S hf hrev

/-- The downward `sInf` recursion: each coordinate is the least value of that
coordinate among members agreeing with the minimum at every later index. -/
theorem revLexMinOf_eq_sInf {n : ℕ} {S : Set (Fin n → Ord)} (hne : S.Nonempty)
    (m : Fin n) :
    revLexMinOf S m =
      sInf {x | ∃ f ∈ S, (∀ r, m < r → f r = revLexMinOf S r) ∧ f m = x} := by
  have hmem : revLexMinOf S m ∈
      {x | ∃ f ∈ S, (∀ r, m < r → f r = revLexMinOf S r) ∧ f m = x} :=
    ⟨_, revLexMinOf_mem hne, fun _ _ => rfl, rfl⟩
  apply le_antisymm
  · apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨f, hf, hag, rfl⟩
    exact revLexMinOf_min_at hf m hag
  · exact csInf_le' hmem

/-- A strict cover with a finite family of strict lower anchors. -/
def CovLo (rows : Rows) (P : Pat2) {m : ℕ} (lo : Fin m → Ord) (f : Fin P.n → Ord) : Prop :=
  Cov rows P f ∧ ∀ j i, lo j < f i

noncomputable def revLexMinLo (rows : Rows) (P : Pat2) {m : ℕ} (lo : Fin m → Ord) :
    Fin P.n → Ord :=
  revLexMinOf {f | CovLo rows P lo f}

/-- The reverse-lexicographically least positive cover. -/
noncomputable def revLexMin (rows : Rows) (P : Pat2) : Fin P.n → Ord :=
  revLexMinOf {f | Cov rows P f}

/-- The reverse-lexicographically least positive cover above an anchor. -/
noncomputable def revLexMinAbove (rows : Rows) (P : Pat2) (a : Ord) : Fin P.n → Ord :=
  revLexMinOf {f | CovAbove rows P a f}

theorem covLo_zero_iff {rows : Rows} {P : Pat2} {f : Fin P.n → Ord} :
    CovLo rows P (Fin.elim0 : Fin 0 → Ord) f ↔ Cov rows P f := by
  simp [CovLo]

theorem covLo_one_iff {rows : Rows} {P : Pat2} {a : Ord} {f : Fin P.n → Ord} :
    CovLo rows P (fun _ : Fin 1 => a) f ↔ CovAbove rows P a f := by
  simp [CovLo, CovAbove]

theorem revLexMin_eq_lo (rows : Rows) (P : Pat2) :
    revLexMin rows P = revLexMinLo rows P (Fin.elim0 : Fin 0 → Ord) := by
  unfold revLexMin revLexMinLo
  congr 1
  ext f
  exact covLo_zero_iff.symm

theorem revLexMinAbove_eq_lo (rows : Rows) (P : Pat2) (a : Ord) :
    revLexMinAbove rows P a = revLexMinLo rows P (fun _ : Fin 1 => a) := by
  unfold revLexMinAbove revLexMinLo
  congr 1
  ext f
  exact covLo_one_iff.symm

theorem revLexMin_cov {rows : Rows} {P : Pat2} (hne : ∃ f, Cov rows P f) :
    Cov rows P (revLexMin rows P) :=
  revLexMinOf_mem (S := {f | Cov rows P f}) hne

theorem revLexMin_min_at {rows : Rows} {P : Pat2} {f : Fin P.n → Ord}
    (hf : Cov rows P f) (m : Fin P.n) (hagree : ∀ r, m < r → f r = revLexMin rows P r) :
    revLexMin rows P m ≤ f m :=
  revLexMinOf_min_at (S := {f | Cov rows P f}) hf m hagree

theorem revLexMin_eq_sInf {rows : Rows} {P : Pat2} (hne : ∃ f, Cov rows P f)
    (m : Fin P.n) :
    revLexMin rows P m =
      sInf {x | ∃ f, Cov rows P f ∧ (∀ r, m < r → f r = revLexMin rows P r) ∧ f m = x} :=
  revLexMinOf_eq_sInf (S := {f | Cov rows P f}) hne m

theorem revLexMinAbove_cov {rows : Rows} {P : Pat2} {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) :
    CovAbove rows P a (revLexMinAbove rows P a) :=
  revLexMinOf_mem (S := {f | CovAbove rows P a f}) hne

theorem revLexMinAbove_min_at {rows : Rows} {P : Pat2} {a : Ord} {f : Fin P.n → Ord}
    (hf : CovAbove rows P a f) (m : Fin P.n)
    (hagree : ∀ r, m < r → f r = revLexMinAbove rows P a r) :
    revLexMinAbove rows P a m ≤ f m :=
  revLexMinOf_min_at (S := {f | CovAbove rows P a f}) hf m hagree

theorem revLexMinLo_cov {rows : Rows} {P : Pat2} {m : ℕ} {lo : Fin m → Ord}
    (hne : ∃ f, CovLo rows P lo f) : CovLo rows P lo (revLexMinLo rows P lo) :=
  revLexMinOf_mem (S := {f | CovLo rows P lo f}) hne

/-! ### 2. The greatest bad index -/

theorem exists_greatest_bad {n : ℕ} {f α : Fin n → Ord} (h : ¬ α ≤ f) :
    ∃ k, f k < α k ∧ ∀ r, k < r → α r ≤ f r := by
  classical
  have hex : ∃ i, f i < α i := by
    by_contra hno
    push Not at hno
    exact h hno
  let s : Finset (Fin n) := Finset.univ.filter (fun i => f i < α i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [s, hi]⟩
  refine ⟨s.max' hs, ?_, ?_⟩
  · have := s.max'_mem hs
    simpa [s] using this
  · intro r hr
    by_contra hrn
    have hmem : r ∈ s := by simpa [s] using lt_of_not_ge hrn
    exact (not_lt.mpr (s.le_max' r hmem)) hr

/-! ### 3. The splice obstruction -/

/-- **Splice obstruction.** At the greatest index where a cover lies strictly
below the revlex minimum, some proper required row-two edge crosses the cut
and its target coordinate of the minimum is strictly below the cover. -/
theorem splice_obstruction
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {m : ℕ} {lo : Fin m → Ord} {f : Fin P.n → Ord}
    (hf : CovLo rows P lo f) {k : Fin P.n}
    (hk : f k < revLexMinLo rows P lo k)
    (hmax : ∀ r, k < r → revLexMinLo rows P lo r ≤ f r) :
    ∃ i j, i ≤ k ∧ k < j ∧ P.rel 2 i j ∧ revLexMinLo rows P lo j < f j := by
  classical
  by_contra hno
  push Not at hno
  set α := revLexMinLo rows P lo with hαdef
  have hα : CovLo rows P lo α := revLexMinLo_cov ⟨f, hf⟩
  have hne : ∃ g, Cov rows P g := ⟨f, hf.1⟩
  let h : Fin P.n → Ord := fun r => if r ≤ k then f r else α r
  have hh : CovLo rows P lo h := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      by_cases ha : a ≤ k <;> by_cases hb : b ≤ k <;> simp only [h, ha, hb, if_true, if_false]
      · exact hf.1.1 hab
      · exact (hf.1.1.monotone ha).trans_lt (hk.trans (hα.1.1 (lt_of_not_ge hb)))
      · exact absurd (hab.le.trans hb) ha
      · exact hα.1.1 hab
    · intro e he a b hab
      have hle : a ≤ b := by
        rcases he with rfl | rfl
        · exact first_index_le hR h1 hne hab
        · exact second_index_le hR h2 hne hab
      by_cases ha : a ≤ k <;> by_cases hb : b ≤ k <;> simp only [h, ha, hb, if_true, if_false]
      · exact hf.1.2 e he a b hab
      · have hkb : k < b := lt_of_not_ge hb
        rcases he with rfl | rfl
        · exact rowOne_between hR h1
            ((hf.1.1.monotone ha).trans (hk.le.trans (hα.1.1.monotone hkb.le)))
            (hmax b hkb) (hf.1.2 1 (Or.inl rfl) a b hab)
        · have heq : α b = f b := le_antisymm (hmax b hkb) (hno a b ha hkb hab)
          rw [heq]
          exact hf.1.2 2 (Or.inr rfl) a b hab
      · exact absurd (hle.trans hb) ha
      · exact hα.1.2 e he a b hab
    · intro j r
      by_cases hr : r ≤ k <;> simp only [h, hr, if_true, if_false]
      · exact hf.2 j r
      · exact hα.2 j r
  have hmin := revLexMinOf_min_at (S := {f | CovLo rows P lo f}) hh k
    (fun r hr => by simp only [h, not_le.mpr hr, if_false]; rfl)
  have hmin' : α k ≤ h k := hmin
  simp only [h, le_refl, if_true] at hmin'
  exact (not_lt.mpr hmin') hk

/-! ### 4. Pure row-one diagrams -/

/-- No proper required row-two edge. -/
def NoProperSecond (P : Pat2) : Prop := ∀ i j, i < j → ¬ P.rel 2 i j

theorem revLexMinLo_isLeast_of_noProperSecond
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {m : ℕ} {lo : Fin m → Ord} (hne : ∃ f, CovLo rows P lo f)
    (hP : NoProperSecond P) :
    IsLeast {f | CovLo rows P lo f} (revLexMinLo rows P lo) := by
  refine ⟨revLexMinLo_cov hne, fun f hf => ?_⟩
  by_contra hnle
  obtain ⟨k, hk, hmax⟩ := exists_greatest_bad hnle
  obtain ⟨i, j, hik, hkj, hij, -⟩ := splice_obstruction hR h1 h2 hf hk hmax
  exact hP i j (lt_of_le_of_lt hik hkj) hij

/-! ### 5. Adjacent unit pairs -/

/-- Every proper required row-two edge joins adjacent points. -/
def AdjacentRow2 (P : Pat2) : Prop :=
  ∀ i j : Fin P.n, i < j → P.rel 2 i j → j.val = i.val + 1

/-- No vertex of a proper row-two pair has a proper required edge past the pair. -/
def Row2BlockClosed (P : Pat2) : Prop :=
  ∀ i j : Fin P.n, i < j → P.rel 2 i j → ∀ u v : Fin P.n, (u = i ∨ u = j) → j < v →
    ¬ P.rel 1 u v ∧ ¬ P.rel 2 u v

/-- A row-one source of a proper row-two source also reaches its target. -/
def Row1TransAtRow2 (P : Pat2) : Prop :=
  ∀ u i j : Fin P.n, u < i → i < j → P.rel 1 u i → P.rel 2 i j → P.rel 1 u j

/-- The syntactic class of the main theorem. -/
structure UnitBlocks (P : Pat2) : Prop where
  adjacent : AdjacentRow2 P
  closed : Row2BlockClosed P
  trans : Row1TransAtRow2 P

/-- One-block reflection of a finite tuple below the source of a positive row,
keeping the full signed atomic diagram (order, rows ≤ 2, addition) over the
given parameters. -/
theorem tuple_reflect
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {K : ℕ} (hK0 : 0 < K) (hK : allowed K)
    {s t : Ord} (hst : rows K s t) {q : ℕ} (g : Fin q → Ord) (hg : ∀ x, g x < t)
    (m : ℕ) (v : ℕ → Ord) (hv : ∀ x < m, v x < s) :
    ∃ g' : Fin q → Ord, (∀ x, g' x < s) ∧
      ∀ M ∈ atomList 2 (q + m),
        (M.eval rows allowed additive (assign g v) ↔
          M.eval rows allowed additive (assign g' v)) := by
  classical
  rcases Nat.eq_zero_or_pos (q + m) with h0 | hpos
  · exact ⟨g, fun x => absurd x.isLt (by omega), fun _ _ => Iff.rfl⟩
  · let w : ℕ → Ord := assign g v
    let D : OriginalProblems.Patterns.Matrix :=
      andMatrix ((atomList 2 (q + m)).map (signedLit rows allowed additive w))
    have hD : D.inScope (q + m) := by
      apply andMatrix_scope hpos
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact signedLit_scope rows allowed additive w (atomList_scope hr)
    have hself : D.eval rows allowed additive (assign g v) := by
      dsimp [D]
      rw [andMatrix_eval]
      intro p hp
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      exact (signedLit_eval rows allowed additive w w r).2 Iff.rfl
    obtain ⟨g', hg's, hDg'⟩ :=
      (finite_diagram_iff hR hK0 hK hst q m D hD v hv).2 ⟨g, hg, hself⟩
    refine ⟨g', hg's, fun M hM => ?_⟩
    have hmem : signedLit rows allowed additive w M ∈
        (atomList 2 (q + m)).map (signedLit rows allowed additive w) :=
      List.mem_map.mpr ⟨M, hM, rfl⟩
    exact (signedLit_eval rows allowed additive w (assign g' v) M).1
      ((andMatrix_eval rows allowed additive (assign g' v) _).1 hDg' _ hmem)

theorem assign_fin {q : ℕ} (w : Fin q → Ord) (v : ℕ → Ord) (x : Fin q) :
    assign w v x.val = w x := by
  simp [assign]

theorem assign_add {q : ℕ} (w : Fin q → Ord) (v : ℕ → Ord) (u : ℕ) :
    assign w v (q + u) = v u := by
  simp [assign]

/-- **Main theorem.** In every presentation with rows 1 and 2 allowed, every
coverable diagram in `UnitBlocks`, with any finite family of strict anchors,
has its revlex minimum as pointwise least anchored cover. -/
theorem revLexMinLo_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {m0 : ℕ} {lo : Fin m0 → Ord} (hne : ∃ f, CovLo rows P lo f)
    (hP : UnitBlocks P) :
    IsLeast {f | CovLo rows P lo f} (revLexMinLo rows P lo) := by
  classical
  refine ⟨revLexMinLo_cov hne, fun f hf => ?_⟩
  by_contra hnle
  obtain ⟨k, hk, hmax⟩ := exists_greatest_bad hnle
  obtain ⟨i, j, hik, hkj, hij2, hαj⟩ := splice_obstruction hR h1 h2 hf hk hmax
  have hij : i < j := lt_of_le_of_lt hik hkj
  have hjv : j.val = i.val + 1 := hP.adjacent i j hij hij2
  have hik' : i = k := by
    apply Fin.ext
    have h1' : i.val ≤ k.val := hik
    have h2' : k.val < j.val := hkj
    omega
  rw [← hik'] at hk hmax
  set α := revLexMinLo rows P lo with hαdef
  have hα : CovLo rows P lo α := revLexMinLo_cov hne
  have hfne : ∃ g, Cov rows P g := ⟨f, hf.1⟩
  -- the reflected pair and its parameters
  let g : Fin 2 → Ord := fun x => if x.val = 0 then α i else α j
  have hg0 : g 0 = α i := by simp [g]
  have hg1 : g 1 = α j := by simp [g]
  let v : ℕ → Ord := fun x =>
    if hx : x < i.val then f ⟨x, hx.trans i.isLt⟩
    else if hx' : x - i.val < m0 then lo ⟨x - i.val, hx'⟩ else 0
  have hv_f : ∀ u : Fin P.n, u.val < i.val → v u.val = f u := by
    intro u hu
    simp only [v, dif_pos hu]
  have hv_lo : ∀ j' : Fin m0, v (i.val + j'.val) = lo j' := by
    intro j'
    have hn : ¬ (i.val + j'.val < i.val) := by omega
    have hs : i.val + j'.val - i.val = j'.val := by omega
    simp only [v, dif_neg hn, hs, dif_pos j'.isLt]
  have hv : ∀ x < i.val + m0, v x < f i := by
    intro x hx
    by_cases hxi : x < i.val
    · simp only [v, dif_pos hxi]
      exact hf.1.1 (show (⟨x, hxi.trans i.isLt⟩ : Fin P.n) < i from hxi)
    · have hx' : x - i.val < m0 := by omega
      simp only [v, dif_neg hxi, dif_pos hx']
      exact hf.2 _ i
  have hst : rows 2 (f i) (f j) := hf.1.2 2 (Or.inr rfl) i j hij2
  have hαij : α i < α j := hα.1.1 hij
  have hg : ∀ x, g x < f j := by
    intro x
    by_cases hx : x.val = 0
    · simp only [g, hx, if_true]
      exact hαij.trans hαj
    · simp only [g, hx, if_false]
      exact hαj
  obtain ⟨g', hg's, hagree⟩ :=
    tuple_reflect hR (by decide : 0 < 2) h2 hst g hg (i.val + m0) v hv
  have hN : ∀ x : Fin 2, x.val < 2 + (i.val + m0) := fun x => by have := x.isLt; omega
  -- order and rows transfer from the atomic diagram
  have agree_le : ∀ a c, a < 2 + (i.val + m0) → c < 2 + (i.val + m0) →
      (assign g v a ≤ assign g v c ↔ assign g' v a ≤ assign g' v c) := by
    intro a c ha hc
    exact hagree _ (mem_atomList_le ha hc)
  have agree_row : ∀ e, (e = 1 ∨ e = 2) → ∀ a c, a < 2 + (i.val + m0) →
      c < 2 + (i.val + m0) →
      (rows e (assign g v a) (assign g v c) ↔ rows e (assign g' v a) (assign g' v c)) := by
    intro e he a c ha hc
    have hA : allowed e := by rcases he with rfl | rfl <;> assumption
    have hr : e ≤ 2 := by rcases he with rfl | rfl <;> decide
    have := hagree _ (mem_atomList_row hr ha hc)
    simpa only [OriginalProblems.Patterns.Matrix.eval, hA, true_and] using this
  -- (a) the reflected pair is increasing
  have hg'01 : g' 0 < g' 1 := by
    have := (agree_le 1 0 (hN 1) (hN 0)).not
    rw [show (1 : ℕ) = (1 : Fin 2).val from rfl, show (0 : ℕ) = (0 : Fin 2).val from rfl,
      assign_fin, assign_fin, assign_fin, assign_fin, hg0, hg1] at this
    exact lt_of_not_ge (this.1 (not_le.mpr hαij))
  -- (b) earlier coordinates lie below the reflected pair
  have hfu_g' : ∀ (u : Fin P.n), u.val < i.val → ∀ x : Fin 2, f u < g' x := by
    intro u hu x
    have hidx : 2 + u.val < 2 + (i.val + m0) := by omega
    have := (agree_le x.val (2 + u.val) (hN x) hidx).not
    rw [assign_fin, assign_fin, assign_add, assign_add, hv_f u hu] at this
    have hgx : f u < g x := by
      have hfu : f u < f i := hf.1.1 (show u < i from hu)
      by_cases hx : x.val = 0
      · simp only [g, hx, if_true]; exact hfu.trans hk
      · simp only [g, hx, if_false]; exact hfu.trans (hk.trans hαij)
    exact lt_of_not_ge (this.1 (not_le.mpr hgx))
  -- (c) anchors lie below the reflected pair
  have hlo_g' : ∀ (j' : Fin m0) (x : Fin 2), lo j' < g' x := by
    intro j' x
    have hidx : 2 + (i.val + j'.val) < 2 + (i.val + m0) := by have := j'.isLt; omega
    have := (agree_le x.val (2 + (i.val + j'.val)) (hN x) hidx).not
    rw [assign_fin, assign_fin, assign_add, assign_add, hv_lo j'] at this
    have hgx : lo j' < g x := by
      by_cases hx : x.val = 0
      · simp only [g, hx, if_true]; exact hα.2 j' i
      · simp only [g, hx, if_false]; exact hα.2 j' j
    exact lt_of_not_ge (this.1 (not_le.mpr hgx))
  -- (d) rows inside the pair
  have hpair_rows : ∀ e, (e = 1 ∨ e = 2) → ∀ x y : Fin 2,
      rows e (g x) (g y) → rows e (g' x) (g' y) := by
    intro e he x y hxy
    have := agree_row e he x.val y.val (hN x) (hN y)
    rw [assign_fin, assign_fin, assign_fin, assign_fin] at this
    exact this.1 hxy
  -- (e) row one from earlier coordinates into the pair
  have hfirst_rows : ∀ (u : Fin P.n), u.val < i.val → ∀ x : Fin 2,
      rows 1 (f u) (g x) → rows 1 (f u) (g' x) := by
    intro u hu x hux
    have hidx : 2 + u.val < 2 + (i.val + m0) := by omega
    have := agree_row 1 (Or.inl rfl) (2 + u.val) x.val hidx (hN x)
    rw [assign_fin, assign_fin, assign_add, assign_add, hv_f u hu] at this
    exact this.1 hux
  -- the modified splice
  let pos : Fin P.n → Fin 2 := fun r => if r = i then 0 else 1
  let h : Fin P.n → Ord := fun r =>
    if r.val < i.val then f r else if r.val ≤ i.val + 1 then g' (pos r) else α r
  have zone : ∀ r : Fin P.n, r.val < i.val ∨ r = i ∨ r = j ∨ i.val + 1 < r.val := by
    intro r
    by_cases h0 : r.val < i.val
    · exact Or.inl h0
    by_cases h1' : r.val = i.val
    · exact Or.inr (Or.inl (Fin.ext h1'))
    by_cases h2' : r.val = j.val
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h2')))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hL : ∀ r : Fin P.n, r.val < i.val → h r = f r := by
    intro r hr; simp only [h, if_pos hr]
  have hH : ∀ r : Fin P.n, i.val + 1 < r.val → h r = α r := by
    intro r hr
    have h0 : ¬ r.val < i.val := by omega
    have h1' : ¬ r.val ≤ i.val + 1 := by omega
    simp only [h, if_neg h0, if_neg h1']
  have hI : h i = g' 0 := by
    have h0 : ¬ i.val < i.val := lt_irrefl _
    simp only [h, if_neg h0, le_add_iff_nonneg_right, zero_le, if_true, pos]
  have hJ : h j = g' 1 := by
    have h0 : ¬ j.val < i.val := by omega
    have h1' : j.val ≤ i.val + 1 := by omega
    have hji : j ≠ i := ne_of_gt hij
    simp only [h, if_neg h0, if_pos h1', pos, if_neg hji]
  have hM : ∀ r, (r = i ∨ r = j) → ∃ x : Fin 2, h r = g' x ∧ α r = g x := by
    rintro r (rfl | rfl)
    · exact ⟨0, hI, hg0.symm⟩
    · exact ⟨1, hJ, hg1.symm⟩
  have hM_lt : ∀ r, (r = i ∨ r = j) → ∀ x : Fin 2, h r = g' x → h r < f i := by
    intro r _ x hx
    rw [hx]; exact hg's x
  have hh : CovLo rows P lo h := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- strict monotonicity
      intro a b hab
      have hab' : a.val < b.val := hab
      rcases zone a with ha | ha | ha | ha <;> rcases zone b with hb | hb | hb | hb
      · rw [hL a ha, hL b hb]; exact hf.1.1 hab
      · subst b; rw [hL a ha, hI]; exact hfu_g' a ha 0
      · subst b; rw [hL a ha, hJ]; exact hfu_g' a ha 1
      · rw [hL a ha, hH b hb]
        exact (hf.1.1 (show a < i from ha)).trans
          (hk.trans (hα.1.1 (show i < b by change i.val < b.val; omega)))
      · subst a; omega
      · subst a; subst b; exact absurd hab (lt_irrefl _)
      · subst a; subst b; rw [hI, hJ]; exact hg'01
      · subst a; rw [hI, hH b hb]
        exact (hg's 0).trans (hk.trans (hα.1.1 (show i < b from hab)))
      · subst a; omega
      · subst a; subst b; omega
      · subst a; subst b; exact absurd hab (lt_irrefl _)
      · subst a; rw [hJ, hH b hb]
        exact (hg's 1).trans (hk.trans (hα.1.1 (show i < b by change i.val < b.val; omega)))
      · omega
      · subst b; omega
      · subst b; omega
      · rw [hH a ha, hH b hb]; exact hα.1.1 hab
    · -- edges
      intro e he a b hab
      have hle : a ≤ b := by
        rcases he with rfl | rfl
        · exact first_index_le hR h1 hfne hab
        · exact second_index_le hR h2 hfne hab
      have hle' : a.val ≤ b.val := hle
      rcases zone a with ha | ha | ha | ha <;> rcases zone b with hb | hb | hb | hb
      · rw [hL a ha, hL b hb]; exact hf.1.2 e he a b hab
      · -- L → i
        subst b
        have hab_lt : a < i := ha
        rw [hL a ha, hI]
        rcases he with rfl | rfl
        · apply hfirst_rows a ha 0
          rw [hg0]
          have hreach : P.rel 1 a j := hP.trans a i j hab_lt hij hab hij2
          exact rowOne_between hR h1 ((hf.1.1 hab_lt).le.trans hk.le)
            (hαij.le.trans hαj.le) (hf.1.2 1 (Or.inl rfl) a j hreach)
        · exfalso
          have hadj := hP.adjacent a i hab_lt hab
          have := (hP.closed a i hab_lt hab i j (Or.inr rfl) hij).2
          exact this hij2
      · -- L → j
        subst b
        have hab_lt : a < j := lt_of_lt_of_le (show a < i from ha) hij.le
        rw [hL a ha, hJ]
        rcases he with rfl | rfl
        · apply hfirst_rows a ha 1
          rw [hg1]
          exact rowOne_between hR h1
            ((hf.1.1 (show a < i from ha)).le.trans (hk.le.trans hαij.le))
            hαj.le (hf.1.2 1 (Or.inl rfl) a j hab)
        · exfalso
          have hadj := hP.adjacent a j hab_lt hab
          omega
      · -- L → H
        rw [hL a ha, hH b hb]
        have hib : i < b := by change i.val < b.val; omega
        rcases he with rfl | rfl
        · exact rowOne_between hR h1
            ((hf.1.1 (show a < i from ha)).le.trans (hk.le.trans (hα.1.1 hib).le))
            (hmax b hib) (hf.1.2 1 (Or.inl rfl) a b hab)
        · exfalso
          have hadj := hP.adjacent a b (by change a.val < b.val; omega) hab
          omega
      · subst a; omega
      · -- i → i
        subst a; subst b
        rw [hI]
        have := hα.1.2 e he i i hab
        rw [← hg0] at this
        exact hpair_rows e he 0 0 this
      · subst a; subst b
        rw [hI, hJ]
        have := hα.1.2 e he i j hab
        rw [← hg0, ← hg1] at this
        exact hpair_rows e he 0 1 this
      · subst a
        exfalso
        have := hP.closed i j hij hij2 i b (Or.inl rfl) (by change j.val < b.val; omega)
        rcases he with rfl | rfl
        · exact this.1 hab
        · exact this.2 hab
      · subst a; omega
      · subst a; subst b; omega
      · subst a; subst b
        rw [hJ]
        have := hα.1.2 e he j j hab
        rw [← hg1] at this
        exact hpair_rows e he 1 1 this
      · subst a
        exfalso
        have := hP.closed i j hij hij2 j b (Or.inr rfl) (by change j.val < b.val; omega)
        rcases he with rfl | rfl
        · exact this.1 hab
        · exact this.2 hab
      · omega
      · subst b; omega
      · subst b; omega
      · rw [hH a ha, hH b hb]; exact hα.1.2 e he a b hab
    · -- anchors
      intro j' r
      rcases zone r with hr | hr | hr | hr
      · rw [hL r hr]; exact hf.2 j' r
      · subst r; rw [hI]; exact hlo_g' j' 0
      · subst r; rw [hJ]; exact hlo_g' j' 1
      · rw [hH r hr]; exact hα.2 j' r
  -- revlex minimality at j fails
  have hmin := revLexMinOf_min_at (S := {f | CovLo rows P lo f}) hh j
    (fun r hr => hH r (by change j.val < r.val at hr; omega))
  change α j ≤ h j at hmin
  rw [hJ] at hmin
  exact absurd (hmin.trans_lt ((hg's 1).trans (hk.trans hαij))) (lt_irrefl _)

theorem revLexMin_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hP : UnitBlocks P) :
    IsLeast {f | Cov rows P f} (revLexMin rows P) := by
  have hset : {f | Cov rows P f} = {f | CovLo rows P (Fin.elim0 : Fin 0 → Ord) f} := by
    ext f; exact covLo_zero_iff.symm
  rw [revLexMin_eq_lo, hset]
  obtain ⟨f, hf⟩ := hne
  exact revLexMinLo_isLeast hR h1 h2 ⟨f, covLo_zero_iff.mpr hf⟩ hP

theorem revLexMinAbove_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) (hP : UnitBlocks P) :
    IsLeast {f | CovAbove rows P a f} (revLexMinAbove rows P a) := by
  have hset : {f | CovAbove rows P a f} = {f | CovLo rows P (fun _ : Fin 1 => a) f} := by
    ext f; exact covLo_one_iff.symm
  rw [revLexMinAbove_eq_lo, hset]
  obtain ⟨f, hf⟩ := hne
  exact revLexMinLo_isLeast hR h1 h2 ⟨f, covLo_one_iff.mpr hf⟩ hP

/-- Uniqueness: any pointwise least cover is the revlex minimum. -/
theorem revLexMin_unique
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hP : UnitBlocks P)
    {g : Fin P.n → Ord} (hg : IsLeast {f | Cov rows P f} g) :
    g = revLexMin rows P :=
  hg.unique (revLexMin_isLeast hR h1 h2 hne hP)

/-- The independently minimized coordinates coincide with the revlex minimum. -/
theorem minimumMap_eq_revLexMin
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hP : UnitBlocks P) :
    minimumMap rows P = revLexMin rows P := by
  have hl := revLexMin_isLeast hR h1 h2 hne hP
  apply le_antisymm (minimumMap_le hl.1)
  intro i
  obtain ⟨g, hg, hgi⟩ := leastVal_attained i hne
  exact (hl.2 hg i).trans_eq hgi

theorem minimumAbove_eq_revLexMinAbove
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f) (hP : UnitBlocks P) :
    minimumAbove rows P a = revLexMinAbove rows P a := by
  have hl := revLexMinAbove_isLeast hR h1 h2 hne hP
  apply le_antisymm (minimumAbove_le hl.1)
  intro i
  obtain ⟨g, hg, hgi⟩ := minimumAbove_attained hne i
  exact (hl.2 hg i).trans_eq hgi

/-- Pure row-one corollary in absolute form. -/
theorem revLexMin_isLeast_of_noProperSecond
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hP : NoProperSecond P) :
    IsLeast {f | Cov rows P f} (revLexMin rows P) := by
  have hset : {f | Cov rows P f} = {f | CovLo rows P (Fin.elim0 : Fin 0 → Ord) f} := by
    ext f; exact covLo_zero_iff.symm
  rw [revLexMin_eq_lo, hset]
  obtain ⟨f, hf⟩ := hne
  exact revLexMinLo_isLeast_of_noProperSecond hR h1 h2 ⟨f, covLo_zero_iff.mpr hf⟩ hP

end LogicUnity.CrossRepo.RnRevLex

#print axioms LogicUnity.CrossRepo.RnRevLex.revLexMinOf_eq_sInf
#print axioms LogicUnity.CrossRepo.RnRevLex.splice_obstruction
#print axioms LogicUnity.CrossRepo.RnRevLex.revLexMinLo_isLeast
#print axioms LogicUnity.CrossRepo.RnRevLex.revLexMin_isLeast
#print axioms LogicUnity.CrossRepo.RnRevLex.revLexMinAbove_isLeast
#print axioms LogicUnity.CrossRepo.RnRevLex.minimumMap_eq_revLexMin
#print axioms LogicUnity.CrossRepo.RnRevLex.revLexMin_isLeast_of_noProperSecond
