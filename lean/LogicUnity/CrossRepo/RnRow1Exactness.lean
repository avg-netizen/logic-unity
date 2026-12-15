import LogicUnity.CrossRepo.RnFiniteDiagramCap
import LogicUnity.CrossRepo.RnExactHorizon
import Proofs.N61.FiniteReflection
import Proofs.N61.StrictRows
import Proofs.N61.IV6Levels

/-!
# Universal row-one horizon tightness at coordinate-minimal covers

Blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-universal-row1-exactness-and-horizon.md` §1.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ROW1-EXACTNESS-draft.md`.

Setting: any `presents allowed additive rows` with every row `1 ≤ k ≤ n` allowed (pure or
additive, any `n ≥ 1`), any valid code `pattern n c`, any positive cover `μ`.

* `segment_reflect` (general law): if `μ i ≤₁ b` and the segment `μ[i..r]` lies below `b`,
  the whole segment can be moved below `μ i`, keeping every point outside `[i, r]` fixed
  and every order/row atom (rows `≤ n`) among the points `≤ r` unchanged.
* `no_escape` (Lemma 1): no required edge of rows `1..n` leaves `[i, r(i)]`.
* `not_rows1_succ_of_min` (Theorem 1): if `μ` is coordinate-minimal at `i`, then
  `¬ rows 1 (μ i) (μ (r i) + 1)`, where `r i` is the rightmost row-one target of `i`.
* `rows1_iff_le_of_min`, `hor_eq_of_min`: the row-one horizon of `μ i` is exactly
  `μ (r i) + 1` (in the sense of `RnExactHorizon.hor`).
* `no_accidental_of_min` (Corollary 2): no accidental row-`k` edge (`1 ≤ k ≤ n`) from `μ i`.
* `row1_exact_of_isLeast`: a pointwise least positive cover is row-one exact, for every `n`.
* `exact_of_isLeast_one` (n = 1): a pointwise least positive cover is an exact signed
  realization, pure or additive.
* `not_exact_iff_of_isLeast_two` (n = 2): exactness fails iff some required row-one edge
  that is not required row-two is accidentally row two.
-/

namespace LogicUnity.CrossRepo.RnRow1Exactness

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnFiniteDiagramCap
open Proofs.N61

/-- Extend a finite labelling by zero. -/
noncomputable def ext {m : ℕ} (μ : Fin m → Ord) (t : ℕ) : Ord :=
  if h : t < m then μ ⟨t, h⟩ else 0

theorem ext_val {m : ℕ} (μ : Fin m → Ord) (x : Fin m) : ext μ x.val = μ x := by
  simp [ext, x.isLt]

/-- Variable slot of a vertex: the block `[i, r]` first (shifted by `i`), then the lower
parameters (shifted by the block length `s`). -/
def slot (i s x : ℕ) : ℕ := if i ≤ x then x - i else s + x

/-! ### 1. The general segment-reflection law -/

/-- **Segment reflection.** If `μ i ≤₁ b` and `μ r < b`, the segment `[i, r]` of the strictly
increasing tuple `μ` can be replaced by points below `μ i`, fixing every other coordinate and
preserving every order and row atom (rows `≤ n`, any admitted label) among the coordinates
`≤ r`. The formula reflected is the full signed atomic diagram of `μ[0..r]`, with the
coordinates below `i` as parameters. -/
theorem segment_reflect
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (n : ℕ)
    {m : ℕ} {μ : Fin m → Ord} (hμ : StrictMono μ) {i r : Fin m} (hir : i ≤ r)
    {b : Ord} (hb : rows 1 (μ i) b) (hrb : μ r < b) :
    ∃ f : Fin m → Ord,
      (∀ x, x < i → f x = μ x) ∧ (∀ x, r < x → f x = μ x) ∧
      (∀ x, i ≤ x → x ≤ r → f x < μ i) ∧
      (∀ x y, x ≤ r → y ≤ r → (f x ≤ f y ↔ μ x ≤ μ y)) ∧
      (∀ k ≤ n, allowed k → ∀ x y, x ≤ r → y ≤ r →
        (rows k (f x) (f y) ↔ rows k (μ x) (μ y))) := by
  classical
  have hir' : i.val ≤ r.val := hir
  have hrm := r.isLt
  let s : ℕ := r.val + 1 - i.val
  let N : ℕ := s + i.val
  let v : ℕ → Ord := ext μ
  let g : Fin s → Ord := fun t => ext μ (i.val + t.val)
  let w : ℕ → Ord := assign g v
  let D : Matrix := andMatrix ((atomList n N).map (signedLit rows allowed additive w))
  have hN : 0 < N := by omega
  have hD : D.inScope (s + i.val) := by
    apply andMatrix_scope hN
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact signedLit_scope _ _ _ _ (atomList_scope hq)
  have hv : ∀ j < i.val, v j < μ i := by
    intro j hj
    have hjm : j < m := by omega
    have : v j = μ ⟨j, hjm⟩ := by simp [v, ext, hjm]
    rw [this]
    exact hμ (show (⟨j, hjm⟩ : Fin m) < i from hj)
  have hgb : ∀ t, g t < b := by
    intro t
    have ht := t.isLt
    have htm : i.val + t.val < m := by omega
    have : g t = μ ⟨i.val + t.val, htm⟩ := by simp [g, ext, htm]
    rw [this]
    exact lt_of_le_of_lt (hμ.monotone (show (⟨_, htm⟩ : Fin m) ≤ r from
      show i.val + t.val ≤ r.val by omega)) hrb
  have hself : D.eval rows allowed additive (assign g v) := by
    dsimp only [D]
    rw [andMatrix_eval]
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact (signedLit_eval _ _ _ w w q).2 Iff.rfl
  obtain ⟨h, hha, hDh⟩ :=
    (finite_diagram_iff hR Nat.one_pos h1 hb s i.val D hD v hv).2 ⟨g, hgb, hself⟩
  have hagree : ∀ p ∈ atomList n N,
      (p.eval rows allowed additive (assign g v) ↔ p.eval rows allowed additive (assign h v)) := by
    intro p hp
    exact (signedLit_eval _ _ _ w (assign h v) p).1
      ((andMatrix_eval _ _ _ _ _).1 hDh _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  let f : Fin m → Ord := fun x =>
    if hx : i.val ≤ x.val ∧ x.val ≤ r.val then h ⟨x.val - i.val, by omega⟩ else μ x
  -- slot bookkeeping
  have hslot : ∀ x : Fin m, x.val ≤ r.val → slot i.val s x.val < N := by
    intro x hx
    unfold slot
    split <;> omega
  have hg_slot : ∀ x : Fin m, x.val ≤ r.val → assign g v (slot i.val s x.val) = μ x := by
    intro x hx
    unfold slot assign
    by_cases hix : i.val ≤ x.val
    · have hlt : x.val - i.val < s := by omega
      simp only [hix, if_true, hlt, dif_pos, g]
      have : i.val + (x.val - i.val) = x.val := by omega
      rw [this, ext_val]
    · have hlt : ¬ s + x.val < s := by omega
      simp only [hix, if_false, hlt, dif_neg, not_false_eq_true, v]
      rw [show s + x.val - s = x.val by omega, ext_val]
  have hh_slot : ∀ x : Fin m, x.val ≤ r.val → assign h v (slot i.val s x.val) = f x := by
    intro x hx
    unfold slot assign
    by_cases hix : i.val ≤ x.val
    · have hlt : x.val - i.val < s := by omega
      simp only [hix, if_true, hlt, dif_pos, f, hx, and_self]
    · have hlt : ¬ s + x.val < s := by omega
      have hc : ¬ (i.val ≤ x.val ∧ x.val ≤ r.val) := fun h' => hix h'.1
      simp only [hix, if_false, hlt, dif_neg, not_false_eq_true, v, f, false_and]
      rw [show s + x.val - s = x.val by omega, ext_val]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x.val < i.val := hx
    have hc : ¬ (i.val ≤ x.val ∧ x.val ≤ r.val) := fun h' => by omega
    simp only [f, hc, dif_neg, not_false_eq_true]
  · intro x hx
    have hx' : r.val < x.val := hx
    have hc : ¬ (i.val ≤ x.val ∧ x.val ≤ r.val) := fun h' => by omega
    simp only [f, hc, dif_neg, not_false_eq_true]
  · intro x hix hxr
    have hc : i.val ≤ x.val ∧ x.val ≤ r.val := ⟨hix, hxr⟩
    simp only [f, hc, and_self, dif_pos]
    exact hha _
  · intro x y hx hy
    have hmem := mem_atomList_le (k := n) (hslot x hx) (hslot y hy)
    have := hagree _ hmem
    simp only [Matrix.eval, hg_slot x hx, hg_slot y hy, hh_slot x hx, hh_slot y hy] at this
    exact this.symm
  · intro k hk hA x y hx hy
    have hmem := mem_atomList_row (r := k) hk (hslot x hx) (hslot y hy)
    have := hagree _ hmem
    simp only [Matrix.eval, hg_slot x hx, hg_slot y hy, hh_slot x hx, hh_slot y hy, hA,
      true_and] at this
    exact this.symm

/-! ### 2. Pattern combinatorics (Lemma 1) -/

theorem rel_zero_iff (c x y : ℕ) : rel c 0 x y ↔ x ≤ y := by
  simp [rel]

theorem rel_one_of_rel {n c : ℕ} (hc : pattern n c) {x y : ℕ} (hx : x < size c)
    (hy : y < size c) : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → rel c k x y → rel c 1 x y
  | 0, h1, _, _ => absurd h1 (by omega)
  | 1, _, _, h => h
  | j + 2, _, hkn, h =>
      rel_one_of_rel hc hx hy (by omega) (by omega)
        ((hc.2 (j + 1) (by omega) x hx y hy y hy).2.1 h)

theorem rel_le {n c : ℕ} (hc : pattern n c) (hn : 1 ≤ n) {k x y : ℕ} (hx : x < size c)
    (hy : y < size c) (hk : 1 ≤ k) (hkn : k ≤ n) (h : rel c k x y) : x ≤ y :=
  (rel_zero_iff c x y).1
    ((hc.2 0 (by omega) x hx y hy y hy).2.1 (rel_one_of_rel hc hx hy hk hkn h))

/-- Right convexity of the required row one at `i`. -/
theorem rel_one_between {n c : ℕ} (hc : pattern n c) (hn : 1 ≤ n) {i u r : ℕ}
    (hi : i < size c) (hu : u < size c) (hr : r < size c)
    (hiu : i ≤ u) (hur : u ≤ r) (hir : rel c 1 i r) : rel c 1 i u :=
  (hc.2 0 (by omega) i hi u hu r hr).2.2.2 ((rel_zero_iff c i u).2 hiu)
    ((rel_zero_iff c u r).2 hur) hir

/-- **Lemma 1 (no escape).** If `r` is the rightmost row-one target of `i`, no required edge of
any row `1 ≤ k ≤ n` leaves `[i, r]`. -/
theorem no_escape {n c : ℕ} (hc : pattern n c) (hn : 1 ≤ n) {i r u y k : ℕ}
    (hi : i < size c) (hr : r < size c) (hu : u < size c) (hy : y < size c)
    (hir : rel c 1 i r) (hmax : ∀ x < size c, rel c 1 i x → x ≤ r)
    (hiu : i ≤ u) (hur : u ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n) (h : rel c k u y) : y ≤ r := by
  have h1 := rel_one_of_rel hc hu hy hk hkn h
  have hiu1 := rel_one_between hc hn hi hu hr hiu hur hir
  exact hmax y hy ((hc.2 0 (by omega) i hi u hu y hy).2.2.1 hiu1 h1)

/-! ### 3. Rightmost row-one target -/

/-- `r(i)`: the largest `x` with `rel c 1 i x` (`i` itself if there is none). -/
noncomputable def rightmost (c : ℕ) (i : Fin (size c)) : Fin (size c) := by
  classical
  exact if h : ∃ x : Fin (size c), rel c 1 i x then
    (Finset.univ.filter (fun x : Fin (size c) => rel c 1 i x)).max'
      ⟨h.choose, by simp [h.choose_spec]⟩
  else i

theorem rel_self {n c : ℕ} (hc : pattern n c) (hn : 1 ≤ n) (i : Fin (size c)) :
    rel c 1 i i :=
  (hc.2 0 (by omega) i i.isLt i i.isLt i i.isLt).1

theorem rel_rightmost {n c : ℕ} (hc : pattern n c) (hn : 1 ≤ n) (i : Fin (size c)) :
    rel c 1 i (rightmost c i) := by
  classical
  have h : ∃ x : Fin (size c), rel c 1 i x := ⟨i, rel_self hc hn i⟩
  have hm := Finset.max'_mem (Finset.univ.filter (fun x : Fin (size c) => rel c 1 i x))
    ⟨h.choose, by simp [h.choose_spec]⟩
  simp only [rightmost, dif_pos h]
  simpa using hm

theorem le_rightmost {c : ℕ} (i x : Fin (size c)) (hx : rel c 1 i x) : x ≤ rightmost c i := by
  classical
  have h : ∃ x : Fin (size c), rel c 1 i x := ⟨x, hx⟩
  simp only [rightmost, dif_pos h]
  exact Finset.le_max' _ x (by simpa using hx)

theorem rightmost_max {c : ℕ} (i : Fin (size c)) :
    ∀ x < size c, rel c 1 i x → x ≤ (rightmost c i).val := by
  intro x hx h
  exact le_rightmost i ⟨x, hx⟩ h

/-! ### 4. Theorem 1 -/

variable {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}

/-- **Theorem 1 (universal row-one horizon tightness), for any rightmost target `r`.**
A coordinate-minimal cover at `i` does not reach `μ r + 1` at row one. -/
theorem not_rows1_succ_of_min'
    (hR : presents allowed additive rows) {n : ℕ} (hn : 1 ≤ n)
    (hallow : ∀ k, 1 ≤ k → k ≤ n → allowed k)
    {c : ℕ} (hc : pattern n c) {μ : Fin (size c) → Ord} (hμ : covers rows n c μ)
    {i r : Fin (size c)} (hir : rel c 1 i r) (hmax : ∀ x < size c, rel c 1 i x → x ≤ r.val)
    (hmin : ∀ f, covers rows n c f → μ i ≤ f i) :
    ¬ rows 1 (μ i) (μ r + 1) := by
  intro hb
  have hirle : i ≤ r := rel_le hc hn i.isLt r.isLt le_rfl hn hir
  obtain ⟨f, hlo, hhi, hlt, hle, hrow⟩ :=
    segment_reflect hR (hallow 1 le_rfl hn) n hμ.1 hirle hb (Order.lt_add_one_iff.2 le_rfl)
  have hfi : f i < μ i := hlt i le_rfl hirle
  have hmono : StrictMono f := by
    intro x y hxy
    by_cases hy : y ≤ r
    · have hx : x ≤ r := hxy.le.trans hy
      have h1 := (hle y x hy hx).not.2 (not_le.2 (hμ.1 hxy))
      exact not_le.1 h1
    · have hy' : r < y := lt_of_not_ge hy
      rw [hhi y hy']
      by_cases hx : x < i
      · rw [hlo x hx]; exact hμ.1 hxy
      · by_cases hxr : r < x
        · rw [hhi x hxr]; exact hμ.1 hxy
        · exact (hlt x (le_of_not_gt hx) (le_of_not_gt hxr)).trans
            (hμ.1 (lt_of_le_of_lt hirle hy'))
  have hcov : covers rows n c f := by
    refine ⟨hmono, ?_⟩
    intro k hk x y hrel
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact (hR.1 _ _).2 (hmono.monotone ((rel_zero_iff c x y).1 hrel))
    · have hμr := hμ.2 k hk x y hrel
      by_cases hy : y ≤ r
      · have hxy : x ≤ y := rel_le hc hn x.isLt y.isLt hk1 hk hrel
        exact (hrow k hk (hallow k hk1 hk) x y (hxy.trans hy) hy).2 hμr
      · have hy' : r < y := lt_of_not_ge hy
        by_cases hx : x < i
        · rw [hlo x hx, hhi y hy']; exact hμr
        · by_cases hxr : r < x
          · rw [hhi x hxr, hhi y hy']; exact hμr
          · exfalso
            have := no_escape hc hn i.isLt r.isLt x.isLt y.isLt hir hmax
              (le_of_not_gt hx) (le_of_not_gt hxr) hk1 hk hrel
            exact hy this
  exact (not_le.2 hfi) (hmin f hcov)

/-- **Theorem 1** with `r = rightmost c i`. -/
theorem not_rows1_succ_of_min
    (hR : presents allowed additive rows) {n : ℕ} (hn : 1 ≤ n)
    (hallow : ∀ k, 1 ≤ k → k ≤ n → allowed k)
    {c : ℕ} (hc : pattern n c) {μ : Fin (size c) → Ord} (hμ : covers rows n c μ)
    (i : Fin (size c)) (hmin : ∀ f, covers rows n c f → μ i ≤ f i) :
    ¬ rows 1 (μ i) (μ (rightmost c i) + 1) :=
  not_rows1_succ_of_min' hR hn hallow hc hμ (rel_rightmost hc hn i) (rightmost_max i) hmin

/-! ### 5. The horizon of `μ i` is `μ (r i) + 1` -/

/-- Exact interval law at a coordinate-minimal point: above `μ i`, row one reaches exactly
`[μ i, μ (r i)]`. -/
theorem rows1_iff_le_of_min
    (hR : presents allowed additive rows) {n : ℕ} (hn : 1 ≤ n)
    (hallow : ∀ k, 1 ≤ k → k ≤ n → allowed k)
    {c : ℕ} (hc : pattern n c) {μ : Fin (size c) → Ord} (hμ : covers rows n c μ)
    (i : Fin (size c)) (hmin : ∀ f, covers rows n c f → μ i ≤ f i)
    {b : Ord} (hib : μ i ≤ b) :
    rows 1 (μ i) b ↔ b ≤ μ (rightmost c i) := by
  have h1 := hallow 1 le_rfl hn
  have hreach : rows 1 (μ i) (μ (rightmost c i)) := hμ.2 1 hn i _ (rel_rightmost hc hn i)
  constructor
  · intro h
    by_contra hgt
    have hsucc : μ (rightmost c i) + 1 ≤ b := Order.add_one_le_iff.2 (lt_of_not_ge hgt)
    have hir : μ i ≤ μ (rightmost c i) + 1 :=
      (hμ.1.monotone (rel_le hc hn i.isLt (rightmost c i).isLt le_rfl hn
        (rel_rightmost hc hn i))).trans (Order.lt_add_one_iff.2 le_rfl).le
    exact not_rows1_succ_of_min hR hn hallow hc hμ i hmin (rowOne_between hR h1 hir hsucc h)
  · intro hb
    exact rowOne_between hR h1 hib hb hreach

/-- The row-one horizon (`RnExactHorizon.hor`) of a coordinate-minimal `μ i` is bounded and
equals `μ (r i) + 1`. -/
theorem hor_eq_of_min
    (hR : presents allowed additive rows) {n : ℕ} (hn : 1 ≤ n)
    (hallow : ∀ k, 1 ≤ k → k ≤ n → allowed k)
    {c : ℕ} (hc : pattern n c) {μ : Fin (size c) → Ord} (hμ : covers rows n c μ)
    (i : Fin (size c)) (hmin : ∀ f, covers rows n c f → μ i ≤ f i) :
    RnExactHorizon.Bounded (rows 1) (μ i) ∧
      RnExactHorizon.hor (rows 1) (μ i) = μ (rightmost c i) + 1 := by
  have hir : μ i ≤ μ (rightmost c i) :=
    hμ.1.monotone (rel_le hc hn i.isLt (rightmost c i).isLt le_rfl hn (rel_rightmost hc hn i))
  have hlt : μ i < μ (rightmost c i) + 1 := Order.lt_add_one_iff.2 hir
  have hnot := not_rows1_succ_of_min hR hn hallow hc hμ i hmin
  have hB : RnExactHorizon.Bounded (rows 1) (μ i) := ⟨_, hlt, hnot⟩
  refine ⟨hB, le_antisymm (csInf_le' ⟨hlt, hnot⟩) ?_⟩
  obtain ⟨hgt, hn'⟩ := RnExactHorizon.hor_mem hB
  by_contra hle
  have hle' : RnExactHorizon.hor (rows 1) (μ i) ≤ μ (rightmost c i) :=
    Order.lt_add_one_iff.1 (lt_of_not_ge hle)
  exact hn' ((rows1_iff_le_of_min hR hn hallow hc hμ i hmin hgt.le).2 hle')

/-! ### 6. Corollaries -/

/-- **Corollary 2.** At a coordinate-minimal `μ i`, there is no accidental row-`k` edge
(`1 ≤ k ≤ n`) to any `μ j`, `i < j`, with `¬ rel c 1 i j`. -/
theorem no_accidental_of_min
    (hR : presents allowed additive rows) {n : ℕ} (hn : 1 ≤ n)
    (hallow : ∀ k, 1 ≤ k → k ≤ n → allowed k)
    {c : ℕ} (hc : pattern n c) {μ : Fin (size c) → Ord} (hμ : covers rows n c μ)
    (i : Fin (size c)) (hmin : ∀ f, covers rows n c f → μ i ≤ f i)
    {j : Fin (size c)} (hij : i < j) (hnot : ¬ rel c 1 i j)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : ¬ rows k (μ i) (μ j) := by
  intro h
  have h1 : rows 1 (μ i) (μ j) :=
    presented_row_down hR (hallow 1 le_rfl hn) (hallow k hk hkn) hk h
  have hjr : ¬ j ≤ rightmost c i := fun hjr =>
    hnot (rel_one_between hc hn i.isLt j.isLt (rightmost c i).isLt hij.le hjr
      (rel_rightmost hc hn i))
  exact (not_lt.2 ((rows1_iff_le_of_min hR hn hallow hc hμ i hmin
    (hμ.1.monotone hij.le)).1 h1)) (hμ.1 (lt_of_not_ge hjr))

/-- A pointwise least positive cover is row-one exact, for every `n ≥ 1`. -/
theorem row1_exact_of_isLeast
    (hR : presents allowed additive rows) {n : ℕ} (hn : 1 ≤ n)
    (hallow : ∀ k, 1 ≤ k → k ≤ n → allowed k)
    {c : ℕ} (hc : pattern n c) {μ : Fin (size c) → Ord}
    (hμ : IsLeast {f | covers rows n c f} μ) (i j : Fin (size c)) :
    rel c 1 i j ↔ rows 1 (μ i) (μ j) := by
  refine ⟨fun h => hμ.1.2 1 hn i j h, fun h => ?_⟩
  by_contra hnot
  have hle : μ i ≤ μ j := presented_row_le hR (hallow 1 le_rfl hn) h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact no_accidental_of_min hR hn hallow hc hμ.1 i (fun f hf => hμ.2 hf i) hij hnot
      le_rfl hn h
  · exact hnot (rel_self hc hn i)
  · exact (not_le.2 (hμ.1.1 hji)) hle

/-- **Corollary 3(1), n = 1 (pure or additive R₁).** Every pointwise least positive cover of a
valid `pattern 1` code is an exact signed realization at rows `0` and `1`. -/
theorem exact_of_isLeast_one
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {c : ℕ} (hc : pattern 1 c) {μ : Fin (size c) → Ord}
    (hμ : IsLeast {f | covers rows 1 c f} μ) :
    ∀ k ≤ 1, ∀ i j : Fin (size c), rel c k i j ↔ rows k (μ i) (μ j) := by
  have hallow : ∀ k, 1 ≤ k → k ≤ 1 → allowed k := fun k hk hk1 => by
    obtain rfl : k = 1 := by omega
    exact h1
  intro k hk i j
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · obtain rfl : k = 0 := by omega
    rw [rel_zero_iff, hR.1]
    exact hμ.1.1.le_iff_le.symm
  · obtain rfl : k = 1 := by omega
    exact row1_exact_of_isLeast hR le_rfl hallow hc hμ i j

/-- Exactness of a cover through row `n`. -/
def ExactThrough (rows : Rows) (n c : ℕ) (μ : Fin (size c) → Ord) : Prop :=
  ∀ k ≤ n, ∀ i j : Fin (size c), rel c k i j ↔ rows k (μ i) (μ j)

/-- **Corollary 3(2), n = 2 (pure or additive R₂).** A pointwise least positive cover of a valid
`pattern 2` code fails exactness iff some required row-one edge `i < j`, not required at row
two, is accidentally row two. -/
theorem not_exact_iff_of_isLeast_two
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c : ℕ} (hc : pattern 2 c) {μ : Fin (size c) → Ord}
    (hμ : IsLeast {f | covers rows 2 c f} μ) :
    ¬ ExactThrough rows 2 c μ ↔
      ∃ i j : Fin (size c), i < j ∧ rel c 1 i j ∧ ¬ rel c 2 i j ∧ rows 2 (μ i) (μ j) := by
  have hallow : ∀ k, 1 ≤ k → k ≤ 2 → allowed k := fun k hk hk2 => by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact h1
    · exact h2
  have hn : 1 ≤ 2 := by omega
  have hrow1 := row1_exact_of_isLeast hR hn hallow hc hμ
  constructor
  · intro hne
    by_contra hno
    apply hne
    intro k hk i j
    refine ⟨fun h => hμ.1.2 k hk i j h, fun h => ?_⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [rel_zero_iff]
      exact hμ.1.1.le_iff_le.1 ((hR.1 _ _).1 h)
    · exact (hrow1 i j).2 h
    · by_contra h2n
      have hr1 : rel c 1 i j := (hrow1 i j).2
        (presented_row_down hR h1 h2 (by omega) h)
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hno ⟨i, j, hij, hr1, h2n, h⟩
      · exact h2n (hc.2 1 (by omega) i i.isLt i i.isLt i i.isLt).1
      · exact (not_le.2 (hμ.1.1 hji)) (presented_row_le hR h2 h)
  · rintro ⟨i, j, _, _, h2n, h⟩ hex
    exact h2n ((hex 2 le_rfl i j).2 h)

end LogicUnity.CrossRepo.RnRow1Exactness

#print axioms LogicUnity.CrossRepo.RnRow1Exactness.segment_reflect
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.no_escape
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.not_rows1_succ_of_min
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.hor_eq_of_min
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.no_accidental_of_min
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.row1_exact_of_isLeast
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.exact_of_isLeast_one
#print axioms LogicUnity.CrossRepo.RnRow1Exactness.not_exact_iff_of_isLeast_two
