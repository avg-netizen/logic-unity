import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns
import LogicUnity.CrossRepo.RoadMixedMinimaParser
import LogicUnity.CrossRepo.RoadStem256

/-!
# MIXED-MINIMA Residual 2: Universal Linked-Tape Floor and Exact `gainLimit` Admissibility

This module extends `RoadMixedMinimaResidualColumns` and `RoadStem256` in two directions:

1. **Universal column-4 floor for every valid linked tape `stem ++ U`** (and hence every
   recognized Mixed tape at every supported base, with no totality hypothesis `Leveled`):
   - `linked_head_eq`: for every valid linked tape `stem ++ U` with `0 < U.length`, the first
     row of `U` is forced to be `([0, 1, 2, 3, 4, 5], 3)`.
   - `stepList U` computes recursively the exact column-4 `Chain` length at every address of
     `stem ++ U`; `linkedFloor U` turns these into an explicit strictly increasing lower-bound
     chart matching `RoadMixedMinima.floorChart` on `BOGainLimit.gainLimit` (`linkedFloor_factorRows`).
   - `linked_chainAt`, `linked_columns`, `linked_floor`: every admitted chart `ys` of `stem ++ U`
     lies pointwise at or above `linkedFloor U`. In particular (`linked_fifth_lower`,
     `mixed_fifth_lower`, `parsed_fifth_lower`), every admitted chart of every recognized Mixed
     tape satisfies `256 ≤ ys[4]` and `2^(2^2059) ≤ ys[5]`.
   - `linked_least_of_admitted`: if `linkedFloor U` is admitted for `stem ++ U`, it is the
     pointwise-least chart of `stem ++ U`.

2. **Exact admissibility equivalence for `BOGainLimit.gainLimit` and `floorChart`:**
   - `row_link_iff_triple`: on base points `0, 1, 2`, a stride-3 link row `[0, 1, 2, a, b, c]`
     is witnessed iff `Triple a b c` (via `orbit_pull`).
   - `gainLimit_base_iff`: on `[0, 1, 2, 4, 256, x5, x6, x7, x8, x9]`, `Admitted gainLimit` is
     equivalent to `Quad 4 256 x5 x6 ∧ StrideTwo 4 256 x5 x6 x7 ∧ Quad x5 x6 x7 x8 ∧ Triple x6 x8 x9`.
     In particular, row 3 (`p = ([0, 1, 2, 3, 4, 5], 3)`) is unconditionally redundant given
     `Quad 4 256 x5 x6`, and row 7 (`t = ([0, 1, 2, 6, 8, 9], 3)`) reduces to `Triple x6 x8 x9`.
   - `floorChart_admitted_iff` and `floorChart_least_iff`: unconditionally (using
     `RoadStem256.triple_two_four`), `Least gainLimit floorChart ↔ U12_floor ∧ U3a_floor ∧ U3b_floor ∧ U4_floor`.
   - `strideTwo_implies_triple`: row 5 (`r`) together with row 4 (`q`) already produces
     `Triple x5 x6 x7` without row 6 (`s`).
   - `orbit_chart_ge_gen4`: any word `v` with `2 ↦ 4 ↦ 256` satisfies
     `orbit N .gen 4 ≤ actN N v (actN N v 256)`, formalizing why single-word orbit charts
     cannot lower `x6` below the fourth generator iterate.
-/

namespace LogicUnity.CrossRepo.GeminiMixedMinimaResidual2

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima
open BOPath.Above.Product (stem Form Upper Linked factorRows Jumps)
open PointerCover.Stack
open RawFrozenSuffixCopy (High)

/-! ## Section 1: Fixed-level chains of triples (`ChainAt`) -/

/-- `ChainAt N c a n b`: `n` triples `c ↦ aᵢ ↦ aᵢ₊₁` at a fixed level `N`, with `a₀ = a` and `aₙ = b`. -/
inductive ChainAt (N c a : ℕ) : ℕ → ℕ → Prop
  | nil : c < a → ChainAt N c a 0 a
  | snoc {n b d : ℕ} : ChainAt N c a n b → b < d → TripleAt N c b d → ChainAt N c a (n + 1) d

theorem ChainAt.lt {N c a n b : ℕ} (h : ChainAt N c a n b) : c < a ∧ a ≤ b := by
  induction h with
  | nil l => exact ⟨l, le_rfl⟩
  | snoc _ l _ ih => exact ⟨ih.1, ih.2.trans l.le⟩

theorem ChainAt.append {N c a n b m d : ℕ} (h : ChainAt N c a n b) (k : ChainAt N c b m d) :
    ChainAt N c a (n + m) d := by
  induction k with
  | nil _ => exact h
  | snoc _ l t ih => exact .snoc ih l t

/-- Pushing a fixed-level chain by a word `f` that fixes `c` and keeps the end below `N`. -/
theorem ChainAt.push {N c a n b : ℕ} {f : LTerm} (h : ChainAt N c a n b)
    (fc : actN N f c = c) (fb : actN N f b < N) :
    ChainAt N c (actN N f a) n (actN N f b) := by
  induction h with
  | nil l =>
    have fc' : actN N f c < N := (actN_mono N f l.le).trans_lt fb
    have s := actN_strict_active l fc'
    rw [fc] at s
    exact .nil s
  | @snoc n b d h l t ih =>
    have fb' : actN N f b < N := (actN_mono N f l.le).trans_lt fb
    exact .snoc (ih fb') (actN_strict_active l fb') (t.push fc rfl rfl)

/-- Any fixed-level chain ending below `N` yields an ordinary `Chain`. -/
theorem ChainAt.toChain {N c a n b : ℕ} (h : ChainAt N c a n b) (bN : b < N) :
    Chain c a n b := by
  induction h with
  | nil l => exact .nil l
  | @snoc n b d h l t ih =>
    exact .snoc (ih (l.trans bN)) l (t.triple (h.lt.1.trans_le h.lt.2) l bN)

/-! ## Section 2: Recursive column-4 step counts and universal floor for linked tapes -/

/-- Number of new column-4 chain steps added by a linked row `r` over accumulated step counts `acc`. -/
def stepDelta (acc : List ℕ) (r : Raw.Row × ℕ) : ℕ :=
  let cur := acc.getD (acc.length - 1) 0
  if r.1.getD 0 3 = 0 then
    let a := r.1.getD 3 3
    cur - acc.getD a 0
  else
    let a := r.1.getD (r.1.length - 2 - r.2) 3
    let b := r.1.getD (r.1.length - 1 - r.2) 4
    acc.getD b 0 - acc.getD a 0

/-- Accumulated column-4 step counts at addresses `0, 1, ..., U.length + 4` of `stem ++ U`. -/
def stepList (U : Pat) : List ℕ :=
  U.foldl (fun acc r => acc ++ [acc.getD (acc.length - 1) 0 + stepDelta acc r]) [0, 0, 0, 0, 1]

/-- Universal lower-bound chart for every valid linked tape `stem ++ U`. -/
def linkedFloor (U : Pat) : List ℕ :=
  [0, 1, tower (C2 0)] ++ ((stepList U).drop 3).map (fun s => tower (C2 (2 ^ s)))

theorem stepList_nil : stepList [] = [0, 0, 0, 0, 1] := rfl

theorem stepList_snoc (U : Pat) (r : Raw.Row × ℕ) :
    stepList (U ++ [r]) =
      stepList U ++ [(stepList U).getD ((stepList U).length - 1) 0 + stepDelta (stepList U) r] := by
  simp [stepList, List.foldl_append]

theorem stepList_length (U : Pat) : (stepList U).length = U.length + 5 := by
  induction U using List.reverseRecOn with
  | nil => rfl
  | append_singleton U r ih =>
    rw [stepList_snoc, List.length_append, List.length_singleton, List.length_append,
      List.length_singleton, ih]

theorem linkedFloor_length (U : Pat) : (linkedFloor U).length = (stem ++ U).length + 2 := by
  simp only [linkedFloor, List.length_append, List.length_map, List.length_drop, stepList_length,
    List.length_cons, List.length_nil]
  change 3 + (U.length + 5 - 3) = 3 + U.length + 2
  omega

/-- On `BOGainLimit.gainLimit` (`stem ++ factorRows`), `linkedFloor` equals `floorChart`. -/
theorem linkedFloor_factorRows : linkedFloor factorRows = floorChart := rfl

/-- On `stem ++ U` with `0 < U.length`, the first row of `U` is forced to be `([0,1,2,3,4,5], 3)`. -/
theorem linked_head_eq {U : Pat} (v : Valid (stem ++ U)) (f : Linked U) (hU : 0 < U.length) :
    U[0] = ([0, 1, 2, 3, 4, 5], 3) := by
  have h3 : 3 < (stem ++ U).length := by
    rw [List.length_append]; change 3 < 3 + U.length; omega
  have vr : RowAt 4 (stem ++ U)[3] := v.rows 3 h3
  have eq3 : (stem ++ U)[3] = U[0] := by
    rw [List.getElem_append_right (by change 3 ≤ 3; omega)]
    rfl
  rw [eq3] at vr
  have fm : Form U[0] := f U[0] (List.getElem_mem hU)
  generalize hr0 : U[0] = r0 at vr fm ⊢
  have inc := vr.increasing
  have own := vr.own
  have nxt := vr.next
  cases fm with
  | upper hu =>
    exfalso
    have hpos := vr.step_pos
    have hlen : 4 ≤ r0.1.length := by have := hu.2; omega
    have hlast : r0.1[r0.1.length - 1] = 5 := by
      have h' : r0.1[r0.1.length - 1]?.getD 0 = 5 := by simpa [fromEnd] using nxt
      rwa [List.getElem?_eq_getElem (by omega : r0.1.length - 1 < r0.1.length)] at h'
    have h0 : 3 ≤ r0.1[0] := hu.1 _ (List.getElem_mem (by omega))
    have h01 : r0.1[0] < r0.1[1] := List.pairwise_iff_getElem.mp inc 0 1 (by omega) (by omega) (by omega)
    have h12 : r0.1[1] < r0.1[2] := List.pairwise_iff_getElem.mp inc 1 2 (by omega) (by omega) (by omega)
    have h23 : r0.1[2] < r0.1[3] := List.pairwise_iff_getElem.mp inc 2 3 (by omega) (by omega) (by omega)
    have h3l : r0.1[3] ≤ r0.1[r0.1.length - 1] := by
      rcases eq_or_lt_of_le (show 3 ≤ r0.1.length - 1 by omega) with e | lt
      · simp [← e]
        exact le_rfl
      · exact (List.pairwise_iff_getElem.mp inc 3 (r0.1.length - 1) (by omega) (by omega) lt).le
    omega
  | @link w hw hhi =>
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hw
    have ha : 3 ≤ a := hhi a (by simp)
    have hinc : 2 < a ∧ a < b ∧ b < c :=
      ⟨List.pairwise_iff_getElem.mp inc 2 3 (by simp) (by simp) (by decide),
       List.pairwise_iff_getElem.mp inc 3 4 (by simp) (by simp) (by decide),
       List.pairwise_iff_getElem.mp inc 4 5 (by simp) (by simp) (by decide)⟩
    have hc : c = 5 := by simpa [fromEnd] using nxt
    have hb : b = 4 := by simpa [fromEnd] using own
    have ha' : a = 3 := by omega
    subst ha' hb hc
    rfl

private theorem valid_dropLast {U : Pat} {r : Raw.Row × ℕ}
    (v : Valid (stem ++ (U ++ [r]))) : Valid (stem ++ U) := by
  refine ⟨?_, fun i hi => ?_⟩
  · exact ⟨[([0, 1, 2, 3, 4], 2)] ++ U, rfl⟩
  · have hi' : i < (stem ++ (U ++ [r])).length := by
      simp only [List.length_append, List.length_singleton] at hi ⊢; omega
    have hr := v.rows i hi'
    have hget : (stem ++ (U ++ [r]))[i]'hi' = (stem ++ U)[i]'hi := by
      simp only [← List.append_assoc, List.getElem_append_left hi]
    rwa [hget] at hr

private theorem admitted_dropLast {U : Pat} {r : Raw.Row × ℕ} {ys : List ℕ}
    (h : Admitted (stem ++ (U ++ [r])) ys) : Admitted (stem ++ U) ys.dropLast := by
  have len : ys.length = (stem ++ (U ++ [r])).length + 2 := h.length
  have len' : ys.dropLast.length = (stem ++ U).length + 2 := by
    rw [List.length_dropLast, len]
    simp only [List.length_append, List.length_singleton]
    omega
  have pref : ys.dropLast <+: ys := List.dropLast_prefix ys
  have proj : Project (stem ++ (U ++ [r])) ys.dropLast := restrict h pref
  exact (finished (P := stem ++ U) len').mp
    ⟨valid_dropLast h.valid, len'.le, proj.sorted, fun t mt =>
      proj.rows t (by rw [← List.append_assoc]; exact List.mem_append_left _ mt)⟩

private theorem getElem_dropLast {ys : List ℕ} {i : ℕ} (hi : i < ys.dropLast.length) :
    ys.dropLast[i] = ys[i]'(by rw [List.length_dropLast] at hi; omega) := by
  exact List.getElem_dropLast hi

private theorem pairwise_lt_getElem {l : List ℕ} (h : l.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (ij : i < j) : l[i] < l[j] :=
  List.pairwise_iff_getElem.mp h i j hi hj ij

private theorem pairwise_le_getElem {l : List ℕ} (h : l.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (ij : i ≤ j) : l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le ij with rfl | lt
  · exact le_rfl
  · exact (pairwise_lt_getElem h hi hj lt).le

/-- Monotonicity of `stepList U` from index 3 onward, for every valid linked tape `stem ++ U`. -/
theorem stepList_strict {U : Pat} (v : Valid (stem ++ U)) (f : Linked U) :
    ∀ i, 3 ≤ i → (hi : i + 1 < (stepList U).length) →
      (stepList U)[i]'(by omega) < (stepList U)[i + 1] := by
  induction U using List.reverseRecOn with
  | nil =>
    intro i h3 hi
    simp only [stepList_nil, List.length_cons, List.length_nil] at hi ⊢
    obtain rfl : i = 3 := by omega
    simp
  | append_singleton U r ih =>
    have vU : Valid (stem ++ U) := valid_dropLast v
    have fU : Linked U := (Linked.cat.mp f).1
    have fr : Form r := (Linked.cat.mp f).2 r (by simp)
    have ihU := ih vU fU
    have hmono : ∀ a b, (ha : 3 ≤ a) → (ab : a < b) → (hb : b < (stepList U).length) →
        (stepList U)[a]'(by omega) < (stepList U)[b] := by
      intro a b ha ab hb
      induction b with
      | zero => omega
      | succ b ihb =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ab) with rfl | lt
        · exact ihU a ha hb
        · exact (ihb lt (by omega)).trans (ihU b (by omega) hb)
    have hlenU : (stepList U).length = U.length + 5 := stepList_length U
    have hidx : (stem ++ U).length < (stem ++ (U ++ [r])).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have vr : RowAt (U.length + 4) r := by
      have hr := v.rows (stem ++ U).length hidx
      have hget : (stem ++ (U ++ [r]))[(stem ++ U).length]'hidx = r := by
        simp [← List.append_assoc]
      rw [hget] at hr
      have hlen : (stem ++ U).length + 1 = U.length + 4 := by
        rw [List.length_append]; change 3 + U.length + 1 = U.length + 4; omega
      rwa [hlen] at hr
    have hpos_delta : 0 < stepDelta (stepList U) r := by
      cases fr with
      | upper hu =>
        have hpos := vr.step_pos
        have hlenr : r.2 + 3 ≤ r.1.length := hu.2
        have h0ge : 3 ≤ r.1[0]'(by omega) := hu.1 _ (List.getElem_mem (by omega))
        have h0ne : r.1.getD 0 3 ≠ 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; omega
        unfold stepDelta
        simp only [h0ne, ↓reduceIte]
        have ia : r.1.length - 2 - r.2 < r.1.length := by omega
        have ib : r.1.length - 1 - r.2 < r.1.length := by omega
        rw [List.getD_eq_getElem _ _ ia, List.getD_eq_getElem _ _ ib]
        have ha3 : 3 ≤ r.1[r.1.length - 2 - r.2] := hu.1 _ (List.getElem_mem ia)
        have hab : r.1[r.1.length - 2 - r.2] < r.1[r.1.length - 1 - r.2] :=
          pairwise_lt_getElem vr.increasing ia ib (by omega)
        have hble : r.1[r.1.length - 1 - r.2] ≤ U.length + 4 := by
          have hown : r.1[r.1.length - 2]'(by omega) = U.length + 4 := by
            have h' : r.1[r.1.length - 2]?.getD 0 = U.length + 4 := by simpa [fromEnd] using vr.own
            rwa [List.getElem?_eq_getElem (by omega : r.1.length - 2 < r.1.length)] at h'
          rw [← hown]
          exact pairwise_le_getElem vr.increasing ib (by omega) (by omega)
        have hblt : r.1[r.1.length - 1 - r.2] < (stepList U).length := by omega
        have halt : r.1[r.1.length - 2 - r.2] < (stepList U).length := by omega
        rw [List.getD_eq_getElem _ _ hblt, List.getD_eq_getElem _ _ halt]
        have := hmono _ _ ha3 hab hblt
        omega
      | @link w hw hhi =>
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hw
        unfold stepDelta
        simp only [List.cons_append, List.nil_append, List.getD_cons_zero, ↓reduceIte,
          List.getD_cons_succ]
        have ha3 : 3 ≤ a := hhi a (by simp)
        have hown : b = U.length + 4 := by simpa [fromEnd] using vr.own
        have hab : a < b := by
          have := pairwise_lt_getElem vr.increasing (i := 3) (j := 4) (by simp) (by simp) (by decide)
          simpa using this
        have halt : a < (stepList U).length := by omega
        have hlast : (stepList U).length - 1 < (stepList U).length := by omega
        rw [List.getD_eq_getElem _ _ hlast, List.getD_eq_getElem _ _ halt]
        have := hmono a ((stepList U).length - 1) ha3 (by omega) hlast
        omega
    intro i h3 hi
    simp only [stepList_snoc] at hi ⊢
    rw [List.length_append, List.length_singleton] at hi
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
    · have hi' : i = (stepList U).length - 1 := by omega
      have h1 : (stepList U ++ [(stepList U).getD ((stepList U).length - 1) 0 + stepDelta (stepList U) r])[i]'(by
          rw [List.length_append, List.length_singleton]; omega) = (stepList U)[i]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : (stepList U ++ [(stepList U).getD ((stepList U).length - 1) 0 + stepDelta (stepList U) r])[i + 1]'(by
          rw [List.length_append, List.length_singleton]; omega) =
          (stepList U).getD ((stepList U).length - 1) 0 + stepDelta (stepList U) r := by
        rw [List.getElem_append_right (by omega)]
        have : i + 1 - (stepList U).length = 0 := by omega
        simp [this]
      rw [h1, h2, List.getD_eq_getElem _ _ (by omega : (stepList U).length - 1 < (stepList U).length)]
      subst hi'
      omega
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact ihU i h3 hlt

/-- For every valid linked tape `stem ++ U` and every admitted chart `ys` at level `N`,
addresses `3 ≤ i ≤ j` are connected by a fixed-level column-4 chain of length
`(stepList U)[j] - (stepList U)[i]`. -/
theorem linked_chainAt {U : Pat} {ys : List ℕ} {N : ℕ}
    (v : Valid (stem ++ U)) (f : Linked U) (h : Admitted (stem ++ U) ys)
    (hN : ∀ x ∈ ys, x < N) :
    ∀ i j, (h3 : 3 ≤ i) → (ij : i ≤ j) → (hj : j < ys.length) →
      ChainAt N (ys[2]'(by omega)) (ys[i]'(by omega))
        ((stepList U)[j]'(by rw [stepList_length]; have := h.length; rw [List.length_append] at this; change j < U.length + 5; change ys.length = 3 + U.length + 2 at this; omega) -
         (stepList U)[i]'(by rw [stepList_length]; have := h.length; rw [List.length_append] at this; change i < U.length + 5; change ys.length = 3 + U.length + 2 at this; omega))
        (ys[j]'hj) := by
  induction U using List.reverseRecOn generalizing ys with
  | nil =>
    have len : ys.length = 5 := by
      have := h.length; rw [List.append_nil] at this; exact this
    rcases ys with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨q, qs⟩⟩⟩⟩⟩⟩ <;> simp at len
    have hstem : Admitted stem [x0, x1, x2, x3, x4] := by simpa using h
    have hx4N : x4 < N := hN x4 (by simp)
    obtain ⟨_, _, l23, l34, _, _⟩ := stem_words hstem hx4N
    obtain ⟨w, sw, w₀, w₁⟩ := stem_derived hstem hx4N
    intro i j h3 ij hj
    simp only [List.length_cons, List.length_nil] at hj
    have hcase : (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .nil l23
    · exact .nil (l23.trans l34)
    · exact .snoc (.nil l23) l34 ⟨w, sw, w₀, w₁⟩
  | append_singleton U r ih =>
    have vU : Valid (stem ++ U) := valid_dropLast v
    have fU : Linked U := (Linked.cat.mp f).1
    have fr : Form r := (Linked.cat.mp f).2 r (by simp)
    have hU : Admitted (stem ++ U) ys.dropLast := admitted_dropLast h
    have hNU : ∀ x ∈ ys.dropLast, x < N := fun x mx => hN x (List.dropLast_subset ys mx)
    have ihU := ih vU fU hU hNU
    have hlen_ys : ys.length = U.length + 6 := by
      have := h.length
      simp only [List.length_append, List.length_singleton] at this
      change ys.length = 3 + (U.length + 1) + 2 at this
      omega
    have hlen_dl : ys.dropLast.length = U.length + 5 := by
      rw [List.length_dropLast, hlen_ys]; omega
    have hlen_st : (stepList U).length = U.length + 5 := stepList_length U
    -- Lift IH from `ys.dropLast` to `ys`
    have ih_ys : ∀ a b, (ha : 3 ≤ a) → (ab : a ≤ b) → (hb : b < U.length + 5) →
        ChainAt N (ys[2]'(by omega)) (ys[a]'(by omega))
          ((stepList U)[b]'(by omega) - (stepList U)[a]'(by omega)) (ys[b]'(by omega)) := by
      intro a b ha ab hb
      have ch := ihU a b ha ab (by omega)
      simpa [getElem_dropLast] using ch
    -- Extract RowAt and witness for `r`
    have hidx : (stem ++ U).length < (stem ++ (U ++ [r])).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have vr : RowAt (U.length + 4) r := by
      have hr := v.rows (stem ++ U).length hidx
      have hget : (stem ++ (U ++ [r]))[(stem ++ U).length]'hidx = r := by
        simp [← List.append_assoc]
      rw [hget] at hr
      have hlen : (stem ++ U).length + 1 = U.length + 4 := by
        rw [List.length_append]; change 3 + U.length + 1 = U.length + 4; omega
      rwa [hlen] at hr
    have hrmem : r ∈ stem ++ (U ++ [r]) :=
      List.mem_append_right _ (List.mem_append_right _ (by simp))
    have hrow_r := h.rows r hrmem
    have hlast_r : r.1[r.1.length - 1]'(by have := vr.nontrivial; omega) = U.length + 5 := by
      have h' : r.1[r.1.length - 1]?.getD 0 = U.length + 5 := by simpa [fromEnd] using vr.next
      rwa [List.getElem?_eq_getElem (by have := vr.nontrivial; omega : r.1.length - 1 < r.1.length)] at h'
    have hentry_le : ∀ t (ht : t < r.1.length), r.1[t] ≤ U.length + 5 := by
      intro t ht
      have hle := pairwise_le_getElem vr.increasing (j := r.1.length - 1) ht (by have := vr.nontrivial; omega) (by omega)
      rw [hlast_r] at hle
      exact hle
    have hread_lt : ∀ x ∈ r.1.map (RealizeTapeRecognition.read ys), x < N := by
      intro x mx
      simp only [List.mem_map] at mx
      obtain ⟨idx, midx, rfl⟩ := mx
      obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp midx
      have hidx_le : r.1[pos] ≤ U.length + 5 := hentry_le pos hpos
      simp only [RealizeTapeRecognition.read]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hN _ (List.getElem_mem (by omega))
    obtain ⟨fw, ⟨_, hfw_sig⟩, hfw_act⟩ := (witness_at hread_lt r.2).mp hrow_r
    -- Helper for reading `ys` at an entry of `r.1`
    have hread_at : ∀ t (ht : t < r.1.length),
        (r.1.map (RealizeTapeRecognition.read ys))[t]'(by simpa using ht) =
          ys[r.1[t]]'(by have := hentry_le t ht; omega) := by
      intro t ht
      simp only [RealizeTapeRecognition.read, List.getElem_map]
      have := hentry_le t ht
      exact List.getD_eq_getElem ys 0 (by omega)
    -- Construct the single new chain step from `ys[U.length + 4]` to `ys[U.length + 5]`
    have hnew : ChainAt N (ys[2]'(by omega)) (ys[U.length + 4]'(by omega))
        (stepDelta (stepList U) r) (ys[U.length + 5]'(by omega)) := by
      cases fr with
      | upper hu =>
        have hpos := vr.step_pos
        have hlenr : r.2 + 3 ≤ r.1.length := hu.2
        have h0ge : 3 ≤ r.1[0]'(by omega) := hu.1 _ (List.getElem_mem (by omega))
        have h0ne : r.1.getD 0 3 ≠ 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; omega
        unfold stepDelta
        simp only [h0ne, ↓reduceIte]
        have ia : r.1.length - 2 - r.2 < r.1.length := by omega
        have ib : r.1.length - 1 - r.2 < r.1.length := by omega
        rw [List.getD_eq_getElem _ _ ia, List.getD_eq_getElem _ _ ib]
        have ha3 : 3 ≤ r.1[r.1.length - 2 - r.2] := hu.1 _ (List.getElem_mem ia)
        have hab : r.1[r.1.length - 2 - r.2] < r.1[r.1.length - 1 - r.2] :=
          pairwise_lt_getElem vr.increasing ia ib (by omega)
        have hown : r.1[r.1.length - 2]'(by omega) = U.length + 4 := by
          have h' : r.1[r.1.length - 2]?.getD 0 = U.length + 4 := by simpa [fromEnd] using vr.own
          rwa [List.getElem?_eq_getElem (by omega : r.1.length - 2 < r.1.length)] at h'
        have hnxt : r.1[r.1.length - 1]'(by omega) = U.length + 5 := by
          have h' : r.1[r.1.length - 1]?.getD 0 = U.length + 5 := by simpa [fromEnd] using vr.next
          rwa [List.getElem?_eq_getElem (by omega : r.1.length - 1 < r.1.length)] at h'
        have hble : r.1[r.1.length - 1 - r.2] ≤ U.length + 4 := by
          rw [← hown]; exact pairwise_le_getElem vr.increasing ib (by omega) (by omega)
        have hblt : r.1[r.1.length - 1 - r.2] < (stepList U).length := by omega
        have halt : r.1[r.1.length - 2 - r.2] < (stepList U).length := by omega
        rw [List.getD_eq_getElem _ _ hblt, List.getD_eq_getElem _ _ halt]
        have ch_ab := ih_ys (r.1[r.1.length - 2 - r.2]) (r.1[r.1.length - 1 - r.2]) ha3 hab.le (by omega)
        have hfw_fix : actN N fw (ys[2]'(by omega)) = ys[2]'(by omega) := by
          apply actN_fix
          rw [hfw_sig, hread_at 0 (by omega)]
          have h0le := hentry_le 0 (by omega)
          exact pairwise_lt_getElem h.sorted (by omega) (by omega) (by omega)
        have hfw_a : actN N fw (ys[r.1[r.1.length - 2 - r.2]]'(by omega)) = ys[U.length + 4]'(by omega) := by
          have ha_eq := hfw_act (r.1.length - 2 - r.2) (by simp; omega)
          rw [hread_at (r.1.length - 2 - r.2) ia, hread_at (r.1.length - 2 - r.2 + r.2) (by omega)] at ha_eq
          have hidx_eq : r.1.length - 2 - r.2 + r.2 = r.1.length - 2 := by omega
          simpa [hidx_eq, hown] using ha_eq
        have hfw_b : actN N fw (ys[r.1[r.1.length - 1 - r.2]]'(by omega)) = ys[U.length + 5]'(by omega) := by
          have hb_eq := hfw_act (r.1.length - 1 - r.2) (by simp; omega)
          rw [hread_at (r.1.length - 1 - r.2) ib, hread_at (r.1.length - 1 - r.2 + r.2) (by omega)] at hb_eq
          have hidx_eq : r.1.length - 1 - r.2 + r.2 = r.1.length - 1 := by omega
          simpa [hidx_eq, hnxt] using hb_eq
        have hpushed := ch_ab.push hfw_fix (by rw [hfw_b]; exact hN _ (List.getElem_mem (by omega)))
        rw [hfw_a, hfw_b] at hpushed
        exact hpushed
      | @link w hw hhi =>
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hw
        unfold stepDelta
        simp only [List.cons_append, List.nil_append, List.getD_cons_zero, ↓reduceIte,
          List.getD_cons_succ]
        have ha3 : 3 ≤ a := hhi a (by simp)
        have hown : b = U.length + 4 := by simpa [fromEnd] using vr.own
        have hnxt : c = U.length + 5 := by simpa [fromEnd] using vr.next
        have hab : a < b := by
          have := pairwise_lt_getElem vr.increasing (i := 3) (j := 4) (by simp) (by simp) (by decide)
          simpa using this
        subst hown hnxt
        have halt : a < (stepList U).length := by omega
        have hlast : (stepList U).length - 1 < (stepList U).length := by omega
        rw [List.getD_eq_getElem _ _ hlast, List.getD_eq_getElem _ _ halt]
        have hlast_eq : (stepList U).length - 1 = U.length + 4 := by omega
        have ch_ab := ih_ys a (U.length + 4) ha3 hab.le (by omega)
        -- Extract word `u` from row 1 of `stem`: `ys[0] ↦ ys[1] ↦ ys[2] ↦ ys[3]`
        have hrow_u := h.rows ([0, 1, 2, 3], 1) (List.mem_append_left _ (by decide))
        have hread_u_lt : ∀ x ∈ ([0, 1, 2, 3] : Raw.Row).map (RealizeTapeRecognition.read ys), x < N := by
          intro x mx
          simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at mx
          rcases mx with ⟨i, rfl | rfl | rfl | rfl, rfl⟩ <;>
            · simp only [RealizeTapeRecognition.read]
              rw [List.getD_eq_getElem _ _ (by omega)]; exact hN _ (List.getElem_mem (by omega))
        obtain ⟨u, ⟨_, hu_sig⟩, hu_act⟩ := (witness_at hread_u_lt 1).mp hrow_u
        have hu_sig' : sigN N u = ys[0]'(by omega) := by
          simpa [RealizeTapeRecognition.read, List.getElem?_eq_getElem (by omega : 0 < ys.length)] using hu_sig
        have hu0 : actN N u (ys[0]'(by omega)) = ys[1]'(by omega) := by
          simpa [RealizeTapeRecognition.read, List.getElem?_eq_getElem (by omega : 0 < ys.length),
            List.getElem?_eq_getElem (by omega : 1 < ys.length)] using hu_act 0 (by simp)
        have hu1 : actN N u (ys[1]'(by omega)) = ys[2]'(by omega) := by
          simpa [RealizeTapeRecognition.read, List.getElem?_eq_getElem (by omega : 1 < ys.length),
            List.getElem?_eq_getElem (by omega : 2 < ys.length)] using hu_act 1 (by simp)
        have hfw0 : actN N fw (ys[0]'(by omega)) = ys[a]'(by omega) := by
          have e := hfw_act 0 (by simp)
          simpa [RealizeTapeRecognition.read, List.getElem?_eq_getElem (by omega : 0 < ys.length),
            List.getElem?_eq_getElem (by omega : a < ys.length)] using e
        have hfw1 : actN N fw (ys[1]'(by omega)) = ys[U.length + 4]'(by omega) := by
          have e := hfw_act 1 (by simp)
          simpa [RealizeTapeRecognition.read, List.getElem?_eq_getElem (by omega : 1 < ys.length),
            List.getElem?_eq_getElem (by omega : U.length + 4 < ys.length)] using e
        have hfw2 : actN N fw (ys[2]'(by omega)) = ys[U.length + 5]'(by omega) := by
          have e := hfw_act 2 (by simp)
          simpa [RealizeTapeRecognition.read, List.getElem?_eq_getElem (by omega : 2 < ys.length),
            List.getElem?_eq_getElem (by omega : U.length + 5 < ys.length)] using e
        -- Push `ch_ab` by `g = fw · u`
        have hg_sig : sigN N (.dot fw u) = ys[a]'(by omega) := by
          rw [sigN_app, hu_sig', hfw0]
        have hg_fix : actN N (.dot fw u) (ys[2]'(by omega)) = ys[2]'(by omega) := by
          apply actN_fix
          rw [hg_sig]
          exact pairwise_lt_getElem h.sorted (by omega) (by omega) (by omega)
        have hg_a : actN N (.dot fw u) (ys[a]'(by omega)) = ys[U.length + 4]'(by omega) := by
          have i := actN_app N fw u (ys[0]'(by omega))
          rwa [hfw0, hu0, hfw1] at i
        have hg_b : actN N (.dot fw u) (ys[U.length + 4]'(by omega)) = ys[U.length + 5]'(by omega) := by
          have i := actN_app N fw u (ys[1]'(by omega))
          rwa [hfw1, hu1, hfw2] at i
        have hpushed := ch_ab.push hg_fix (by rw [hg_b]; exact hN _ (List.getElem_mem (by omega)))
        rw [hg_a, hg_b] at hpushed
        simpa [hlast_eq] using hpushed
    -- Combine `ih_ys` with `hnew`
    intro i j h3 ij hj
    have hstep_get_left : ∀ m (hm : m < U.length + 5),
        (stepList (U ++ [r]))[m]'(by rw [stepList_length, List.length_append, List.length_singleton]; omega) =
          (stepList U)[m]'(by omega) := by
      intro m hm
      simp only [stepList_snoc]
      exact List.getElem_append_left (by omega)
    have hstep_get_last :
        (stepList (U ++ [r]))[U.length + 5]'(by rw [stepList_length, List.length_append, List.length_singleton]; omega) =
          (stepList U)[U.length + 4]'(by omega) + stepDelta (stepList U) r := by
      simp only [stepList_snoc]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_st, Nat.sub_self, List.getElem_cons_zero]
      have hsub : U.length + 5 - 1 = U.length + 4 := by omega
      rw [hsub, List.getD_eq_getElem _ _ (by omega)]
    rcases eq_or_lt_of_le (show j ≤ U.length + 5 by omega) with rfl | hjlt
    · rcases eq_or_lt_of_le ij with rfl | hilt
      · rw [Nat.sub_self]
        exact .nil (pairwise_lt_getElem h.sorted (by omega) (by omega) (by omega))
      · have hle_step : (stepList U)[i]'(by omega) ≤ (stepList U)[U.length + 4]'(by omega) := by
          rcases eq_or_lt_of_le (show i ≤ U.length + 4 by omega) with rfl | hlt'
          · exact le_rfl
          · have hst := stepList_strict vU fU
            have : ∀ a b, (ha : 3 ≤ a) → (ab : a < b) → (hb : b < (stepList U).length) →
                (stepList U)[a]'(by omega) < (stepList U)[b] := by
              intro a b ha ab hb
              induction b with
              | zero => omega
              | succ b ihb =>
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ab) with rfl | lt
                · exact hst a ha hb
                · exact (ihb lt (by omega)).trans (hst b (by omega) hb)
            exact (this i (U.length + 4) h3 hlt' (by omega)).le
        have hch := (ih_ys i (U.length + 4) h3 (by omega) (by omega)).append hnew
        have harith : (stepList U)[U.length + 4]'(by omega) - (stepList U)[i]'(by omega) +
            stepDelta (stepList U) r =
            (stepList U)[U.length + 4]'(by omega) + stepDelta (stepList U) r -
              (stepList U)[i]'(by omega) := by omega
        rw [harith] at hch
        simpa [hstep_get_last, hstep_get_left i (by omega)] using hch
    · simpa [hstep_get_left i (by omega), hstep_get_left j hjlt] using ih_ys i j h3 ij hjlt

private theorem stepList_three (U : Pat) :
    (stepList U)[3]'(by rw [stepList_length]; omega) = 0 := by
  induction U using List.reverseRecOn with
  | nil => rfl
  | append_singleton U r ih =>
    simp only [stepList_snoc]
    rw [List.getElem_append_left (by rw [stepList_length]; omega)]
    exact ih

private theorem stepList_four (U : Pat) :
    (stepList U)[4]'(by rw [stepList_length]; omega) = 1 := by
  induction U using List.reverseRecOn with
  | nil => rfl
  | append_singleton U r ih =>
    simp only [stepList_snoc]
    rw [List.getElem_append_left (by rw [stepList_length]; omega)]
    exact ih

/-- Address-by-address column-4 lower bound for every admitted chart of any valid linked tape `stem ++ U`. -/
theorem linked_columns {U : Pat} {ys : List ℕ} (v : Valid (stem ++ U)) (f : Linked U)
    (h : Admitted (stem ++ U) ys) :
    ∀ k, 3 ≤ k → (hk : k < ys.length) →
      ys[0]'(by omega) + tower (C2 (2 ^ (stepList U)[k]'(by
        rw [stepList_length]; have := h.length; rw [List.length_append] at this
        change ys.length = 3 + U.length + 2 at this; omega))) ≤ ys[k]'hk := by
  have len : ys.length = U.length + 5 := by
    have := h.length; rw [List.length_append] at this
    change ys.length = 3 + U.length + 2 at this; omega
  let N := ys[ys.length - 1]'(by omega) + 1
  have hN : ∀ x ∈ ys, x < N := by
    intro x mx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp mx
    have hle := pairwise_le_getElem h.sorted hidx (by omega : ys.length - 1 < ys.length) (by omega)
    omega
  have hstem : Admitted stem (ys.take 5) := by
    have h5 : (ys.take 5).length = 5 := by rw [List.length_take]; omega
    exact (prefix_iff v f h5).mp (restrict h (List.take_prefix 5 ys))
  have htake : ys.take 5 = [ys[0]'(by omega), ys[1]'(by omega), ys[2]'(by omega),
      ys[3]'(by omega), ys[4]'(by omega)] := by
    rcases ys with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, rest⟩⟩⟩⟩⟩ <;> simp at len ⊢
  rw [htake] at hstem
  obtain ⟨o01, o12, o23, _, ⟨u, su, u0, u1, u2⟩, _⟩ := stem_words (N := N) hstem (hN _ (List.getElem_mem (by omega)))
  have z : Triple (ys[0]'(by omega)) (ys[1]'(by omega)) (ys[2]'(by omega)) :=
    hstem.rows ([0, 1, 2], 1) (by decide)
  have Z : Quad (ys[0]'(by omega)) (ys[1]'(by omega)) (ys[2]'(by omega)) (ys[3]'(by omega)) :=
    ⟨N, u, hN _ (List.getElem_mem (by omega)), su, u0, u1, u2⟩
  have hstep3 : (stepList U)[3]'(by rw [stepList_length]; omega) = 0 := stepList_three U
  intro k h3 hk
  have chAt := linked_chainAt v f h hN 3 k le_rfl h3 hk
  rw [hstep3, Nat.sub_zero] at chAt
  have ch := chAt.toChain (hN _ (List.getElem_mem hk))
  exact ch.column_count z Z o01 o12 o23

private theorem forall₂_of_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length)
    (h : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), R l₁[i] l₂[i]) :
    List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b u =>
      exact .cons (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) (fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)))

/-- Every admitted chart of a valid linked tape `stem ++ U` lies pointwise at or above `linkedFloor U`. -/
theorem linked_floor {U : Pat} {ys : List ℕ} (v : Valid (stem ++ U)) (f : Linked U)
    (h : Admitted (stem ++ U) ys) :
    List.Forall₂ (· ≤ ·) (linkedFloor U) ys := by
  have len_eq : (linkedFloor U).length = ys.length := by
    rw [linkedFloor_length, h.length]
  have len_ys : ys.length = U.length + 5 := by
    have := h.length; rw [List.length_append] at this
    change ys.length = 3 + U.length + 2 at this; omega
  refine forall₂_of_getElem len_eq fun k hk1 hk2 => ?_
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact Nat.zero_le _
    · have o01 := pairwise_lt_getElem h.sorted (i := 0) (j := 1) (by omega) (by omega) (by decide)
      change 1 ≤ ys[1]; omega
    · have o01 := pairwise_lt_getElem h.sorted (i := 0) (j := 1) (by omega) (by omega) (by decide)
      have o12 := pairwise_lt_getElem h.sorted (i := 1) (j := 2) (by omega) (by omega) (by decide)
      change tower (C2 0) ≤ ys[2]
      have : tower (C2 0) = 2 := by decide
      omega
  · have hcol := linked_columns v f h k hk3 hk2
    have hget : (linkedFloor U)[k]'hk1 =
        tower (C2 (2 ^ (stepList U)[k]'(by rw [stepList_length]; omega))) := by
      simp only [linkedFloor]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_drop]
      congr 4
      omega
    rw [hget]
    exact (Nat.le_add_left _ _).trans hcol

/-- If `linkedFloor U` is admitted for `stem ++ U`, it is the pointwise-least chart of `stem ++ U`. -/
theorem linked_least_of_admitted {U : Pat} (v : Valid (stem ++ U)) (f : Linked U)
    (a : Admitted (stem ++ U) (linkedFloor U)) :
    Least (stem ++ U) (linkedFloor U) :=
  ⟨a, fun _ h => linked_floor v f h⟩

/-- On any non-empty valid linked tape `stem ++ U`, `(stepList U)[5] = 2`. -/
theorem stepList_five {U : Pat} (v : Valid (stem ++ U)) (f : Linked U) (hU : 0 < U.length) :
    (stepList U)[5]'(by rw [stepList_length]; omega) = 2 := by
  induction U using List.reverseRecOn with
  | nil => simp at hU
  | append_singleton U r ih =>
    rcases U.eq_nil_or_concat with rfl | ⟨U', r', rfl⟩
    · have hr : ([r] : Pat)[0] = ([0, 1, 2, 3, 4, 5], 3) := linked_head_eq v f (by simp)
      simp only [List.getElem_cons_zero] at hr
      subst hr
      rfl
    · simp only [stepList_snoc]
      rw [List.getElem_append_left (by rw [stepList_length, List.length_concat]; omega)]
      exact ih (valid_dropLast v) (Linked.cat.mp f).1 (by simp)

/-- Unconditional lower bounds at addresses 4 and 5 for every non-empty valid linked tape `stem ++ U`. -/
theorem linked_fifth_lower {U : Pat} {ys : List ℕ} (v : Valid (stem ++ U)) (f : Linked U)
    (hU : 0 < U.length) (h : Admitted (stem ++ U) ys) :
    256 ≤ ys[4]'(by have := h.length; rw [List.length_append] at this; change ys.length = 3 + U.length + 2 at this; omega) ∧
    2 ^ (2 ^ 2059) ≤ ys[5]'(by have := h.length; rw [List.length_append] at this; change ys.length = 3 + U.length + 2 at this; omega) := by
  have len : ys.length = U.length + 5 := by
    have := h.length; rw [List.length_append] at this
    change ys.length = 3 + U.length + 2 at this; omega
  have hstep4 : (stepList U)[4]'(by rw [stepList_length]; omega) = 1 := stepList_four U
  have hstep5 := stepList_five v f hU
  have c4 := linked_columns v f h 4 (by decide) (by omega)
  have c5 := linked_columns v f h 5 (by decide) (by omega)
  rw [hstep4] at c4
  rw [hstep5] at c5
  have t4 : tower (C2 (2 ^ 1)) = 256 := by decide
  have t5 : C2 (2 ^ 2) = 2059 := by decide
  rw [t4] at c4
  rw [t5, tower] at c5
  exact ⟨(Nat.le_add_left _ _).trans c4, (Nat.le_add_left _ _).trans c5⟩

/-- Universal floor for every legal Mixed tape at every supported base (no `Leveled` needed). -/
theorem mixed_floor {T : ℕ → Pat} {F : K → K} {p : Mixed} {ys : List ℕ}
    (g : Jumps T F) (v : p.legal) (h : Admitted (p.tape T) ys) :
    List.Forall₂ (· ≤ ·) (linkedFloor (p.rows T)) ys :=
  linked_floor (mixed_shape g v).1 (mixed_shape g v).2 h

/-- Every admitted chart of every legal Mixed tape has `ys[4] ≥ 256` and `ys[5] ≥ 2^(2^2059)`. -/
theorem mixed_fifth_lower {T : ℕ → Pat} {F : K → K} {p : Mixed} {ys : List ℕ}
    (g : Jumps T F) (v : p.legal) (h : Admitted (p.tape T) ys) :
    256 ≤ ys[4]'(by have := h.length; have hpos := (Mixed.exact g p v).len; simp [Mixed.tape] at this; omega) ∧
    2 ^ (2 ^ 2059) ≤ ys[5]'(by have := h.length; have hpos := (Mixed.exact g p v).len; simp [Mixed.tape] at this; omega) :=
  linked_fifth_lower (mixed_shape g v).1 (mixed_shape g v).2 (Mixed.exact g p v).len h

/-- Every admitted chart of every parsed Mixed tape lies at or above `linkedFloor (p.rows T)`. -/
theorem parsed_floor {T : ℕ → Pat} {F : K → K} {P : Pat} {p : Mixed} {ys : List ℕ}
    (g : Jumps T F) (hp : Mixed.Parse.decode (T 5) P = some p) (h : Admitted P ys) :
    List.Forall₂ (· ≤ ·) (linkedFloor (p.rows T)) ys := by
  obtain ⟨v, rfl⟩ := Mixed.Parse.decoded g.toSegment hp
  exact mixed_floor g v h

/-! ## Section 3: Exact admissibility of `BOGainLimit.gainLimit` and `floorChart` -/

/-- A stride-2 word `r` with critical index `a` sending `a ↦ c`, `b ↦ d`, `c ↦ e`. -/
def StrideTwo (a b c d e : ℕ) : Prop :=
  ∃ N r, e < N ∧ sigN N r = a ∧ actN N r a = c ∧ actN N r b = d ∧ actN N r c = e

/-- The four open critical-value conditions (U1)–(U4) at `floorChart`. -/
def U1_floor : Prop := Triple 4 256 (tower (C2 4))
def U12_floor : Prop := Quad 4 256 (tower (C2 4)) (tower (C2 8))
def U3a_floor : Prop := StrideTwo 4 256 (tower (C2 4)) (tower (C2 8)) (tower (C2 16))
def U3b_floor : Prop := Quad (tower (C2 4)) (tower (C2 8)) (tower (C2 16)) (tower (C2 32))
def U4_floor : Prop := Triple (tower (C2 8)) (tower (C2 32)) (tower (C2 128))

private theorem sig_of_pos_move {N x : ℕ} {w : LTerm} (m : actN N w 0 = x) (p : 0 < x) :
    sigN N w = 0 := by
  by_contra! q
  have f := actN_fix (Nat.pos_of_ne_zero q)
  omega

/-- On base points `0, 1, 2`, a stride-3 link row `[0, 1, 2, a, b, c]` is witnessed iff `Triple a b c`. -/
theorem row_link_iff_triple {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (witness [0, 1, 2, a, b, c] 3).isSome = true ↔ Triple a b c := by
  constructor
  · intro hw
    let N := c + 9
    have hg : ∀ i ∈ [0, 1, 2, a, b, c], i < N := by simp; omega
    obtain ⟨t, ⟨_, _⟩, rt⟩ := (witness_at hg 3).mp hw
    have t0 : actN N t 0 = a := rt 0 (by simp)
    have t1 : actN N t 1 = b := rt 1 (by simp)
    have t2 : actN N t 2 = c := rt 2 (by simp)
    obtain ⟨cg, g0, g1, _, _⟩ := generator_small (show 9 ≤ N by omega)
    have gs : sigN N (.dot t .gen) = a := by rw [sigN_app, cg, t0]
    have ga : actN N (.dot t .gen) a = b := by
      have i := actN_app N t .gen 0; rwa [t0, g0, t1] at i
    have gb : actN N (.dot t .gen) b = c := by
      have i := actN_app N t .gen 1; rwa [t1, g1, t2] at i
    exact (triple_iff (by omega) (by omega) (by omega)).mpr ⟨.dot t .gen, gs, ga, gb⟩
  · intro ht
    let N := c + 9
    obtain ⟨v, sv, v0, v1⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp ht
    obtain ⟨W, hp⟩ := orbit_pull N v
    obtain ⟨cg, g0, g1, _, _⟩ := generator_small (show 9 ≤ N by omega)
    have p0 := hp 0
    have p1 := hp 1
    have p2 := hp 2
    simp only [RealizeFiniteOrbits.orbit] at p0 p1 p2
    rw [cg, sv] at p0
    rw [cg, sv, g0, v0] at p1
    rw [cg, sv, g0, g1, v0, v1] at p2
    have hg : ∀ i ∈ [0, 1, 2, a, b, c], i < N := by simp; omega
    refine (witness_at hg 3).mpr ⟨W, ⟨by simp, sig_of_pos_move p0.symm ha⟩, ?_⟩
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact p0.symm
    · exact p1.symm
    · exact p2.symm

/-- Exact admissibility characterization of `BOGainLimit.gainLimit` on the stem's least prefix
`[0, 1, 2, 4, 256]`. In particular, row 3 (`p = ([0,1,2,3,4,5], 3)`) is unconditionally redundant
given `Quad 4 256 x5 x6`, and row 7 (`t = ([0,1,2,6,8,9], 3)`) reduces to `Triple x6 x8 x9`. -/
theorem gainLimit_base_iff {x5 x6 x7 x8 x9 : ℕ}
    (h5 : 256 < x5) (h6 : x5 < x6) (h7 : x6 < x7) (h8 : x7 < x8) (h9 : x8 < x9) :
    Admitted BOGainLimit.gainLimit [0, 1, 2, 4, 256, x5, x6, x7, x8, x9] ↔
      Quad 4 256 x5 x6 ∧ StrideTwo 4 256 x5 x6 x7 ∧ Quad x5 x6 x7 x8 ∧ Triple x6 x8 x9 := by
  constructor
  · intro h
    let N := x9 + 1
    have b : x9 < N := Nat.lt_succ_self _
    have hr := h.rows
    rw [gain_rows] at hr
    have hq_row : (witness [4, 256, x5, x6] 1).isSome = true := hr ([3, 4, 5, 6], 1) (by simp)
    have hr_row : (witness [4, 256, x5, x6, x7] 2).isSome = true := hr ([3, 4, 5, 6, 7], 2) (by simp)
    have hs_row : (witness [x5, x6, x7, x8] 1).isSome = true := hr ([5, 6, 7, 8], 1) (by simp)
    have ht_row : (witness [0, 1, 2, x6, x8, x9] 3).isSome = true := hr ([0, 1, 2, 6, 8, 9], 3) (by simp)
    obtain ⟨q, ⟨_, sq⟩, rq⟩ := (witness_at (N := N) (by simp; omega) 1).mp hq_row
    obtain ⟨r, ⟨_, sr⟩, rr⟩ := (witness_at (N := N) (by simp; omega) 2).mp hr_row
    obtain ⟨s, ⟨_, ss⟩, rs⟩ := (witness_at (N := N) (by simp; omega) 1).mp hs_row
    refine ⟨⟨N, q, by omega, sq, rq 0 (by simp), rq 1 (by simp), rq 2 (by simp)⟩,
      ⟨N, r, by omega, sr, rr 0 (by simp), rr 1 (by simp), rr 2 (by simp)⟩,
      ⟨N, s, by omega, ss, rs 0 (by simp), rs 1 (by simp), rs 2 (by simp)⟩,
      (row_link_iff_triple (by omega) (by omega) h9).mp ht_row⟩
  · rintro ⟨⟨Nq, q, hqN, sq, q0, q1, q2⟩, ⟨Nr, r, hrN, sr, r0, r1, r2⟩,
      ⟨Ns, s, hsN, ss, s0, s1, s2⟩, ht⟩
    have hvalid : Valid BOGainLimit.gainLimit := by
      rw [gain_limit_shape]; exact BOPath.Above.Product.factor_block.root.valid
    have hstem : Admitted stem [0, 1, 2, 4, 256] := RoadStem256.stem_least.1
    refine ⟨hvalid, by rw [gain_rows]; rfl, by simp; omega, ?_⟩
    intro row m
    rw [gain_rows] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstem.rows ([0, 1, 2], 1) (by decide)
    · exact hstem.rows ([0, 1, 2, 3], 1) (by decide)
    · exact hstem.rows ([0, 1, 2, 3, 4], 2) (by decide)
    · -- Row 3 (`p = ([0,1,2,3,4,5], 3)`): derived unconditionally from `Quad 4 256 x5 x6`!
      have ht4 : Triple 4 256 x5 :=
        (triple_iff (N := Nq) (by omega) (by omega) (by omega)).mpr ⟨q, sq, q0, q1⟩
      exact (row_link_iff_triple (by simp [RealizeTapeRecognition.read]) (by simp [RealizeTapeRecognition.read]) h5).mpr ht4
    · -- Row 4 (`q`)
      have hmap : List.map (RealizeTapeRecognition.read [0, 1, 2, 4, 256, x5, x6, x7, x8, x9]) [3, 4, 5, 6] = [4, 256, x5, x6] := rfl
      show (witness (List.map (RealizeTapeRecognition.read [0, 1, 2, 4, 256, x5, x6, x7, x8, x9]) [3, 4, 5, 6]) 1).isSome = true
      rw [hmap]
      refine (witness_at (N := Nq) (by simp; omega) 1).mpr ⟨q, ⟨by simp, sq⟩, ?_⟩
      intro i hi; simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact q0
      · exact q1
      · exact q2
    · -- Row 5 (`r`)
      have hmap : List.map (RealizeTapeRecognition.read [0, 1, 2, 4, 256, x5, x6, x7, x8, x9]) [3, 4, 5, 6, 7] = [4, 256, x5, x6, x7] := rfl
      show (witness (List.map (RealizeTapeRecognition.read [0, 1, 2, 4, 256, x5, x6, x7, x8, x9]) [3, 4, 5, 6, 7]) 2).isSome = true
      rw [hmap]
      refine (witness_at (N := Nr) (by simp; omega) 2).mpr ⟨r, ⟨by simp, sr⟩, ?_⟩
      intro i hi; simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact r0
      · exact r1
      · exact r2
    · -- Row 6 (`s`)
      have hmap : List.map (RealizeTapeRecognition.read [0, 1, 2, 4, 256, x5, x6, x7, x8, x9]) [5, 6, 7, 8] = [x5, x6, x7, x8] := rfl
      show (witness (List.map (RealizeTapeRecognition.read [0, 1, 2, 4, 256, x5, x6, x7, x8, x9]) [5, 6, 7, 8]) 1).isSome = true
      rw [hmap]
      refine (witness_at (N := Ns) (by simp; omega) 1).mpr ⟨s, ⟨by simp, ss⟩, ?_⟩
      intro i hi; simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact s0
      · exact s1
      · exact s2
    · -- Row 7 (`t`)
      exact (row_link_iff_triple (by simp [RealizeTapeRecognition.read]; omega) (by simp [RealizeTapeRecognition.read]; omega) h9).mpr ht

private theorem C2_strictMono : StrictMono C2 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  show C2 n < C2 n + 2 ^ (C2 n)
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

private theorem tower_strictMono : StrictMono tower := by
  intro a b hab
  show 2 ^ (2 ^ a) < 2 ^ (2 ^ b)
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) hab)

theorem floorChart_eq :
    floorChart = [0, 1, 2, 4, 256, tower (C2 4), tower (C2 8), tower (C2 16), tower (C2 32), tower (C2 128)] := by
  unfold floorChart
  have h0 : tower (C2 0) = 2 := by decide
  have h1 : tower (C2 (2 ^ 0)) = 4 := by decide
  have h2 : tower (C2 (2 ^ 1)) = 256 := by decide
  rw [h0, h1, h2]
  rfl

/-- Unconditional exact admissibility equivalence for `floorChart` (no `Triple 2 4 256` hypothesis needed). -/
theorem floorChart_admitted_iff :
    Admitted BOGainLimit.gainLimit floorChart ↔
      U12_floor ∧ U3a_floor ∧ U3b_floor ∧ U4_floor := by
  rw [floorChart_eq]
  have h256 : 256 = tower (C2 2) := by decide
  have h5 : 256 < tower (C2 4) := by rw [h256]; exact tower_strictMono (C2_strictMono (by decide))
  have h6 : tower (C2 4) < tower (C2 8) := tower_strictMono (C2_strictMono (by decide))
  have h7 : tower (C2 8) < tower (C2 16) := tower_strictMono (C2_strictMono (by decide))
  have h8 : tower (C2 16) < tower (C2 32) := tower_strictMono (C2_strictMono (by decide))
  have h9 : tower (C2 32) < tower (C2 128) := tower_strictMono (C2_strictMono (by decide))
  exact gainLimit_base_iff h5 h6 h7 h8 h9

/-- Unconditional exact leastness equivalence for `floorChart`. -/
theorem floorChart_least_iff :
    Least BOGainLimit.gainLimit floorChart ↔
      U12_floor ∧ U3a_floor ∧ U3b_floor ∧ U4_floor :=
  ⟨fun l => floorChart_admitted_iff.mp l.1,
   fun h => gain_least_of_admitted (floorChart_admitted_iff.mpr h)⟩

/-- Unconditional lower bound on every triple `4 ↦ 256 ↦ t` (combining `RoadStem256.triple_two_four`
and `RoadMixedMinima.four_far`). -/
theorem four_far_256 {t : ℕ} (h : Triple 4 256 t) : 2 ^ (2 ^ 2059) ≤ t :=
  four_far RoadStem256.triple_two_four h

/-- Row 4 (`q`) and row 5 (`r`) together already imply `Triple x5 x6 x7` (the first triple of row 6 `s`). -/
theorem strideTwo_implies_triple {x5 x6 x7 : ℕ}
    (h5 : 256 < x5) (h6 : x5 < x6) (h7 : x6 < x7)
    (hq : Quad 4 256 x5 x6) (hr : StrideTwo 4 256 x5 x6 x7) :
    Triple x5 x6 x7 := by
  obtain ⟨Nq, q, hqN, sq, q0, q1, _⟩ := hq
  obtain ⟨Nr, r, hrN, sr, r0, r1, r2⟩ := hr
  let N := max Nq Nr
  have hqle : Nq ≤ N := le_max_left _ _
  have hrle : Nr ≤ N := le_max_right _ _
  have sq' : sigN N q = 4 := by have := sigN_project hqle q; rw [sq] at this; omega
  have q0' : actN N q 4 = 256 := by have := actN_project hqle q 4; rw [q0] at this; omega
  have q1' : actN N q 256 = x5 := by have := actN_project hqle q 256; rw [q1] at this; omega
  have r0' : actN N r 4 = x5 := by have := actN_project hrle r 4; rw [r0] at this; omega
  have r1' : actN N r 256 = x6 := by have := actN_project hrle r 256; rw [r1] at this; omega
  have r2' : actN N r x5 = x7 := by have := actN_project hrle r x5; rw [r2] at this; omega
  have gs : sigN N (.dot r q) = x5 := by rw [sigN_app, sq', r0']
  have g0 : actN N (.dot r q) x5 = x6 := by
    have i := actN_app N r q 4; rwa [r0', q0', r1'] at i
  have g1 : actN N (.dot r q) x6 = x7 := by
    have i := actN_app N r q 256; rwa [r1', q1', r2'] at i
  exact (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨.dot r q, gs, g0, g1⟩

/-- Any single-word orbit starting `2 ↦ 4 ↦ 256` has its fifth point `v(v(256))` at or above
the fourth generator iterate `orbit N .gen 4` (formalizing why orbit charts cannot lower `x6`
below the generator orbit). -/
theorem orbit_chart_ge_gen4 {N : ℕ} {v : LTerm}
    (sv : sigN N v = 2) (v0 : actN N v 2 = 4) (v1 : actN N v 4 = 256)
    (hN : RealizeFiniteOrbits.orbit N .gen 4 ≤ N) :
    RealizeFiniteOrbits.orbit N .gen 4 ≤ actN N v (actN N v 256) := by
  obtain ⟨W, hp⟩ := orbit_pull N v
  have p4 := hp 4
  have horb : RealizeFiniteOrbits.orbit N v 4 = actN N v (actN N v 256) := by
    simp only [RealizeFiniteOrbits.orbit, sv, v0, v1]
  rw [horb] at p4
  rw [p4]
  exact RealizeFiniteObservers.ge W hN

end LogicUnity.CrossRepo.GeminiMixedMinimaResidual2

#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.ChainAt.push
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.ChainAt.toChain
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linkedFloor_factorRows
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_head_eq
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.stepList_strict
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_chainAt
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_columns
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_floor
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_least_of_admitted
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.stepList_five
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.linked_fifth_lower
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.mixed_floor
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.mixed_fifth_lower
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.parsed_floor
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.row_link_iff_triple
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.gainLimit_base_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.floorChart_admitted_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.floorChart_least_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.four_far_256
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.strideTwo_implies_triple
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaResidual2.orbit_chart_ge_gen4
