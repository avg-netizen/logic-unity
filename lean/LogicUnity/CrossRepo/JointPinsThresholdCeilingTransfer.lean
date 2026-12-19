import LogicUnity.CrossRepo.JointPinsLaneThresholds
import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
import LogicUnity.CrossRepo.JointPinsParamClosureEquiv
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Exact Row-Ceiling Transfer Under `E 1`, Arbitrary-Width Row-Length Upper Pinning, and Single-Pair Width-1 Threshold Calculus

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All results are unconditional in ZFC (any well-order `Ω`, no normal measure or large-cardinal
hypothesis). This file does **not** settle `S_E = C_E` or rule out all successor candidates for
`p*`; it establishes four structural ZFC laws connecting width-1 parameter thresholds, arbitrary-width
row ceilings, and single-pair two-sided pinning:

1. **Exact row-ceiling transfer under `E 1` (`E_ceiling_iff_of_E1`, `reach_iff_of_E1`,
   `row_unbounded_of_fixedParam`):**
   If `E 1 (cons q (fun _ => a)) (cons q (fun _ => b))` holds, then for EVERY width `n : ℕ` and
   every row `x, y` with `x n ≤ q` and `∀ i < n, y i ≤ q`:
     `E n x (Function.update y n a) ↔ E n x (Function.update y n b)`.
   In particular, `Reach r a ↔ Reach r b` for all `r ≤ q`; under `FixedParam a q`, any such row
   with roof `a` has roof `b` for EVERY `b ≥ a`. At `(S_E, C_E)` when `S_E < C_E`, every
   `≤ q`-supported row (`q < p*`) has roof `S_E` iff it has roof `b` for any (all) `b ≥ S_E`.

2. **Single-pair two-sided pinning (`LowerPinIn`, `UpperPinIn`, `E1_of_twoSidedPinIn`) and
   arbitrary-width row-length upper pinning (`upperPinIn_of_rowLength_anyWidth`,
   `upperPin_of_rowLength_anyWidth`):**
   - `E1_of_twoSidedPinIn` localizes `JointPinsLaneTwoSidedPin.fixedParam_of_twoSidedPin` from
     `FixedParam` (all roofs `b ≥ a`, requiring `NoMaxOrder`) to ANY single pair `a ≤ b` (no
     `NoMaxOrder` needed), provided the lower- and upper-pin witnesses lie strictly below `b`.
   - `upperPinIn_of_rowLength_anyWidth` generalizes `JointPinsLaneTwoSidedPin.upperPin_of_rowLength`
     (which was restricted to width `n = 1`) to **arbitrary width `n : ℕ`**: if `E n x y` has
     `x n < p`, `∀ i < n, y i < p`, `y n = p`, and no `c ∈ (p, a)` satisfies
     `E n x (Function.update y n c)`, then `UpperPinIn b a p` holds for every `b > p` (and
     `UpperPin p` holds when no `c > p` satisfies it).
   - At `S_E` when `S_E < C_E`: if `p*` is lower-pinned below `S_E` (e.g. a successor `q ⋖ p*` or
     `PinnedBelow p*`), then `p*` is NOT the greatest roof `< S_E` of any `< p*`-supported `E n`-row
     of ANY width `n`.

3. **General single-pair width-1 threshold calculus (`HasFailParam`, `w1Thresh`):**
   For any pair `a ≤ b` with `HasFailParam a b := ∃ p < a, ¬ E 1 (p, a) (p, b)`, let `w1Thresh h`
   be the least failing parameter below `a`. We prove:
   - exact initial-segment characterization (`E1_iff_lt_w1Thresh`);
   - left monotonicity (`w1Thresh_mono_left`: `a ≤ a' ≤ b → w1Thresh (a, b) ≤ w1Thresh (a', b)`);
   - right antitonicity (`w1Thresh_anti_right`: `a ≤ b ≤ b' → w1Thresh (a, b') ≤ w1Thresh (a, b)`);
   - composition lower bound (`min_w1Thresh_le_comp`: `min (w1Thresh (a, b)) (w1Thresh (b, c)) ≤ w1Thresh (a, c)`);
   - reach transfer (`reach_le_w1Thresh`, `reach_iff_of_lt_w1Thresh`, `w1Thresh_eq_of_reach_succ`);
   - exact instantiations at `(ε₀ + 1, ε₀ + 2)` (`w1Thresh = ε₀`) and at `(S_E, C_E)` (`w1Thresh = leastFailParam`);
   - general successor row-length exclusion (`w1Thresh_not_twoSidedPinIn`,
     `w1Thresh_not_rowLength_anyWidth_of_covBy`).

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`):**
   Concrete `R1Calculator.endpoint` and `R1Calculator.intervalCheck` checks below `ε₀`.
-/

namespace LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsLaneThresholds
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: Exact Row-Ceiling Transfer Under `E 1` -/

section CeilingTransfer

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Lowering the roof of any `E n`-row from `y n` to `a` preserves `E n`, provided `x n ≤ a ≤ y n`
and `y i < a` for all `i < n`. -/
theorem E_lower_roof {n : ℕ} {x y : ℕ → Ω} {a : Ω}
    (hE : E n x y) (hxa : x n ≤ a) (hay : a ≤ y n) (hgap : ∀ i < n, y i < a) :
    E n x (Function.update y n a) := by
  have hw := hE.weaken (e := x n) (c := a) le_rfl hxa hay hgap (Or.inr rfl)
  refine hw.congr (fun i hi => ?_) (fun _ _ => rfl)
  rcases hi.eq_or_lt with rfl | hlt
  · simp [Function.update]
  · simp [Function.update, hlt.ne]

/-- **Forward row-ceiling transfer under `E 1`:**
If `E 1 (q, a) (q, b)` holds, then any `E n`-row with roof `a` whose remaining coordinates lie
`≤ q` (i.e. `x n ≤ q` and `∀ i < n, y i ≤ q`) also holds with roof `b`. -/
theorem E_ceiling_forward_of_E1 {n : ℕ} {q a b : Ω} {x y : ℕ → Ω}
    (hE1 : E 1 (cons q (fun _ => a)) (cons q (fun _ => b)))
    (hxn : x n ≤ q) (hy : ∀ i < n, y i ≤ q)
    (hEa : E n x (Function.update y n a)) :
    E n x (Function.update y n b) := by
  classical
  have hqa : q < a := by simpa [cons] using hE1.shape.left 0 1 Nat.zero_lt_one le_rfl
  have hab : a ≤ b := by simpa [cons] using hE1.shape.le 1 le_rfl
  have hqb : q < b := hqa.trans_le hab
  have hxa : x n < a := hxn.trans_lt hqa
  have hyb : ∀ i < n, y i < b := fun i hi => (hy i hi).trans_lt hqb
  refine unfold_E.mpr ⟨⟨hEa.shape.left, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hjn
    rcases hjn.eq_or_lt with rfl | hlt
    · rw [Function.update_self, Function.update_of_ne hij.ne]
      exact hyb i hij
    · rw [Function.update_of_ne (by omega : i ≠ n), Function.update_of_ne hlt.ne]
      simpa [Function.update_of_ne (by omega : i ≠ n), Function.update_of_ne hlt.ne] using
        hEa.shape.right i j hij hjn
  · intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [Function.update_self]
      exact (hxa.trans_le hab).le
    · rw [Function.update_of_ne hlt.ne]
      simpa [Function.update_of_ne hlt.ne] using hEa.shape.le i hi
  · rw [Function.update_self] at low
    -- Enlarge `F` with `q` and all `y i` (`i < n`) so `g` pins `q` and fixes `< q`.
    let Yset : Finset Ω := (Finset.range n).image y
    let F' : Finset Ω := insert q (F ∪ Yset)
    have hFF' : F ⊆ F' := fun p hp => Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
    have hqF' : q ∈ F' := Finset.mem_insert_self _ _
    have hF'low : ∀ p ∈ F', p < cons q (fun _ => b) 1 := by
      intro p hp
      simp only [cons]
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hqb
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact low p hp
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
          exact hyb i (Finset.mem_range.mp hi)
    obtain ⟨g, rg⟩ := hE1.respond F' hF'low
    have hg_fix_le : ∀ p ∈ F', p ≤ q → g p = p := by
      intro p hp hpq
      rcases hpq.eq_or_lt with rfl | hlt
      · simpa [cons] using rg.pin 0 (Nat.zero_le _) (by simpa [cons] using hp)
      · exact rg.fix p hp (by simpa [cons] using hlt)
    have himg_low : ∀ r ∈ F.image g, r < Function.update y n a n := by
      intro r hr
      rw [Function.update_self]
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      simpa [cons] using rg.bound p (hFF' hp)
    obtain ⟨h, rh⟩ := hEa.respond (F.image g) himg_low
    have him : ∀ p ∈ F, g p ∈ F.image g := fun p hp => Finset.mem_image_of_mem g hp
    refine ⟨h ∘ g, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp r hr hpr
      exact rh.mono _ (him p hp) _ (him r hr) (rg.mono p (hFF' hp) r (hFF' hr) hpr)
    · intro p hp hpx0
      have hpq : p ≤ q := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact hpx0.le.trans hxn
        · exact (hpx0.trans (hEa.shape.left 0 n hn le_rfl)).le.trans hxn
      have hgp : g p = p := hg_fix_le p (hFF' hp) hpq
      have hhp := rh.fix (g p) (him p hp) (by rwa [hgp])
      simpa only [Function.comp_apply, hgp] using hhp
    · intro i hi hyi
      rcases hi.eq_or_lt with rfl | hlt
      · rw [Function.update_self] at hyi
        exact absurd (low _ hyi) (lt_irrefl _)
      · rw [Function.update_of_ne hlt.ne] at hyi
        have hgyi : g (y i) = y i := hg_fix_le (y i) (hFF' hyi) (hy i hlt)
        have hmem_img : Function.update y n a i ∈ F.image g := by
          rw [Function.update_of_ne hlt.ne, ← hgyi]
          exact him _ hyi
        have hpin := rh.pin i hi hmem_img
        rw [Function.update_of_ne hlt.ne] at hpin
        simpa only [Function.comp_apply, Function.update_of_ne hlt.ne, hgyi] using hpin
    · intro p hp
      exact rh.bound _ (him p hp)
    · intro m u v hEuv inF
      have h1 := rg.keep m u v hEuv fun i hi => ⟨hFF' (inF i hi).1, hFF' (inF i hi).2⟩
      exact rh.keep m (g ∘ u) (g ∘ v) h1 fun i hi => ⟨him _ (inF i hi).1, him _ (inF i hi).2⟩

/-- **Exact row-ceiling transfer equivalence under `E 1`:**
Under `E 1 (q, a) (q, b)`, for every width `n : ℕ` and every row `(x, y)` with `x n ≤ q` and
`∀ i < n, y i ≤ q`, the row holds with roof `a` iff it holds with roof `b`. -/
theorem E_ceiling_iff_of_E1 {n : ℕ} {q a b : Ω} {x y : ℕ → Ω}
    (hE1 : E 1 (cons q (fun _ => a)) (cons q (fun _ => b)))
    (hxn : x n ≤ q) (hy : ∀ i < n, y i ≤ q) :
    E n x (Function.update y n a) ↔ E n x (Function.update y n b) := by
  have hqa : q < a := by simpa [cons] using hE1.shape.left 0 1 Nat.zero_lt_one le_rfl
  have hab : a ≤ b := by simpa [cons] using hE1.shape.le 1 le_rfl
  constructor
  · exact E_ceiling_forward_of_E1 hE1 hxn hy
  · intro hEb
    have hlow := E_lower_roof hEb (hxn.trans hqa.le)
      (by simpa [Function.update] using hab)
      (fun i hi => by
        rw [Function.update_of_ne hi.ne]
        exact (hy i hi).trans_lt hqa)
    refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
    rcases hi.eq_or_lt with rfl | hlt
    · simp [Function.update]
    · simp [Function.update, hlt.ne]

/-- **Width-0 specialization (`Reach`):** if `E 1 (q, a) (q, b)` and `r ≤ q`, then
`Reach r a ↔ Reach r b`. -/
theorem reach_iff_of_E1 {q a b r : Ω}
    (hE1 : E 1 (cons q (fun _ => a)) (cons q (fun _ => b))) (hrq : r ≤ q) :
    Reach r a ↔ Reach r b := by
  have hiff := E_ceiling_iff_of_E1 (n := 0) (x := fun _ => r) (y := fun _ => r)
    hE1 hrq (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hL : E 0 (fun _ => r) (Function.update (fun _ => r) 0 a) ↔ Reach r a := by
    constructor <;> intro h <;> exact h.congr (fun _ _ => rfl) (fun i hi => by
      obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [Function.update])
  have hR : E 0 (fun _ => r) (Function.update (fun _ => r) 0 b) ↔ Reach r b := by
    constructor <;> intro h <;> exact h.congr (fun _ _ => rfl) (fun i hi => by
      obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [Function.update])
  exact hL.symm.trans (hiff.trans hR)

/-- Under `FixedParam a q`, every `≤ q`-supported row has roof `a` iff it has roof `b`
for any `b ≥ a`. -/
theorem E_ceiling_iff_of_fixedParam {n : ℕ} {q a b : Ω} {x y : ℕ → Ω}
    (hfp : FixedParam a q) (hab : a ≤ b) (hxn : x n ≤ q) (hy : ∀ i < n, y i ≤ q) :
    E n x (Function.update y n a) ↔ E n x (Function.update y n b) :=
  E_ceiling_iff_of_E1 (hfp b hab) hxn hy

/-- Any `≤ q`-supported row that reaches roof `a` with `FixedParam a q` has unbounded roof
above `a`. -/
theorem row_unbounded_of_fixedParam {n : ℕ} {q a : Ω} {x y : ℕ → Ω}
    (hfp : FixedParam a q) (hxn : x n ≤ q) (hy : ∀ i < n, y i ≤ q)
    (hEa : E n x (Function.update y n a)) :
    ∀ b, a ≤ b → E n x (Function.update y n b) :=
  fun _ hab => (E_ceiling_iff_of_fixedParam hfp hab hxn hy).mp hEa

/-- At `S_E` when `S_E < C_E`, every `≤ q`-supported row (`q < p*`) has roof `S_E` iff it has
roof `b` for any `b ≥ S_E`. -/
theorem E_ceiling_stageOne_iff_above_of_lt_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {n : ℕ} {q b : Ω} {x y : ℕ → Ω}
    (hq : q < leastFailParam hreg hgap) (hb : (iterCore hreg 1).1 ≤ b)
    (hxn : x n ≤ q) (hy : ∀ i < n, y i ≤ q) :
    E n x (Function.update y n (iterCore hreg 1).1) ↔ E n x (Function.update y n b) :=
  E_ceiling_iff_of_fixedParam (fixedParam_of_lt_leastFailParam hreg hgap hq) hb hxn hy

end CeilingTransfer

/-! ## Part 2: Single-Pair Two-Sided Pinning and Arbitrary-Width Row-Length Upper Pinning -/

section SinglePairTwoSidedPin

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Single-pair lower pin: `p` is attained by a realization `v` strictly below `b` of a demand
over parameters `< p`, and `p` is the least value of coordinate `i` among realizations `< a`. -/
def LowerPinIn (b a p : Ω) : Prop :=
  ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
    (∃ v, RealizesParam Q v ∧ v i = p ∧ ∀ j, v j < b) ∧
      ∀ w, RealizesParam Q w → (∀ j, w j < a) → p ≤ w i

/-- Single-pair upper pin: `p` is attained by a realization `v` strictly below `b` of a demand
over parameters `< p`, and `p` is the greatest value of coordinate `i` among realizations `< a`. -/
def UpperPinIn (b a p : Ω) : Prop :=
  ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
    (∃ v, RealizesParam Q v ∧ v i = p ∧ ∀ j, v j < b) ∧
      ∀ w, RealizesParam Q w → (∀ j, w j < a) → w i ≤ p

theorem LowerPinIn.toLowerPinBelow {b a p : Ω} (h : LowerPinIn b a p) : LowerPinBelow a p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, _⟩, hmin⟩ := h
  exact ⟨k, Q, i, ⟨v, hv, hvi⟩, hmin⟩

theorem UpperPinIn.toUpperPinBelow {b a p : Ω} (h : UpperPinIn b a p) : UpperPinBelow a p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, _⟩, hmax⟩ := h
  exact ⟨k, Q, i, ⟨v, hv, hvi⟩, hmax⟩

theorem LowerPinIn.mono_witness {b b' a p : Ω} (hbb' : b ≤ b') (h : LowerPinIn b a p) :
    LowerPinIn b' a p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, hvb⟩, hmin⟩ := h
  exact ⟨k, Q, i, ⟨v, hv, hvi, fun j => (hvb j).trans_le hbb'⟩, hmin⟩

theorem UpperPinIn.mono_witness {b b' a p : Ω} (hbb' : b ≤ b') (h : UpperPinIn b a p) :
    UpperPinIn b' a p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, hvb⟩, hmax⟩ := h
  exact ⟨k, Q, i, ⟨v, hv, hvi, fun j => (hvb j).trans_le hbb'⟩, hmax⟩

/-- **Single-pair two-sided pinning law (no `NoMaxOrder`, no `FixedParam`):**
For ANY single pair `a ≤ b` and `p < a` with `∃ q₀, q₀ < p`, if `E 1 (q, a) (q, b)` holds for
all `q < p` and `p` is both a `LowerPinIn b a p` and an `UpperPinIn b a p`, then
`E 1 (p, a) (p, b)` holds. -/
theorem E1_of_twoSidedPinIn {a b p : Ω} (hab : a ≤ b) (hpa : p < a) (hq₀ : ∃ q₀, q₀ < p)
    (hbelow : ∀ q < p, E 1 (cons q (fun _ => a)) (cons q (fun _ => b)))
    (hlow : LowerPinIn b a p) (hup : UpperPinIn b a p) :
    E 1 (cons p (fun _ => a)) (cons p (fun _ => b)) := by
  classical
  obtain ⟨q₀, hq₀p⟩ := hq₀
  obtain ⟨kL, QL, iL, ⟨vL, hvL, hvLi, hvLb⟩, hLmin⟩ := hlow
  obtain ⟨kU, QU, iU, ⟨vU, hvU, hvUi, hvUb⟩, hUmax⟩ := hup
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hpa
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hpa.trans_le hab
  · intro i hi
    rcases i with _ | i
    · exact le_rfl
    · exact hab
  let G : Finset Ω :=
    insert q₀ (insert p (F ∪ (Finset.univ.image vL ∪ Finset.univ.image vU)))
  have hFG : F ⊆ G := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hpG : p ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq₀G : q₀ ∈ G := Finset.mem_insert_self _ _
  have hvLG (j : Fin (kL + 1)) : vL j ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem vL (Finset.mem_univ j)))))
  have hvUG (j : Fin (kU + 1)) : vU j ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem vU (Finset.mem_univ j)))))
  have hGb : ∀ x ∈ G, x < b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hq₀p.trans hpa).trans_le hab
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpa.trans_le hab
      · rcases Finset.mem_union.mp hx with hx | hx
        · simpa [cons] using low x hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            exact hvLb j
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            exact hvUb j
  let Low : Finset Ω := G.filter (· < p)
  have hLowne : Low.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀G, hq₀p⟩⟩
  let q : Ω := Low.max' hLowne
  have hqLow : q ∈ Low := Low.max'_mem hLowne
  have hqp : q < p := (Finset.mem_filter.mp hqLow).2
  have hle_q : ∀ x ∈ G, x < p → x ≤ q := fun x hx hxp =>
    Low.le_max' x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
  obtain ⟨h, rh⟩ := (hbelow q hqp).respond G (by simpa [cons] using hGb)
  have hfixLow : ∀ x ∈ G, x < p → h x = x := by
    intro x hx hxp
    rcases (hle_q x hx hxp).lt_or_eq with hlt | rfl
    · exact rh.fix x hx (by simpa [cons] using hlt)
    · simpa [cons] using rh.pin 0 (Nat.zero_le _) (by simpa [cons] using hx)
  have hbound : ∀ x ∈ G, h x < a := fun x hx => by simpa [cons] using rh.bound x hx
  have hpL : p ≤ h p := by
    have hreal := realizesParam_map hvL hvLG rh.mono rh.keep hfixLow
    have := hLmin (h ∘ vL) hreal (fun j => hbound _ (hvLG j))
    simpa [Function.comp_apply, hvLi] using this
  have hpU : h p ≤ p := by
    have hreal := realizesParam_map hvU hvUG rh.mono rh.keep hfixLow
    have := hUmax (h ∘ vU) hreal (fun j => hbound _ (hvUG j))
    simpa [Function.comp_apply, hvUi] using this
  have hpp : h p = p := le_antisymm hpU hpL
  refine ⟨h, fun x hx y hy hxy => rh.mono x (hFG hx) y (hFG hy) hxy, ?_, ?_, ?_, ?_⟩
  · intro x hx hxp
    exact hfixLow x (hFG hx) (by simpa [cons] using hxp)
  · intro i hi hyF
    rcases i with _ | i
    · simpa [cons] using hpp
    · have : b ∈ F := by simpa [cons] using hyF
      exact absurd (by simpa [cons] using low b this) (lt_irrefl b)
  · intro x hx
    simpa [cons] using hbound x (hFG hx)
  · exact fun m u w hE inF =>
      rh.keep m u w hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩

/-- A successor `q ⋖ p` with `p < b` is a `LowerPinIn b a p` for every `a`. -/
theorem lowerPinIn_of_covBy {q p a b : Ω} (hqp : q ⋖ p) (hpb : p < b) :
    LowerPinIn b a p := by
  refine ⟨1, succDemand ⟨q, hqp.lt⟩, 1, ⟨![q, p], ⟨⟨?_, by simp [succDemand]⟩, ?_⟩, rfl, ?_⟩,
    fun w hw _ => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hqp.lt
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro j r hj
    fin_cases j
    · simp only [succDemand, Fin.zero_eta, if_true, Option.some.injEq] at hj
      subst hj; rfl
    · simp [succDemand] at hj
  · intro j
    fin_cases j
    · exact hqp.lt.trans hpb
    · exact hpb
  · have h0 : w 0 = q := hw.2 0 ⟨q, hqp.lt⟩ (by simp [succDemand])
    have h01 : w 0 < w 1 := hw.1.1 (show (0 : Fin 2) < 1 by decide)
    rw [h0] at h01
    exact not_lt.mp (hqp.2 h01)

/-- Internal factored construction: any `< p`-supported `E n`-row with roof `p` induces a
`ParamDemand p (k + 1)` with a realization `v` bounded by `≤ p` (`v i = p`) such that every
realization `w` yields `E n x (Function.update y n (w i))`. -/
theorem exists_rowLength_paramDemand {n : ℕ} {x y : ℕ → Ω} {p : Ω}
    (hxn : x n < p) (hy : ∀ i < n, y i < p) (hyn : y n = p) (hE : E n x y) :
    ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i : Fin (k + 1)),
      (∃ v, RealizesParam Q v ∧ v i = p ∧ ∀ j, v j ≤ p) ∧
      ∀ w, RealizesParam Q w → E n x (Function.update y n (w i)) := by
  classical
  let S : Finset Ω := ((Finset.range (n + 1)).image x) ∪ ((Finset.range n).image y)
  have hS_lt : ∀ z ∈ S, z < p := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases hi'.eq_or_lt with rfl | hlt
      · exact hxn
      · exact (hE.shape.left i n hlt le_rfl).trans hxn
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact hy i (Finset.mem_range.mp hi)
  have hx_mem : ∀ i ≤ n, x i ∈ S := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  have hy_mem : ∀ i < n, y i ∈ S := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hn_lt_card : n < S.card := by
    have hsub : (Finset.range (n + 1)).image x ⊆ S := Finset.subset_union_left
    have hinj : Set.InjOn x ↑(Finset.range (n + 1)) := by
      intro i hi j hj hij
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (ne_of_lt (hE.shape.left i j hlt hj'))
      · rfl
      · exact absurd hij.symm (ne_of_lt (hE.shape.left j i hgt hi'))
    have hcard : ((Finset.range (n + 1)).image x).card = n + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have := Finset.card_le_card hsub
    omega
  set s : ℕ := S.card
  let emb : Fin s ↪o Ω := S.orderEmbOfFin rfl
  have hemb_mem : ∀ j : Fin s, emb j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  have hemb_surj : ∀ z ∈ S, ∃ j : Fin s, emb j = z := by
    intro z hz
    have hrange : Set.range emb = (S : Set Ω) := S.range_orderEmbOfFin rfl
    have hz' : z ∈ (S : Set Ω) := hz
    rwa [← hrange] at hz'
  let idxX : Fin (n + 1) → Fin (s + 1) := fun i =>
    (Classical.choose (hemb_surj (x i.1) (hx_mem i.1 (Nat.le_of_lt_succ i.2)))).castSucc
  let idxY : Fin (n + 1) → Fin (s + 1) := fun i =>
    if hi : i.1 < n then
      (Classical.choose (hemb_surj (y i.1) (hy_mem i.1 hi))).castSucc
    else
      Fin.last s
  let req : RowReq (s + 1) := ⟨⟨n, Nat.lt_succ_of_lt hn_lt_card⟩, (idxX, idxY)⟩
  let Q : ParamDemand p (s + 1) :=
    (fun j => if h : j.1 < s then some ⟨emb ⟨j.1, h⟩, hS_lt _ (hemb_mem ⟨j.1, h⟩)⟩ else none,
      {req})
  let v : Fin (s + 1) → Ω := fun j =>
    if h : j.1 < s then emb ⟨j.1, h⟩ else p
  have hv_castSucc : ∀ j : Fin s, v j.castSucc = emb j := fun j => by
    simp [v, j.2]
  have hv_last : v (Fin.last s) = p := by
    simp [v]
  have hv_idxX : ∀ i : Fin (n + 1), v (idxX i) = x i.1 := fun i => by
    simp only [idxX, hv_castSucc]
    exact Classical.choose_spec (hemb_surj (x i.1) (hx_mem i.1 (Nat.le_of_lt_succ i.2)))
  have hv_idxY_lt : ∀ (i : Fin (n + 1)), i.1 < n → v (idxY i) = y i.1 := fun i hi => by
    simp only [idxY, dif_pos hi, hv_castSucc]
    exact Classical.choose_spec (hemb_surj (y i.1) (hy_mem i.1 hi))
  have hv_idxY_last : ∀ (i : Fin (n + 1)), i.1 = n → v (idxY i) = p := fun i hi => by
    simp only [idxY, dif_neg (by omega : ¬ i.1 < n), hv_last]
  refine ⟨s, Q, Fin.last s, ⟨v, ⟨⟨?_, ?_⟩, ?_⟩, hv_last, ?_⟩, fun w hw => ?_⟩
  · intro i j hij
    by_cases hj : j.1 < s
    · have hi : i.1 < s := lt_trans hij hj
      simp only [v, dif_pos hi, dif_pos hj]
      exact emb.strictMono hij
    · have hi : i.1 < s := by omega
      simp only [v, dif_pos hi, dif_neg hj]
      exact hS_lt _ (hemb_mem ⟨i.1, hi⟩)
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      simp only [req, padIdx, dif_pos hi']
      exact (hv_idxX ⟨i, hi'⟩).symm
    · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      simp only [req, padIdx, dif_pos hi']
      rcases hi.eq_or_lt with rfl | hlt
      · rw [hv_idxY_last ⟨i, hi'⟩ rfl, hyn]
      · exact (hv_idxY_lt ⟨i, hi'⟩ hlt).symm
  · intro j r hj
    by_cases hjs : j.1 < s
    · simp only [Q, dif_pos hjs, Option.some.injEq] at hj
      subst hj
      simp [v, dif_pos hjs]
    · simp [Q, dif_neg hjs] at hj
  · intro j
    by_cases hjs : j.1 < s
    · simp only [v, dif_pos hjs]
      exact (hS_lt _ (hemb_mem ⟨j.1, hjs⟩)).le
    · simp only [v, dif_neg hjs]
      exact le_rfl
  · have hw_eq : ∀ j : Fin s, w j.castSucc = emb j := fun j =>
      hw.2 j.castSucc ⟨emb j, hS_lt _ (hemb_mem j)⟩ (by simp [Q, j.2])
    have hrow := hw.1.2 req (Finset.mem_singleton_self req)
    refine hrow.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      simp only [req, padIdx, dif_pos hi', idxX, hw_eq]
      exact Classical.choose_spec (hemb_surj (x i) (hx_mem i hi))
    · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      simp only [req, padIdx, dif_pos hi']
      rcases hi.eq_or_lt with rfl | hlt
      · dsimp only [idxY]
        rw [dif_neg (lt_irrefl i), Function.update_self]
      · dsimp only [idxY]
        rw [dif_pos hlt, hw_eq, Function.update_of_ne hlt.ne]
        exact Classical.choose_spec (hemb_surj (y i) (hy_mem i hlt))

/-- **Arbitrary-width row-length upper pinning (single-pair bounded version):**
For ANY width `n : ℕ`, if `E n x y` holds with `x n < p`, `∀ i < n, y i < p`, `y n = p`,
`p < b`, and no `c` with `p < c < a` satisfies `E n x (Function.update y n c)`, then
`UpperPinIn b a p` holds. -/
theorem upperPinIn_of_rowLength_anyWidth {n : ℕ} {x y : ℕ → Ω} {p a b : Ω}
    (hxn : x n < p) (hy : ∀ i < n, y i < p) (hyn : y n = p) (hpb : p < b)
    (hE : E n x y)
    (hmax : ∀ c, p < c → c < a → ¬ E n x (Function.update y n c)) :
    UpperPinIn b a p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, hvp⟩, hrow⟩ := exists_rowLength_paramDemand hxn hy hyn hE
  refine ⟨k, Q, i, ⟨v, hv, hvi, fun j => (hvp j).trans_lt hpb⟩, fun w hw hwa => ?_⟩
  by_contra hlt
  exact hmax (w i) (not_le.mp hlt) (hwa i) (hrow w hw)

/-- Bounded `UpperPinBelow` version of arbitrary-width row-length upper pinning. -/
theorem upperPinBelow_of_rowLength_anyWidth {n : ℕ} {x y : ℕ → Ω} {p a : Ω}
    (hxn : x n < p) (hy : ∀ i < n, y i < p) (hyn : y n = p)
    (hE : E n x y)
    (hmax : ∀ c, p < c → c < a → ¬ E n x (Function.update y n c)) :
    UpperPinBelow a p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, _⟩, hrow⟩ := exists_rowLength_paramDemand hxn hy hyn hE
  refine ⟨k, Q, i, ⟨v, hv, hvi⟩, fun w hw hwa => ?_⟩
  by_contra hlt
  exact hmax (w i) (not_le.mp hlt) (hwa i) (hrow w hw)

/-- Unbounded `UpperPin` version of arbitrary-width row-length upper pinning (no `NoMaxOrder`):
generalizes `JointPinsLaneTwoSidedPin.upperPin_of_rowLength` from width `n = 1` to every `n : ℕ`. -/
theorem upperPin_of_rowLength_anyWidth {n : ℕ} {x y : ℕ → Ω} {p : Ω}
    (hxn : x n < p) (hy : ∀ i < n, y i < p) (hyn : y n = p)
    (hE : E n x y)
    (hmax : ∀ c, p < c → ¬ E n x (Function.update y n c)) :
    UpperPin p := by
  obtain ⟨k, Q, i, ⟨v, hv, hvi, _⟩, hrow⟩ := exists_rowLength_paramDemand hxn hy hyn hE
  refine ⟨k, Q, i, ⟨v, hv, hvi⟩, fun w hw => ?_⟩
  by_contra hlt
  exact hmax (w i) (not_le.mp hlt) (hrow w hw)

/-- At `S_E` when `S_E < C_E`: if `p*` is lower-pinned below `S_E`, then `p*` is NOT the greatest
roof `< S_E` of ANY `< p*`-supported `E n`-row of ANY width `n`. -/
theorem leastFailParam_not_rowLength_anyWidth_of_lowerPin (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hL : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    ¬ ∃ (n : ℕ) (x y : ℕ → Ω),
        x n < leastFailParam hreg hgap ∧
        (∀ i < n, y i < leastFailParam hreg hgap) ∧
        y n = leastFailParam hreg hgap ∧
        E n x y ∧
        ∀ c, leastFailParam hreg hgap < c → c < (iterCore hreg 1).1 →
          ¬ E n x (Function.update y n c) := by
  rintro ⟨n, x, y, hxn, hy, hyn, hE, hmax⟩
  exact leastFailParam_not_twoSided hreg hgap
    ⟨hL, upperPinBelow_of_rowLength_anyWidth hxn hy hyn hE hmax⟩

theorem leastFailParam_not_rowLength_anyWidth_of_covBy (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {q : Ω}
    (hq : q ⋖ leastFailParam hreg hgap) :
    ¬ ∃ (n : ℕ) (x y : ℕ → Ω),
        x n < leastFailParam hreg hgap ∧
        (∀ i < n, y i < leastFailParam hreg hgap) ∧
        y n = leastFailParam hreg hgap ∧
        E n x y ∧
        ∀ c, leastFailParam hreg hgap < c → c < (iterCore hreg 1).1 →
          ¬ E n x (Function.update y n c) :=
  leastFailParam_not_rowLength_anyWidth_of_lowerPin hreg hgap ((lowerPin_of_covBy hq).below _)

theorem leastFailParam_not_rowLength_anyWidth_of_pinnedBelow (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hP : PinnedBelow (leastFailParam hreg hgap)) :
    ¬ ∃ (n : ℕ) (x y : ℕ → Ω),
        x n < leastFailParam hreg hgap ∧
        (∀ i < n, y i < leastFailParam hreg hgap) ∧
        y n = leastFailParam hreg hgap ∧
        E n x y ∧
        ∀ c, leastFailParam hreg hgap < c → c < (iterCore hreg 1).1 →
          ¬ E n x (Function.update y n c) :=
  leastFailParam_not_rowLength_anyWidth_of_lowerPin hreg hgap ((lowerPin_of_pinnedBelow hP).below _)

end SinglePairTwoSidedPin

/-! ## Part 3: General Single-Pair Width-1 Threshold Calculus (`w1Thresh`) -/

section WidthOneThresholdCalculus

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `HasFailParam a b`: some parameter `p < a` fails `E 1 (p, a) (p, b)`. -/
def HasFailParam (a b : Ω) : Prop :=
  ∃ p < a, ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))

/-- The width-1 threshold of a pair `(a, b)` with a failing parameter: the least `p < a` such
that `¬ E 1 (p, a) (p, b)`. -/
noncomputable def w1Thresh {a b : Ω} (h : HasFailParam a b) : Ω :=
  WellFounded.min wellFounded_lt
    {p : Ω | p < a ∧ ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))} h

theorem w1Thresh_lt_left {a b : Ω} (h : HasFailParam a b) : w1Thresh h < a :=
  (WellFounded.min_mem wellFounded_lt _ h).1

theorem w1Thresh_not_E1 {a b : Ω} (h : HasFailParam a b) :
    ¬ E 1 (cons (w1Thresh h) (fun _ => a)) (cons (w1Thresh h) (fun _ => b)) :=
  (WellFounded.min_mem wellFounded_lt _ h).2

theorem E1_of_lt_w1Thresh {a b : Ω} (h : HasFailParam a b) {q : Ω} (hq : q < w1Thresh h) :
    E 1 (cons q (fun _ => a)) (cons q (fun _ => b)) := by
  by_contra hnf
  exact WellFounded.not_lt_min wellFounded_lt
    {p : Ω | p < a ∧ ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))}
    (show q ∈ {p : Ω | p < a ∧ ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))} from
      ⟨hq.trans (w1Thresh_lt_left h), hnf⟩) hq

/-- **Exact initial-segment characterization of `w1Thresh`:** for any `q < a`,
`E 1 (q, a) (q, b) ↔ q < w1Thresh h`. -/
theorem E1_iff_lt_w1Thresh {a b : Ω} (h : HasFailParam a b) {q : Ω} :
    E 1 (cons q (fun _ => a)) (cons q (fun _ => b)) ↔ q < w1Thresh h := by
  constructor
  · intro hE
    by_contra hge
    exact w1Thresh_not_E1 h (E_lower_param (not_lt.mp hge) hE)
  · exact E1_of_lt_w1Thresh h

/-- Uniqueness / characterization of `w1Thresh`: if every `q < p` works and `p` fails,
then `w1Thresh h = p`. -/
theorem w1Thresh_eq_of_iff {a b p : Ω} (h : HasFailParam a b)
    (hbelow : ∀ q < p, E 1 (cons q (fun _ => a)) (cons q (fun _ => b)))
    (hfail : ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))) :
    w1Thresh h = p := by
  apply le_antisymm
  · by_contra hlt
    exact hfail (E1_of_lt_w1Thresh h (not_le.mp hlt))
  · by_contra hlt
    exact w1Thresh_not_E1 h (hbelow (w1Thresh h) (not_le.mp hlt))

/-- **Left monotonicity of `w1Thresh`:** raising the left endpoint `a ≤ a' ≤ b` can only raise
(or keep) the threshold. -/
theorem w1Thresh_mono_left {a a' b : Ω} (haa' : a ≤ a') (ha'b : a' ≤ b)
    (h : HasFailParam a b) (h' : HasFailParam a' b) :
    w1Thresh h ≤ w1Thresh h' := by
  by_contra hlt
  have hq : w1Thresh h' < w1Thresh h := not_le.mp hlt
  have hEa : E 1 (cons (w1Thresh h') (fun _ => a)) (cons (w1Thresh h') (fun _ => b)) :=
    E1_of_lt_w1Thresh h hq
  have hw := hEa.weaken (e := a') (c := b) (by simpa [cons] using haa') ha'b (by simp [cons])
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [cons] using (w1Thresh_lt_left h').trans_le ha'b)
    (Or.inl (by omega))
  have hEa' : E 1 (cons (w1Thresh h') (fun _ => a')) (cons (w1Thresh h') (fun _ => b)) := by
    refine hw.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases i with _ | i
      · simp [Function.update, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update, cons]
    · rcases i with _ | i
      · simp [Function.update, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update, cons]
  exact w1Thresh_not_E1 h' hEa'

/-- **Right antitonicity of `w1Thresh`:** raising the right endpoint `a ≤ b ≤ b'` can only lower
(or keep) the threshold. -/
theorem w1Thresh_anti_right {a b b' : Ω} (hab : a ≤ b) (hbb' : b ≤ b')
    (h : HasFailParam a b) (h' : HasFailParam a b') :
    w1Thresh h' ≤ w1Thresh h := by
  by_contra hlt
  have hq : w1Thresh h < w1Thresh h' := not_le.mp hlt
  have hEb' : E 1 (cons (w1Thresh h) (fun _ => a)) (cons (w1Thresh h) (fun _ => b')) :=
    E1_of_lt_w1Thresh h' hq
  have hEb : E 1 (cons (w1Thresh h) (fun _ => a)) (cons (w1Thresh h) (fun _ => b)) := by
    have hlow := E_lower_roof hEb' (by simpa [cons] using hab) (by simpa [cons] using hbb')
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa [cons] using (w1Thresh_lt_left h).trans_le hab)
    refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
    rcases i with _ | i
    · simp [Function.update, cons]
    · obtain rfl : i = 0 := by omega
      simp [Function.update, cons]
  exact w1Thresh_not_E1 h hEb

/-- **Composition lower bound for `w1Thresh`:** for `a ≤ b ≤ c`,
`min (w1Thresh (a, b)) (w1Thresh (b, c)) ≤ w1Thresh (a, c)`. -/
theorem min_w1Thresh_le_comp {a b c : Ω}
    (hab : HasFailParam a b) (hbc : HasFailParam b c) (hac : HasFailParam a c) :
    min (w1Thresh hab) (w1Thresh hbc) ≤ w1Thresh hac := by
  by_contra hlt
  have hmin : w1Thresh hac < min (w1Thresh hab) (w1Thresh hbc) := not_le.mp hlt
  have h1 : E 1 (cons (w1Thresh hac) (fun _ => a)) (cons (w1Thresh hac) (fun _ => b)) :=
    E1_of_lt_w1Thresh hab (lt_of_lt_of_le hmin (min_le_left _ _))
  have h2 : E 1 (cons (w1Thresh hac) (fun _ => b)) (cons (w1Thresh hac) (fun _ => c)) :=
    E1_of_lt_w1Thresh hbc (lt_of_lt_of_le hmin (min_le_right _ _))
  exact w1Thresh_not_E1 hac (h1.comp h2)

/-- Any point `p ≤ a` that reaches `b` is a lower bound on `w1Thresh (a, b)`. -/
theorem reach_le_w1Thresh {a b p : Ω} (hab : a ≤ b) (h : HasFailParam a b)
    (hpa : p ≤ a) (hR : Reach p b) : p ≤ w1Thresh h := by
  by_contra hlt
  exact w1Thresh_not_E1 h (E1_of_reach (not_le.mp hlt) hpa hab hR)

/-- Below `w1Thresh (a, b)`, `Reach r a` and `Reach r b` are equivalent. -/
theorem reach_iff_of_lt_w1Thresh {a b r : Ω} (h : HasFailParam a b) (hr : r < w1Thresh h) :
    Reach r a ↔ Reach r b :=
  reach_iff_of_E1 (E1_of_lt_w1Thresh h hr) le_rfl

/-- Exact `w1Thresh` formula for a reaching predecessor `p ⋖ p' < c`: `w1Thresh (p', c) = p`. -/
theorem w1Thresh_eq_of_reach_succ {p p' c : Ω} (hp : p ⋖ p') (hc : p' < c) (hR : Reach p c) :
    ∃ h : HasFailParam p' c, w1Thresh h = p := by
  have hfail : HasFailParam p' c := ⟨p, hp.lt, not_E1_succ_target hp hc⟩
  exact ⟨hfail, w1Thresh_eq_of_iff hfail
    (fun q hq => E1_of_reach hq hp.lt.le hc.le hR)
    (not_E1_succ_target hp hc)⟩

/-- Exact `w1Thresh` at `(ε₀ + 1, ε₀ + 2)` on `Ordinal.{0}` equals `ε₀`. -/
theorem w1Thresh_eps0_eq :
    ∃ h : HasFailParam (LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0 + 1 : Ordinal.{0})
                       (LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0 + 2 : Ordinal.{0}),
      w1Thresh h = (LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0 : Ordinal.{0}) := by
  obtain ⟨_, hbelow, hnot⟩ := eps0_threshold
  have hfail : HasFailParam
      (LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0 + 1 : Ordinal.{0})
      (LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0 + 2 : Ordinal.{0}) :=
    ⟨LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0, lt_add_one _, hnot⟩
  exact ⟨hfail, w1Thresh_eq_of_iff hfail hbelow hnot⟩

/-- At `(S_E, C_E)` when `S_E < C_E`, `w1Thresh` agrees exactly with `leastFailParam`. -/
theorem w1Thresh_stageOne_coreLimit_eq_leastFailParam (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ h : HasFailParam (iterCore hreg 1).1 (coreLimit hreg),
      w1Thresh h = leastFailParam hreg hgap := by
  have hfail : HasFailParam (iterCore hreg 1).1 (coreLimit hreg) :=
    ⟨leastFailParam hreg hgap, leastFailParam_lt_stageOne hreg hgap,
      leastFailParam_not_E1 hreg hgap⟩
  refine ⟨hfail, w1Thresh_eq_of_iff hfail (fun q hq => ?_) (leastFailParam_not_E1 hreg hgap)⟩
  exact fixedParam_of_lt_leastFailParam hreg hgap hq (coreLimit hreg) hgap.le

/-- **General single-pair two-sided pinning obstruction at `w1Thresh`:**
For ANY pair `a ≤ b` with `h : HasFailParam a b` and some `q₀ < w1Thresh h`, `w1Thresh h` is
never both `LowerPinIn b a` and `UpperPinIn b a`. -/
theorem w1Thresh_not_twoSidedPinIn {a b : Ω} (hab : a ≤ b) (h : HasFailParam a b)
    (hq₀ : ∃ q₀, q₀ < w1Thresh h) :
    ¬ (LowerPinIn b a (w1Thresh h) ∧ UpperPinIn b a (w1Thresh h)) := by
  rintro ⟨hL, hU⟩
  exact w1Thresh_not_E1 h
    (E1_of_twoSidedPinIn hab (w1Thresh_lt_left h) hq₀
      (fun q hq => E1_of_lt_w1Thresh h hq) hL hU)

/-- **General successor row-length exclusion for ANY pair `a ≤ b`:**
If `q ⋖ w1Thresh h`, then `w1Thresh h` is NOT the greatest roof `< a` of ANY `< w1Thresh h`-supported
`E n`-row of ANY width `n`. -/
theorem w1Thresh_not_rowLength_anyWidth_of_covBy {a b q : Ω} (hab : a ≤ b) (h : HasFailParam a b)
    (hq : q ⋖ w1Thresh h) :
    ¬ ∃ (n : ℕ) (x y : ℕ → Ω),
        x n < w1Thresh h ∧
        (∀ i < n, y i < w1Thresh h) ∧
        y n = w1Thresh h ∧
        E n x y ∧
        ∀ c, w1Thresh h < c → c < a → ¬ E n x (Function.update y n c) := by
  rintro ⟨n, x, y, hxn, hy, hyn, hE, hmax⟩
  have hpb : w1Thresh h < b := (w1Thresh_lt_left h).trans_le hab
  exact w1Thresh_not_twoSidedPinIn hab h ⟨q, hq.lt⟩
    ⟨lowerPinIn_of_covBy hq hpb, upperPinIn_of_rowLength_anyWidth hxn hy hyn hpb hE hmax⟩

end WidthOneThresholdCalculus

/-! ## Part 4: `R1Calculator` `< ε₀` kernel verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 oThree

/-- Concrete `< ε₀` reach-ceiling checks via `R1Calculator.endpoint` and
`R1Calculator.intervalCheck` (`by decide`):
- `endpoint 1 = 1` (successor `1` reaches nothing above `1`),
- `endpoint ω = ω + 1` (`ω ≤₁ ω + 1` holds and `ω ≤₁ ω + 2` fails),
- `endpoint (ω^2) = ω^2 + 2` (`ω^2 ≤₁ ω^2 + 2` holds and `ω^2 ≤₁ ω^2 + 3` fails). -/
theorem r1calc_reach_ceiling_checks :
    endpoint oOne = oOne ∧
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer

open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E_lower_roof
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E_ceiling_forward_of_E1
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E_ceiling_iff_of_E1
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms reach_iff_of_E1
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E_ceiling_iff_of_fixedParam
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms row_unbounded_of_fixedParam
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E_ceiling_stageOne_iff_above_of_lt_leastFailParam
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E1_of_twoSidedPinIn
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms lowerPinIn_of_covBy
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms exists_rowLength_paramDemand
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms upperPinIn_of_rowLength_anyWidth
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms upperPinBelow_of_rowLength_anyWidth
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms upperPin_of_rowLength_anyWidth
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms leastFailParam_not_rowLength_anyWidth_of_lowerPin
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms leastFailParam_not_rowLength_anyWidth_of_covBy
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms leastFailParam_not_rowLength_anyWidth_of_pinnedBelow
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms E1_iff_lt_w1Thresh
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_eq_of_iff
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_mono_left
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_anti_right
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms min_w1Thresh_le_comp
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms reach_le_w1Thresh
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms reach_iff_of_lt_w1Thresh
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_eq_of_reach_succ
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_eps0_eq
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_stageOne_coreLimit_eq_leastFailParam
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_not_twoSidedPinIn
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms w1Thresh_not_rowLength_anyWidth_of_covBy
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer in
#print axioms r1calc_reach_ceiling_checks
