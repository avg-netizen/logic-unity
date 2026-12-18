import LogicUnity.CrossRepo.JointPins
import LogicUnity.CrossRepo.JointPinsCore
import LogicUnity.CrossRepo.JointPinsCoreLocation
import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsStageOneBarriers
import LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
import LogicUnity.CrossRepo.JointPinsCoordMinClosure
import LogicUnity.CrossRepo.JointPinsStageTwoTest
import LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
import LogicUnity.CrossRepo.JointPinsCoreHardWalls

/-!
# General Shift Isomorphism, Exact `stepCore` Formula, and Additive-Principality Criterion on `E`

Unconditional in ZFC on `O := Ordinal.{0}`, this module establishes a general closure law
for the joint-pin relation `E` across any successor cut `D₀ + 1` carrying `CutLowerData (D₀ + 1)`
(and reusable verbatim at any future successor cut without ordinal-by-ordinal threshold proofs):

1. **Successor Cut Lifting (`cutLowerData_succ`):**
   `CutLowerData (D₀ + 1)` automatically implies `NoCrossingE (D₀ + 1)` and `CutLowerData (D₀ + 2)`.
2. **Cut-Prefix Raising (`E_raise_prefix_eq_of_cutSucc`, `E_raise_prefix_lt_of_cutSucc`):**
   Under `CutLowerData (D₀ + 1)`, any `E`-row whose first `s` coordinates lie `< D₀ + 1` and
   whose `s`-th coordinate is `≥ D₀ + 1` yields a pure `≥ D₀ + 1` tail row (or `cons (D₀ + 1)`
   tail row).
3. **Universal Shift Isomorphism (`shiftIsoE_of_cutLowerData_succ`):**
   Under `CutLowerData (D₀ + 1)`, for every `m : ℕ` and `u v : ℕ → Ordinal.{0}`:
   `E m (fun i => (D₀ + 1) + u i) (fun i => (D₀ + 1) + v i) ↔ E m u v`.
   The predicate `ShiftIsoE D` is closed under ordinal addition (`shiftIsoE_add`).
   Concrete unconditional witnesses: `D₀ = 0`, every `D₀ = n : ℕ`, `D₀ = ω + 1`, and finite sums
   `((ω + 2) * (k + 1))`.
4. **Core Commutation (`core_add_iff_of_shiftIsoE`, `add_coreLimit_eq_of_shiftIsoE`):**
   For any `D` with `ShiftIsoE D`, `Core (D + c) ↔ Core c` for all `c`, and
   `D < C_E → D + C_E = C_E`.
5. **Exact `stepCore` Formula (`stepCore_eq_add_stageOne_of_cutLowerData_succ`):**
   Under `CutLowerData (D₀ + 1)`,
   `(stepCore ordinal_omegaRegular (D₀ + 1) hcnt).1 = (D₀ + 1) + S_E`.
   Combined with `stepCore_eq_stageOne_of_le_cut`, this yields `(D₀ + 1) + S_E = S_E`
   unconditionally for every `CutLowerData (D₀ + 1)` (in particular `ω² + S_E = S_E` and
   `ω² + C_E = C_E`).
6. **General Additive-Principality & Strict-Gap Criteria (no `CutLowerData` needed):**
   For ANY `D₀ < S_E` with `ShiftIsoE (D₀ + 1)`:
   - `E 1 (cons D₀ (fun _ => S_E)) (cons D₀ (fun _ => C_E)) → (D₀ + 1) + S_E = S_E`.
   - `S_E = C_E → (D₀ + 1) + S_E = S_E`.
   - `S_E < (D₀ + 1) + S_E → S_E < C_E`.
-/

namespace LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsCoordMinClosure
open LogicUnity.CrossRepo.JointPinsStageTwoTest
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open Ordinal

set_option linter.unusedSectionVars false

private abbrev Ord0 := Ordinal.{0}

/-! ## Section 1: Ordinal and `E` structural helpers -/

lemma covBy_add_one (D₀ : Ord0) : D₀ ⋖ D₀ + 1 := by
  refine ⟨Order.lt_succ D₀, fun c hc1 hc2 => ?_⟩
  exact not_le.mpr hc2 (Order.succ_le_of_lt hc1)

lemma add_lt_add_l {D a b : Ord0} (h : a < b) : D + a < D + b :=
  (add_lt_add_iff_left D).mpr h

lemma add_le_add_l {D a b : Ord0} (h : a ≤ b) : D + a ≤ D + b :=
  (add_le_add_iff_left D).mpr h

lemma sub_lt_sub_of_le_of_lt {D p q : Ord0} (hDp : D ≤ p) (hpq : p < q) : p - D < q - D := by
  have hDq : D ≤ q := hDp.trans hpq.le
  rw [← add_lt_add_iff_left D, Ordinal.add_sub_cancel_of_le hDp, Ordinal.add_sub_cancel_of_le hDq]
  exact hpq

lemma sub_lt_of_lt_add {D p q : Ord0} (hDp : D ≤ p) (hpq : p < D + q) : p - D < q := by
  rw [← add_lt_add_iff_left D, Ordinal.add_sub_cancel_of_le hDp]
  exact hpq

lemma reach_zero_eq {b : Ord0} (h : Reach (0 : Ord0) b) : b = 0 := by
  by_contra hne
  have hpos : (0 : Ord0) < b := pos_iff_ne_zero.mpr hne
  obtain ⟨f, rf⟩ := h.respond {0} (by simpa using hpos)
  exact not_lt_zero (rf.bound 0 (Finset.mem_singleton_self 0))

/-- Prepend a strictly increasing fixed prefix `p 0 < ... < p (s - 1) < u 0` to `E m u v`
by iterating `E.param` `s` times. -/
theorem E_param_prefix :
    ∀ (s : ℕ) {m : ℕ} {p u v : ℕ → Ord0},
      (∀ i j, i < j → j < s → p i < p j) →
      (∀ i < s, p i < u 0) →
      E m u v →
      E (s + m) (fun i => if i < s then p i else u (i - s))
                (fun i => if i < s then p i else v (i - s))
  | 0, m, p, u, v, _, _, hE => by
      rw [Nat.zero_add]
      exact hE.congr (fun i _ => by simp) (fun i _ => by simp)
  | s + 1, m, p, u, v, hp_inc, hp_lt, hE => by
      have htail : E (s + m)
          (fun i => if i < s then p (i + 1) else u (i - s))
          (fun i => if i < s then p (i + 1) else v (i - s)) :=
        E_param_prefix s
          (fun i j hij hjs => hp_inc (i + 1) (j + 1) (by omega) (by omega))
          (fun i hi => hp_lt (i + 1) (by omega))
          hE
      have hp0_lt : p 0 < (fun i => if i < s then p (i + 1) else u (i - s)) 0 := by
        dsimp only
        split_ifs with hs
        · exact hp_inc 0 1 Nat.zero_lt_one (by omega)
        · simpa using hp_lt 0 (Nat.zero_lt_succ s)
      have hcons := htail.param hp0_lt
      have heq_idx : s + m + 1 = s + 1 + m := by omega
      rw [heq_idx] at hcons
      refine hcons.congr (fun i hi => ?_) (fun i hi => ?_)
      · cases i with
        | zero => simp [cons]
        | succ i =>
          simp only [cons]
          split_ifs with h1 h2 h2
          · rfl
          · omega
          · omega
          · congr 1; omega
      · cases i with
        | zero => simp [cons]
        | succ i =>
          simp only [cons]
          split_ifs with h1 h2 h2
          · rfl
          · omega
          · omega
          · congr 1; omega

/-- Drop a single interior index `s` (`0 < s ≤ r`) from an `E (r + 1)` row via `E.restrict`. -/
theorem E_drop_at {r s : ℕ} (hs_pos : 0 < s) (hs_le : s ≤ r) {x y : ℕ → Ord0}
    (hE : E (r + 1) x y) :
    E r (fun i => if i < s then x i else x (i + 1))
        (fun i => if i < s then y i else y (i + 1)) := by
  let φ : ℕ → ℕ := fun i => if i < s then i else i + 1
  have hφ_inc : ∀ i j, i < j → j ≤ r → φ i < φ j := by
    intro i j hij _
    dsimp only [φ]
    split_ifs <;> omega
  have hφ_zero : φ 0 = 0 := by simp [φ, hs_pos]
  have hφ_last : φ r ≤ r + 1 := by
    dsimp only [φ]
    split_ifs <;> omega
  exact (hE.restrict hφ_inc hφ_zero hφ_last).congr
    (fun i _ => by dsimp only [Function.comp_apply, φ]; split_ifs <;> rfl)
    (fun i _ => by dsimp only [Function.comp_apply, φ]; split_ifs <;> rfl)

/-! ## Section 2: `NoCrossingE`, `CutLowerData` successor lifting, and Cut-Prefix Raising -/

/-- `NoCrossingE D` holds when no `E`-row can cross `D` at its roof. -/
def NoCrossingE (D : Ord0) : Prop :=
  ∀ (m : ℕ) (u v : ℕ → Ord0), E m u v → u m < D → v m < D

theorem NoCrossingE.left_ge_of_right_ge {D : Ord0} (hD : NoCrossingE D)
    {m : ℕ} {u v : ℕ → Ord0} (hE : E m u v) (hDv : D ≤ v m) : D ≤ u m :=
  le_of_not_gt fun hlt => not_lt.mpr hDv (hD m u v hE hlt)

theorem noCrossingE_of_pinnedDownIn {B : Ord0} (hP : PinnedDownIn B) : NoCrossingE B := by
  intro m u v hE hum
  by_contra hge
  exact not_lt.mpr (cut_le_left_top_of_pinnedDownIn hP hE (not_lt.mp hge)) hum

/-- Extending a `PosDemand` witness by one strictly larger top coordinate pins `D₀ + 1`
inside `D₀ + 2` whenever `D₀` is pinned inside `D₀ + 1`. -/
theorem pinnedDownIn_succ {D₀ : Ord0} (hP : PinnedDownIn (D₀ + 1)) :
    PinnedDownIn (D₀ + 1 + 1) := by
  intro x hx
  have hx' : x < Order.succ (D₀ + 1) := by simpa [Order.succ_eq_add_one] using hx
  rcases (Order.le_of_lt_succ hx').eq_or_lt with rfl | hlt
  · obtain ⟨k, P, i, hlc, w, hw, hwi, hwt⟩ := hP D₀ (Order.lt_succ D₀)
    -- Embed `P : PosDemand (k + 1)` into `PosDemand (k + 2)` on the first `k + 1` coordinates.
    let emb : Fin (k + 1) → Fin (k + 2) := Fin.castSucc
    let P' : PosDemand (k + 2) :=
      P.image fun req => ⟨emb req.1, fun j => emb (req.2.1 j), fun j => emb (req.2.2 j)⟩
    let w' : Fin (k + 2) → Ord0 := Fin.snoc w (D₀ + 1)
    have hw'_mono : StrictMono w' := by
      intro a b hab
      refine Fin.lastCases (motive := fun b => ∀ a, a < b → w' a < w' b) ?_ (fun b' => ?_) b a hab
      · intro a ha
        refine Fin.lastCases (motive := fun a => a < Fin.last (k + 1) → w' a < w' (Fin.last (k + 1)))
          (fun h => absurd h (lt_irrefl _)) (fun a' _ => ?_) a ha
        simp only [w', Fin.snoc_castSucc, Fin.snoc_last]
        exact (hw.1.monotone (Fin.le_last a')).trans_lt hwt
      · intro a ha
        refine Fin.lastCases (motive := fun a => a < b'.castSucc → w' a < w' b'.castSucc)
          (fun h => absurd (Fin.castSucc_lt_last b') (not_lt.mpr h.le)) (fun a' h => ?_) a ha
        simp only [w', Fin.snoc_castSucc]
        exact hw.1 (Fin.castSucc_lt_castSucc_iff.mp h)
    have hw'_real : Realizes P' w' := by
      refine ⟨hw'_mono, fun req' hreq' => ?_⟩
      obtain ⟨req, hreq, rfl⟩ := Finset.mem_image.mp hreq'
      have hrow := hw.2 req hreq
      refine hrow.congr (fun j hj => ?_) (fun j hj => ?_)
      · simp only [padIdx, emb, Fin.val_castSucc, dif_pos (Nat.lt_succ_of_le hj), w', Fin.snoc_castSucc]
      · simp only [padIdx, emb, Fin.val_castSucc, dif_pos (Nat.lt_succ_of_le hj), w', Fin.snoc_castSucc]
    have hlc' : LeastCoord P' (Fin.last (k + 1)) (D₀ + 1) := by
      refine ⟨⟨w', hw'_real, by simp [w']⟩, fun u hu => ?_⟩
      have hu_sub : Realizes P (fun j : Fin (k + 1) => u (emb j)) := by
        refine ⟨fun a b hab => hu.1 (Fin.castSucc_lt_castSucc_iff.mpr hab), fun req hreq => ?_⟩
        have hmem : (⟨emb req.1, fun j => emb (req.2.1 j), fun j => emb (req.2.2 j)⟩ :
            RowReq (k + 2)) ∈ P' := Finset.mem_image.mpr ⟨req, hreq, rfl⟩
        have hrow := hu.2 _ hmem
        refine hrow.congr (fun j hj => ?_) (fun j hj => ?_)
        · simp only [padIdx, emb, Fin.val_castSucc] at hj ⊢; simp only [dif_pos (Nat.lt_succ_of_le hj)]
        · simp only [padIdx, emb, Fin.val_castSucc] at hj ⊢; simp only [dif_pos (Nat.lt_succ_of_le hj)]
      have hD0_le : D₀ ≤ u (emb i) := hlc.2 _ hu_sub
      have hlt_last : u (emb i) < u (Fin.last (k + 1)) := hu.1 (Fin.castSucc_lt_last i)
      exact Order.succ_le_of_lt (hD0_le.trans_lt hlt_last)
    exact ⟨k + 1, P', Fin.last (k + 1), hlc', w', hw'_real, by simp [w'],
      by simp [w']⟩
  · obtain ⟨k, P, i, hlc, w, hw, hwi, hwt⟩ := hP x hlt
    exact ⟨k, P, i, hlc, w, hw, hwi, hwt.trans (lt_add_one (D₀ + 1))⟩

/-- `CutLowerData (D₀ + 1)` automatically lifts to `CutLowerData (D₀ + 2)`. -/
theorem cutLowerData_succ {D₀ : Ord0} (h : CutLowerData (D₀ + 1)) :
    CutLowerData (D₀ + 1 + 1) where
  pinnedDownIn := pinnedDownIn_succ h.pinnedDownIn
  eqBelowTop := by
    intro n x y hE hyn i hi
    have hyn' : y n < Order.succ (D₀ + 1) := by simpa [Order.succ_eq_add_one] using hyn
    rcases (Order.le_of_lt_succ hyn').eq_or_lt with heq | hlt
    · have hyi : y i < D₀ + 1 := heq ▸ hE.shape.right i n hi le_rfl
      exact eq_of_lt_cut h hE hi hyi
    · exact h.eqBelowTop n x y hE hlt i hi
  lowerBelow := by
    intro n x y hE hyn r hr hfix q hqmono hqB hqle
    have hyn' : y n < Order.succ (D₀ + 1) := by simpa [Order.succ_eq_add_one] using hyn
    rcases (Order.le_of_lt_succ hyn').eq_or_lt with heq | hlt
    · have hq_lt : ∀ i < r, q i < D₀ + 1 := by
        intro i hi
        have hxi_lt : x i < D₀ + 1 := by
          have hxi_le_yi : x i = y i := hfix i hi
          have hilt : i < n := lt_of_lt_of_le hi hr
          exact hxi_le_yi ▸ heq ▸ hE.shape.right i n hilt le_rfl
        exact (hqle i hi).trans_lt hxi_lt
      exact E_lower_prefix_of_cut h (y n) n x y rfl hE r hr hfix q hqmono hq_lt hqle
    · have hq_lt : ∀ i < r, q i < D₀ + 1 := by
        intro i hi
        have hxi_lt : x i < D₀ + 1 := by
          have hilt : i < n := lt_of_lt_of_le hi hr
          have hxi_le : x i ≤ y n :=
            (hE.shape.le i hilt.le).trans (hE.shape.right i n hilt le_rfl).le
          exact hxi_le.trans_lt hlt
        exact (hqle i hi).trans_lt hxi_lt
      exact h.lowerBelow n x y hE hlt r hr hfix q hqmono hq_lt hqle

/-- Under `CutLowerData B`, any `E`-row with roof `≥ B` fixes every coordinate `< B`. -/
theorem eq_of_lt_cut_ge_roof {B : Ord0} (hB : CutLowerData B) {m : ℕ} {u v : ℕ → Ord0}
    (hE : E m u v) (hBvm : B ≤ v m) {i : ℕ} (hi : i ≤ m) (hui : u i < B) : u i = v i := by
  have hBum : B ≤ u m := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hE hBvm
  have hilt : i < m := lt_of_le_of_ne hi fun heq => not_lt.mpr hBum (heq ▸ hui)
  rcases lt_or_ge (v i) B with hviB | hBvi
  · exact eq_of_pinnedBelowIn hE hilt ((hB.pinnedDownIn (v i) hviB).mono hBvm)
  · exfalso
    exact lt_irrefl (u i)
      (lt_of_pinnedBelowIn hE hilt (hui.trans_le hBvi) ((hB.pinnedDownIn (u i) hui).mono hBvm))

/-- **Cut-Prefix Raising (boundary case `a s = B`):**
Under `CutLowerData B`, dropping a prefix `< B` up to a coordinate `a s = B` preserves `E`. -/
theorem E_raise_prefix_eq_of_cut {B : Ord0} (hB : CutLowerData B) {r s : ℕ} (hs : s ≤ r)
    {a b : ℕ → Ord0} (hE : E r a b) (has : a s = B) :
    E (r - s) (fun j => a (s + j)) (fun j => b (s + j)) := by
  classical
  have htop_ge : B ≤ b r := by
    have ha_le : a s ≤ a r := by
      rcases hs.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hE.shape.left s r hlt le_rfl).le
    exact (has ▸ ha_le).trans (hE.shape.le r le_rfl)
  have hBar : B ≤ a r := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hE htop_ge
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    exact hE.shape.left (s + i) (s + j) (by omega) (by omega)
  · intro i j hij hj
    exact hE.shape.right (s + i) (s + j) (by omega) (by omega)
  · intro i hi
    exact hE.shape.le (s + i) (by omega)
  · have hsr : s + (r - s) = r := by omega
    rw [hsr] at low
    let Flow := F.filter (· < B)
    have witness (p : {x // x ∈ Flow}) :
        ∃ (k : ℕ) (P : PosDemand (k + 1)) (i : Fin (k + 1)) (w : Fin (k + 1) → Ord0),
          LeastCoord P i p.1 ∧ Realizes P w ∧ w i = p.1 ∧ w (Fin.last k) < B := by
      obtain ⟨k, P, i, hlc, w, hw, hwi, hwt⟩ :=
        hB.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
      exact ⟨k, P, i, w, hlc, hw, hwi, hwt⟩
    choose kp Pp ip wp hlcp hRp heqp htopp using witness
    let Fplus : Finset Ord0 :=
      F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (wp p))
    have hF_sub : F ⊆ Fplus := Finset.subset_union_left
    have hwp_sub (p : {x // x ∈ Flow}) (j : Fin (kp p + 1)) : wp p j ∈ Fplus :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hlowPlus : ∀ x ∈ Fplus, x < b r := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxW
      · exact low x hxF
      · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxp
        exact ((hRp p).1.monotone (Fin.le_last j)).trans_lt ((htopp p).trans_le htop_ge)
    obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
    have hle_below : ∀ x ∈ F, x < B → x ≤ f x := by
      intro x hxF hxB
      let p : {y // y ∈ Flow} := ⟨x, Finset.mem_filter.mpr ⟨hxF, hxB⟩⟩
      have hrealp : Realizes (Pp p) (f ∘ wp p) :=
        (hRp p).map (hwp_sub p) rf.mono rf.keep
      have := (hlcp p).2 (f ∘ wp p) hrealp
      simpa [Function.comp_apply, heqp p] using this
    let f' : Ord0 → Ord0 := fun x => if x < B then x else f x
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only [f']
      split_ifs with hxB hyB hyB
      · exact hxy
      · exact (hle_below x hx hxB).trans_lt (rf.mono x (hF_sub hx) y (hF_sub hy) hxy)
      · exact absurd (hxy.trans hyB) hxB
      · exact rf.mono x (hF_sub hx) y (hF_sub hy) hxy
    · intro x hx hx0
      have hxB : x < B := by simpa [has] using hx0
      simp only [f', if_pos hxB]
    · intro j hj hbjF
      have hbj_ge : B ≤ b (s + j) := by
        have ha_le : a s ≤ a (s + j) := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · exact le_rfl
          · exact (hE.shape.left s (s + j) (by omega) (by omega)).le
        exact (has ▸ ha_le).trans (hE.shape.le (s + j) (by omega))
      simp only [f', if_neg (not_lt.mpr hbj_ge)]
      exact rf.pin (s + j) (by omega) (hF_sub hbjF)
    · intro x hx
      rw [hsr]
      dsimp only [f']
      split_ifs with hxB
      · exact hxB.trans_le hBar
      · exact rf.bound x (hF_sub hx)
    · intro m u v hEuv inF
      rcases lt_or_ge (v m) B with hvmB | hBvm
      · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
        · have huiB : u i < B := by
            rcases hi.eq_or_lt with rfl | hilt
            · exact (hEuv.shape.le _ le_rfl).trans_lt hvmB
            · exact ((hEuv.shape.le i hi).trans_lt (hEuv.shape.right i m hilt le_rfl)).trans hvmB
          simp [Function.comp_apply, f', if_pos huiB]
        · have hviB : v i < B := by
            rcases hi.eq_or_lt with rfl | hilt
            · exact hvmB
            · exact (hEuv.shape.right i m hilt le_rfl).trans hvmB
          simp [Function.comp_apply, f', if_pos hviB]
      · have hBum : B ≤ u m := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hEuv hBvm
        have hEfu : E m (f ∘ u) (f ∘ v) :=
          rf.keep m u v hEuv (fun i hi => ⟨hF_sub (inF i hi).1, hF_sub (inF i hi).2⟩)
        have hex : ∃ i, B ≤ u i := ⟨m, hBum⟩
        let t : ℕ := Nat.find hex
        have ht_le : t ≤ m := Nat.find_min' hex hBum
        have hu_lt : ∀ i < t, u i < B := fun i hi => not_le.mp (Nat.find_min hex hi)
        have hu_ge : ∀ i, t ≤ i → i ≤ m → B ≤ u i := by
          intro i hti him
          rcases hti.eq_or_lt with rfl | hlt
          · exact Nat.find_spec hex
          · exact (Nat.find_spec hex).trans (hEuv.shape.left t i hlt him).le
        have huv_eq : ∀ i < t, u i = v i := fun i hi =>
          eq_of_lt_cut_ge_roof hB hEuv hBvm (hi.le.trans ht_le) (hu_lt i hi)
        have hstep := E_lower_prefix_of_cut hB ((f ∘ v) m) m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
          (fun i hi => by simp [Function.comp_apply, huv_eq i hi])
          u
          (fun i j hij hjt => hEuv.shape.left i j hij (hjt.le.trans ht_le))
          hu_lt
          (fun i hi => hle_below (u i) (inF i (hi.le.trans ht_le)).1 (hu_lt i hi))
        refine hstep.congr (fun i hi => ?_) (fun i hi => ?_)
        · dsimp only [replacePrefix, Function.comp_apply, f']
          split_ifs with hit huiB huiB
          · rfl
          · exact absurd (hu_lt i hit) huiB
          · exact absurd huiB (not_lt.mpr (hu_ge i (not_lt.mp hit) hi))
          · rfl
        · dsimp only [replacePrefix, Function.comp_apply, f']
          split_ifs with hit hviB hviB
          · exact huv_eq i hit
          · exact absurd (huv_eq i hit ▸ hu_lt i hit) hviB
          · exact absurd hviB (not_lt.mpr ((hu_ge i (not_lt.mp hit) hi).trans (hEuv.shape.le i hi)))
          · rfl

/-- **Cut-Prefix Raising (strict case `D₀ + 1 < a s`):**
Under `CutLowerData (D₀ + 1)`, dropping a prefix `< D₀ + 1` up to `a s > D₀ + 1` and
inserting `D₀ + 1` as the new fixed parameter at coordinate `0` preserves `E`. -/
theorem E_raise_prefix_lt_of_cutSucc {D₀ : Ord0} (hCut : CutLowerData (D₀ + 1))
    {r s : ℕ} (hs : s ≤ r) {a b : ℕ → Ord0} (hE : E r a b) (has : D₀ + 1 < a s) :
    E (r - s + 1) (cons (D₀ + 1) (fun j => a (s + j))) (cons (D₀ + 1) (fun j => b (s + j))) := by
  classical
  let D : Ord0 := D₀ + 1
  have hCut2 : CutLowerData (D + 1) := cutLowerData_succ hCut
  have ha_ge : D + 1 ≤ a s := Order.succ_le_of_lt has
  have har_ge : D + 1 ≤ a r := by
    rcases hs.eq_or_lt with rfl | hlt
    · exact ha_ge
    · exact ha_ge.trans (hE.shape.left s r hlt le_rfl).le
  have hbr_ge : D + 1 ≤ b r := har_ge.trans (hE.shape.le r le_rfl)
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [cons]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simpa using has
        · exact has.trans (hE.shape.left s (s + j) (by omega) (by omega))
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [cons]
        exact hE.shape.left (s + i) (s + j) (by omega) (by omega)
  · intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [cons]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simpa using has.trans_le (hE.shape.le s hs)
        · exact (has.trans_le (hE.shape.le s hs)).trans (hE.shape.right s (s + j) (by omega) (by omega))
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [cons]
        exact hE.shape.right (s + i) (s + j) (by omega) (by omega)
  · intro i hi
    cases i with
    | zero => exact le_rfl
    | succ i => exact hE.shape.le (s + i) (by omega)
  · have hsr : s + (r - s) = r := by omega
    have hlow' : ∀ x ∈ F, x < b r := by
      simpa [cons, hsr] using low
    let Flow := F.filter (· < D + 1)
    have witness (p : {x // x ∈ Flow}) :
        ∃ (k : ℕ) (P : PosDemand (k + 1)) (i : Fin (k + 1)) (w : Fin (k + 1) → Ord0),
          LeastCoord P i p.1 ∧ Realizes P w ∧ w i = p.1 ∧ w (Fin.last k) < D + 1 := by
      obtain ⟨k, P, i, hlc, w, hw, hwi, hwt⟩ :=
        hCut2.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
      exact ⟨k, P, i, w, hlc, hw, hwi, hwt⟩
    choose kp Pp ip wp hlcp hRp heqp htopp using witness
    let Fplus : Finset Ord0 :=
      F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (wp p))
    have hF_sub : F ⊆ Fplus := Finset.subset_union_left
    have hwp_sub (p : {x // x ∈ Flow}) (j : Fin (kp p + 1)) : wp p j ∈ Fplus :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hlowPlus : ∀ x ∈ Fplus, x < b r := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxW
      · exact hlow' x hxF
      · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxp
        exact ((hRp p).1.monotone (Fin.le_last j)).trans_lt ((htopp p).trans_le hbr_ge)
    obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
    have hle_below : ∀ x ∈ F, x < D + 1 → x ≤ f x := by
      intro x hxF hxB
      let p : {y // y ∈ Flow} := ⟨x, Finset.mem_filter.mpr ⟨hxF, hxB⟩⟩
      have hrealp : Realizes (Pp p) (f ∘ wp p) :=
        (hRp p).map (hwp_sub p) rf.mono rf.keep
      have := (hlcp p).2 (f ∘ wp p) hrealp
      simpa [Function.comp_apply, heqp p] using this
    let f' : Ord0 → Ord0 := fun x => if x < D + 1 then x else f x
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only [f']
      split_ifs with hxB hyB hyB
      · exact hxy
      · exact (hle_below x hx hxB).trans_lt (rf.mono x (hF_sub hx) y (hF_sub hy) hxy)
      · exact absurd (hxy.trans hyB) hxB
      · exact rf.mono x (hF_sub hx) y (hF_sub hy) hxy
    · intro x hx hx0
      have hxD : x < D := hx0
      have hxB : x < D + 1 := hxD.trans (lt_add_one D)
      simp only [f', if_pos hxB]
    · intro j hj hbjF
      cases j with
      | zero =>
        have hDlt : D < D + 1 := lt_add_one D
        change f' D = D
        simp only [f', if_pos hDlt]
      | succ j =>
        simp only [cons] at hbjF ⊢
        have hbj_ge : D + 1 ≤ b (s + j) := by
          have ha_le : a s ≤ a (s + j) := by
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · exact le_rfl
            · exact (hE.shape.left s (s + j) (by omega) (by omega)).le
          exact (ha_ge.trans ha_le).trans (hE.shape.le (s + j) (by omega))
        simp only [f', if_neg (not_lt.mpr hbj_ge)]
        exact rf.pin (s + j) (by omega) (hF_sub hbjF)
    · intro x hx
      simp only [cons, hsr]
      dsimp only [f']
      split_ifs with hxB
      · exact hxB.trans_le har_ge
      · exact rf.bound x (hF_sub hx)
    · intro m u v hEuv inF
      rcases lt_or_ge (v m) (D + 1) with hvmB | hBvm
      · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
        · have huiB : u i < D + 1 := by
            rcases hi.eq_or_lt with rfl | hilt
            · exact (hEuv.shape.le _ le_rfl).trans_lt hvmB
            · exact ((hEuv.shape.le i hi).trans_lt (hEuv.shape.right i m hilt le_rfl)).trans hvmB
          dsimp only [Function.comp_apply, f']
          rw [if_pos huiB]
        · have hviB : v i < D + 1 := by
            rcases hi.eq_or_lt with rfl | hilt
            · exact hvmB
            · exact (hEuv.shape.right i m hilt le_rfl).trans hvmB
          dsimp only [Function.comp_apply, f']
          rw [if_pos hviB]
      · have hBum : D + 1 ≤ u m := cut_le_left_top_of_pinnedDownIn hCut2.pinnedDownIn hEuv hBvm
        have hEfu : E m (f ∘ u) (f ∘ v) :=
          rf.keep m u v hEuv (fun i hi => ⟨hF_sub (inF i hi).1, hF_sub (inF i hi).2⟩)
        have hex : ∃ i, D + 1 ≤ u i := ⟨m, hBum⟩
        let t : ℕ := Nat.find hex
        have ht_le : t ≤ m := Nat.find_min' hex hBum
        have hu_lt : ∀ i < t, u i < D + 1 := fun i hi => not_le.mp (Nat.find_min hex hi)
        have hu_ge : ∀ i, t ≤ i → i ≤ m → D + 1 ≤ u i := by
          intro i hti him
          rcases hti.eq_or_lt with rfl | hlt
          · exact Nat.find_spec hex
          · exact (Nat.find_spec hex).trans (hEuv.shape.left t i hlt him).le
        have huv_eq : ∀ i < t, u i = v i := fun i hi =>
          eq_of_lt_cut_ge_roof hCut2 hEuv hBvm (hi.le.trans ht_le) (hu_lt i hi)
        have hstep := E_lower_prefix_of_cut hCut2 ((f ∘ v) m) m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
          (fun i hi => by simp [Function.comp_apply, huv_eq i hi])
          u
          (fun i j hij hjt => hEuv.shape.left i j hij (hjt.le.trans ht_le))
          hu_lt
          (fun i hi => hle_below (u i) (inF i (hi.le.trans ht_le)).1 (hu_lt i hi))
        refine hstep.congr (fun i hi => ?_) (fun i hi => ?_)
        · dsimp only [replacePrefix, Function.comp_apply, f']
          split_ifs with hit huiB huiB
          · rfl
          · exact absurd (hu_lt i hit) huiB
          · exact absurd huiB (not_lt.mpr (hu_ge i (not_lt.mp hit) hi))
          · rfl
        · dsimp only [replacePrefix, Function.comp_apply, f']
          split_ifs with hit hviB hviB
          · exact huv_eq i hit
          · exact absurd (huv_eq i hit ▸ hu_lt i hit) hviB
          · exact absurd hviB (not_lt.mpr ((hu_ge i (not_lt.mp hit) hi).trans (hEuv.shape.le i hi)))
          · rfl

/-! ## Section 3: Universal Shift Isomorphism (`ShiftIsoE`) -/

/-- `ShiftIsoE D` says that left ordinal addition by `D` is an exact isomorphism on `E`-rows
of every width `m`. -/
def ShiftIsoE (D : Ord0) : Prop :=
  ∀ (m : ℕ) (u v : ℕ → Ord0),
    E m (fun i => D + u i) (fun i => D + v i) ↔ E m u v

theorem shiftIsoE_zero : ShiftIsoE 0 := by
  intro m u v
  simp

theorem shiftIsoE_add {A B : Ord0} (hA : ShiftIsoE A) (hB : ShiftIsoE B) :
    ShiftIsoE (A + B) := by
  intro m u v
  have h1 : (fun i => (A + B) + u i) = (fun i => A + (B + u i)) := by
    funext i; exact add_assoc A B (u i)
  have h2 : (fun i => (A + B) + v i) = (fun i => A + (B + v i)) := by
    funext i; exact add_assoc A B (v i)
  rw [h1, h2, hA m (fun i => B + u i) (fun i => B + v i), hB m u v]

theorem shiftIsoE_mul_nat {D : Ord0} (hD : ShiftIsoE D) :
    ∀ n : ℕ, ShiftIsoE (D * (n : Ord0))
  | 0 => by simpa using shiftIsoE_zero
  | n + 1 => by
      have hmul : D * ((n + 1 : ℕ) : Ord0) = D * (n : Ord0) + D := by
        rw [Nat.cast_succ, mul_add_one]
      rw [hmul]
      exact shiftIsoE_add (shiftIsoE_mul_nat hD n) hD

/-- **Universal Shift Isomorphism Theorem:**
Every successor cut `D₀ + 1` carrying `CutLowerData (D₀ + 1)` satisfies `ShiftIsoE (D₀ + 1)`. -/
theorem shiftIsoE_of_cutLowerData_succ {D₀ : Ord0} (hCut : CutLowerData (D₀ + 1)) :
    ShiftIsoE (D₀ + 1) := by
  let D : Ord0 := D₀ + 1
  have hcov : D₀ ⋖ D := covBy_add_one D₀
  have hmain : ∀ (top : Ord0) (m : ℕ) (u v : ℕ → Ord0), v m = top →
      (E m (fun i => D + u i) (fun i => D + v i) ↔ E m u v) := by
    intro top
    induction top using WellFoundedLT.induction with
    | ind top ih =>
    intro m u v hvm
    classical
    constructor
    · -- Direction `→`: `E m (D + u) (D + v) → E m u v`
      intro hE
      have hsh : Shape m u v :=
        ⟨fun i j hij jm => (add_lt_add_iff_left D).mp (hE.shape.left i j hij jm),
         fun i j hij jm => (add_lt_add_iff_left D).mp (hE.shape.right i j hij jm),
         fun i hi => (add_le_add_iff_left D).mp (hE.shape.le i hi)⟩
      refine unfold_E.mpr ⟨hsh, fun F low => ?_⟩
      rcases eq_or_ne (v m) 0 with hvm0 | hvm_ne
      · refine ⟨id, fun _ _ _ _ l => l, fun _ _ _ => rfl, fun i hi hvF => ?_, ?_,
          fun _ _ _ h _ => h⟩
        · exact absurd (hvm0 ▸ low _ hvF) not_lt_zero
        · intro p hp
          exact absurd (hvm0 ▸ low p hp) not_lt_zero
      · have hvm_pos : (0 : Ord0) < v m := pos_iff_ne_zero.mpr hvm_ne
        have hD_lt_top : D < D + v m := by simpa using add_lt_add_l (D := D) hvm_pos
        let F' : Finset Ord0 := insert D (F.image (D + ·))
        have hF'_low : ∀ q ∈ F', q < D + v m := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hD_lt_top
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
            exact add_lt_add_l (low p hp)
        obtain ⟨f, rf⟩ := hE.respond F' hF'_low
        have hfD : f D = D := by
          rcases eq_or_ne (u 0) 0 with hu0 | hu0_ne
          · rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · exfalso
              have hlt : D + u 0 < D + v 0 := by simpa [hu0] using hD_lt_top
              have hreach : Reach D (D + v 0) := by
                refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
                · obtain rfl : i = 0 := by omega
                  simp [hu0]
                · obtain rfl : i = 0 := by omega
                  rfl
              exact not_covBy_of_proper_reach hreach (by simpa [hu0] using hlt) hcov
            · have hcov_u0 : D₀ ⋖ (fun i => D + u i) 0 := by simpa [hu0] using hcov
              have huv0 : D + u 0 = D + v 0 := eq_zero_of_covBy_source hcov_u0 hE
              have hv0 : v 0 = 0 := by
                have := (add_right_inj D).mp huv0
                exact this.symm.trans hu0
              have hmemD : D + v 0 ∈ F' := by
                rw [hv0, add_zero]
                exact Finset.mem_insert_self D _
              have hpin := rf.pin 0 (Nat.zero_le m) hmemD
              simpa [hu0, hv0] using hpin
          · have hu0_pos : (0 : Ord0) < u 0 := pos_iff_ne_zero.mpr hu0_ne
            have hD_lt_u0 : D < D + u 0 := by simpa using add_lt_add_l (D := D) hu0_pos
            exact rf.fix D (Finset.mem_insert_self _ _) hD_lt_u0
        have hD_le_f : ∀ p ∈ F, D ≤ f (D + p) := by
          intro p hp
          rcases eq_or_ne p 0 with rfl | hp_ne
          · simp [hfD]
          · have hp_pos : (0 : Ord0) < p := pos_iff_ne_zero.mpr hp_ne
            have hlt : D < D + p := by simpa using add_lt_add_l (D := D) hp_pos
            have hmono := rf.mono D (Finset.mem_insert_self _ _)
              (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)) hlt
            exact (hfD ▸ hmono).le
        let g : Ord0 → Ord0 := fun p => f (D + p) - D
        have hDg : ∀ p ∈ F, D + g p = f (D + p) := fun p hp =>
          Ordinal.add_sub_cancel_of_le (hD_le_f p hp)
        refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp q hq hpq
          exact sub_lt_sub_of_le_of_lt (hD_le_f p hp)
            (rf.mono (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
              (D + q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
              (add_lt_add_l hpq))
        · intro p hp hpu0
          have hfix := rf.fix (D + p)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
            (add_lt_add_l hpu0)
          simp [g, hfix]
        · intro i hi hviF
          have hpin := rf.pin i hi
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hviF))
          simp [g, hpin]
        · intro p hp
          have hbd := rf.bound (D + p)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
          exact sub_lt_of_lt_add (hD_le_f p hp) hbd
        · intro r a b hab inF
          have hbr_lt : b r < top := hvm ▸ low (b r) (inF r le_rfl).2
          have hE_up : E r (fun i => D + a i) (fun i => D + b i) :=
            (ih (b r) hbr_lt r a b rfl).mpr hab
          have hE_f : E r (fun i => f (D + a i)) (fun i => f (D + b i)) :=
            rf.keep r (fun i => D + a i) (fun i => D + b i) hE_up (fun i hi =>
              ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (inF i hi).1),
               Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (inF i hi).2)⟩)
          have hE_gup : E r (fun i => D + g (a i)) (fun i => D + g (b i)) :=
            hE_f.congr (fun i hi => (hDg (a i) (inF i hi).1).symm)
                       (fun i hi => (hDg (b i) (inF i hi).2).symm)
          have hgbr_lt : g (b r) < top := by
            have h1 : g (b r) < u m := sub_lt_of_lt_add (hD_le_f (b r) (inF r le_rfl).2)
              (rf.bound (D + b r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (inF r le_rfl).2)))
            exact hvm ▸ h1.trans_le (hsh.le m le_rfl)
          exact (ih (g (b r)) hgbr_lt r (g ∘ a) (g ∘ b) rfl).mp hE_gup
    · -- Direction `←`: `E m u v → E m (D + u) (D + v)`
      intro hE
      have hsh' : Shape m (fun i => D + u i) (fun i => D + v i) :=
        ⟨fun i j hij jm => add_lt_add_l (hE.shape.left i j hij jm),
         fun i j hij jm => add_lt_add_l (hE.shape.right i j hij jm),
         fun i hi => add_le_add_l (hE.shape.le i hi)⟩
      rcases eq_or_ne (v m) 0 with hvm0 | hvm_ne
      · have hum0 : u m = 0 := le_antisymm (hvm0 ▸ hE.shape.le m le_rfl) zero_le
        have hm0 : m = 0 := by
          by_contra hm_ne
          have hlt := hE.shape.right 0 m (Nat.pos_of_ne_zero hm_ne) le_rfl
          exact not_lt_zero (hvm0 ▸ hlt)
        subst hm0
        refine (E.refl (n := 0) (x := fun _ => D) (fun i j hij hj => by omega)).congr ?_ ?_
        · intro i hi; obtain rfl : i = 0 := (by omega); simp [hum0]
        · intro i hi; obtain rfl : i = 0 := (by omega); simp [hvm0]
      · have hvm_pos : (0 : Ord0) < v m := pos_iff_ne_zero.mpr hvm_ne
        refine unfold_E.mpr ⟨hsh', fun F' low' => ?_⟩
        let F : Finset Ord0 := insert 0 ((F'.filter (D ≤ ·)).image (· - D))
        have hF_low : ∀ p ∈ F, p < v m := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hvm_pos
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
            have ⟨hqF', hDq⟩ := Finset.mem_filter.mp hq
            exact sub_lt_of_lt_add hDq (low' q hqF')
        have hsub_mem : ∀ q ∈ F', D ≤ q → q - D ∈ F := fun q hqF' hDq =>
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqF', hDq⟩))
        obtain ⟨g, rg⟩ := hE.respond F hF_low
        have hg0 : g 0 = 0 := by
          rcases eq_or_ne (u 0) 0 with hu0 | hu0_ne
          · have hv0 : v 0 = 0 := reach_zero_eq (hu0 ▸ E_restrict_zero hE)
            have hmem0 : v 0 ∈ F := by rw [hv0]; exact Finset.mem_insert_self 0 _
            have hpin := rg.pin 0 (Nat.zero_le m) hmem0
            simpa [hu0, hv0] using hpin
          · exact rg.fix 0 (Finset.mem_insert_self 0 _) (pos_iff_ne_zero.mpr hu0_ne)
        let f : Ord0 → Ord0 := fun q => if q < D then q else D + g (q - D)
        refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp q hq hpq
          dsimp only [f]
          split_ifs with hpD hqD hqD
          · exact hpq
          · exact hpD.trans_le le_self_add
          · exact absurd (hpq.trans hqD) hpD
          · have hDp : D ≤ p := not_lt.mp hpD
            have hDq : D ≤ q := not_lt.mp hqD
            exact add_lt_add_l
              (rg.mono (p - D) (hsub_mem p hp hDp) (q - D) (hsub_mem q hq hDq)
                (sub_lt_sub_of_le_of_lt hDp hpq))
        · intro q hq hqu0
          dsimp only [f]
          split_ifs with hqD
          · rfl
          · have hDq : D ≤ q := not_lt.mp hqD
            have hfix := rg.fix (q - D) (hsub_mem q hq hDq) (sub_lt_of_lt_add hDq hqu0)
            rw [hfix, Ordinal.add_sub_cancel_of_le hDq]
        · intro i hi hviF'
          have hDvi : D ≤ D + v i := le_self_add
          dsimp only [f]
          rw [if_neg (not_lt.mpr hDvi), Ordinal.add_sub_cancel]
          have hmem : v i ∈ F := by
            simpa using hsub_mem (D + v i) hviF' hDvi
          rw [rg.pin i hi hmem]
        · intro q hq
          dsimp only [f]
          split_ifs with hqD
          · exact hqD.trans_le le_self_add
          · have hDq : D ≤ q := not_lt.mp hqD
            exact add_lt_add_l (rg.bound (q - D) (hsub_mem q hq hDq))
        · intro r a b hab inF'
          rcases lt_or_ge (b r) D with hbrD | hDbr
          · refine hab.congr (fun i hi => ?_) (fun i hi => ?_)
            · have haiD : a i < D := by
                rcases hi.eq_or_lt with rfl | hilt
                · exact (hab.shape.le _ le_rfl).trans_lt hbrD
                · exact ((hab.shape.le i hi).trans_lt (hab.shape.right i r hilt le_rfl)).trans hbrD
              simp [Function.comp_apply, f, if_pos haiD]
            · have hbiD : b i < D := by
                rcases hi.eq_or_lt with rfl | hilt
                · exact hbrD
                · exact (hab.shape.right i r hilt le_rfl).trans hbrD
              simp [Function.comp_apply, f, if_pos hbiD]
          · have hDar : D ≤ a r := cut_le_left_top_of_pinnedDownIn hCut.pinnedDownIn hab hDbr
            have hex : ∃ i, D ≤ a i := ⟨r, hDar⟩
            let s : ℕ := Nat.find hex
            have hs_le : s ≤ r := Nat.find_min' hex hDar
            have ha_lt : ∀ i < s, a i < D := fun i hi => not_le.mp (Nat.find_min hex hi)
            have has_ge : D ≤ a s := Nat.find_spec hex
            have ha_ge : ∀ i, s ≤ i → i ≤ r → D ≤ a i := by
              intro i hsi hir
              rcases hsi.eq_or_lt with rfl | hlt
              · exact has_ge
              · exact has_ge.trans (hab.shape.left s i hlt hir).le
            have hab_eq : ∀ i < s, a i = b i := fun i hi =>
              eq_of_lt_cut_ge_roof hCut hab hDbr (hi.le.trans hs_le) (ha_lt i hi)
            have hbr_sub_lt : b r - D < top :=
              hvm ▸ sub_lt_of_lt_add hDbr (low' (b r) (inF' r le_rfl).2)
            let a' : ℕ → Ord0 := fun j => a (s + j) - D
            let b' : ℕ → Ord0 := fun j => b (s + j) - D
            have hsr : s + (r - s) = r := by omega
            have ha'_add : ∀ j ≤ r - s, D + a' j = a (s + j) := fun j hj =>
              Ordinal.add_sub_cancel_of_le (ha_ge (s + j) (by omega) (by omega))
            have hb'_add : ∀ j ≤ r - s, D + b' j = b (s + j) := fun j hj =>
              Ordinal.add_sub_cancel_of_le
                ((ha_ge (s + j) (by omega) (by omega)).trans (hab.shape.le (s + j) (by omega)))
            have hfa_ge : ∀ j ≤ r - s, f (a (s + j)) = D + g (a' j) := fun j hj => by
              simp [f, not_lt.mpr (ha_ge (s + j) (by omega) (by omega)), a']
            have hfb_ge : ∀ j ≤ r - s, f (b (s + j)) = D + g (b' j) := fun j hj => by
              simp [f, not_lt.mpr ((ha_ge (s + j) (by omega) (by omega)).trans
                (hab.shape.le (s + j) (by omega))), b']
            rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
            · -- Subcase 2a: `s = 0` (`D ≤ a 0`)
              have hE_down : E r a' b' := by
                have hE_congr : E r (fun j => D + a' j) (fun j => D + b' j) :=
                  hab.congr (fun j hj => by rw [ha'_add j (by omega), hs0, Nat.zero_add])
                            (fun j hj => by rw [hb'_add j (by omega), hs0, Nat.zero_add])
                exact (ih (b' r) (by simpa [b', hs0] using hbr_sub_lt) r a' b' rfl).mp hE_congr
              have hE_g : E r (g ∘ a') (g ∘ b') :=
                rg.keep r a' b' hE_down (fun j hj =>
                  ⟨hsub_mem (a (s + j)) (by simpa [hs0] using (inF' j hj).1) (ha_ge (s + j) (by omega) (by omega)),
                   hsub_mem (b (s + j)) (by simpa [hs0] using (inF' j hj).2)
                     ((ha_ge (s + j) (by omega) (by omega)).trans (hab.shape.le (s + j) (by omega)))⟩)
              have hgbr_lt : g (b' r) < top := by
                have hmem : b' r ∈ F :=
                  hsub_mem (b (s + r)) (by simpa [hs0] using (inF' r le_rfl).2) (by simpa [hs0] using hDbr)
                exact hvm ▸ (rg.bound (b' r) hmem).trans_le (hE.shape.le m le_rfl)
              have hE_up := (ih (g (b' r)) hgbr_lt r (g ∘ a') (g ∘ b') rfl).mpr hE_g
              refine hE_up.congr (fun j hj => ?_) (fun j hj => ?_)
              · simpa [Function.comp_apply, hs0] using (hfa_ge j (by omega)).symm
              · simpa [Function.comp_apply, hs0] using (hfb_ge j (by omega)).symm
            · rcases has_ge.eq_or_lt with has_eq | has_lt
              · -- Subcase 2b: `0 < s` and `D = a s`
                have htail : E (r - s) (fun j => a (s + j)) (fun j => b (s + j)) :=
                  E_raise_prefix_eq_of_cut hCut hs_le hab has_eq.symm
                have hE_congr : E (r - s) (fun j => D + a' j) (fun j => D + b' j) :=
                  htail.congr (fun j hj => (ha'_add j hj).symm) (fun j hj => (hb'_add j hj).symm)
                have hE_down : E (r - s) a' b' :=
                  (ih (b' (r - s)) (by simpa [b', hsr] using hbr_sub_lt) (r - s) a' b' rfl).mp hE_congr
                have hE_g : E (r - s) (g ∘ a') (g ∘ b') :=
                  rg.keep (r - s) a' b' hE_down (fun j hj =>
                    ⟨hsub_mem (a (s + j)) (inF' (s + j) (by omega)).1 (ha_ge (s + j) (by omega) (by omega)),
                     hsub_mem (b (s + j)) (inF' (s + j) (by omega)).2
                       ((ha_ge (s + j) (by omega) (by omega)).trans (hab.shape.le (s + j) (by omega)))⟩)
                have hgbr_lt : g (b' (r - s)) < top := by
                  have hmem : b' (r - s) ∈ F :=
                    hsub_mem (b (s + (r - s))) (inF' (s + (r - s)) (by omega)).2 (by simpa [hsr] using hDbr)
                  exact hvm ▸ (rg.bound (b' (r - s)) hmem).trans_le (hE.shape.le m le_rfl)
                have hE_up := (ih (g (b' (r - s))) hgbr_lt (r - s) (g ∘ a') (g ∘ b') rfl).mpr hE_g
                have hprep := E_param_prefix s (p := a)
                  (fun i j hij hjs => hab.shape.left i j hij (hjs.le.trans hs_le))
                  (fun i hi => (ha_lt i hi).trans_le le_self_add)
                  hE_up
                rw [hsr] at hprep
                refine hprep.congr (fun i hi => ?_) (fun i hi => ?_)
                · dsimp only [Function.comp_apply]
                  split_ifs with his
                  · simp [f, if_pos (ha_lt i his)]
                  · have hsi : s ≤ i := not_lt.mp his
                    have heq := hfa_ge (i - s) (by omega)
                    have his_add : s + (i - s) = i := by omega
                    simpa [his_add] using heq.symm
                · dsimp only [Function.comp_apply]
                  split_ifs with his
                  · simp [f, ← hab_eq i his, if_pos (ha_lt i his)]
                  · have hsi : s ≤ i := not_lt.mp his
                    have heq := hfb_ge (i - s) (by omega)
                    have his_add : s + (i - s) = i := by omega
                    simpa [his_add] using heq.symm
              · -- Subcase 2c: `0 < s` and `D < a s`
                have htail : E (r - s + 1) (cons D (fun j => a (s + j))) (cons D (fun j => b (s + j))) :=
                  E_raise_prefix_lt_of_cutSucc hCut hs_le hab has_lt
                have hE_congr : E (r - s + 1) (fun j => D + cons 0 a' j) (fun j => D + cons 0 b' j) :=
                  htail.congr
                    (fun j hj => by cases j with | zero => simp [cons] | succ j => simp [cons, ha'_add j (by omega)])
                    (fun j hj => by cases j with | zero => simp [cons] | succ j => simp [cons, hb'_add j (by omega)])
                have hE_down : E (r - s + 1) (cons 0 a') (cons 0 b') :=
                  (ih (cons 0 b' (r - s + 1)) (by simpa [cons, b', hsr] using hbr_sub_lt)
                    (r - s + 1) (cons 0 a') (cons 0 b') rfl).mp hE_congr
                have hE_g : E (r - s + 1) (g ∘ cons 0 a') (g ∘ cons 0 b') :=
                  rg.keep (r - s + 1) (cons 0 a') (cons 0 b') hE_down (fun j hj => by
                    cases j with
                    | zero => exact ⟨Finset.mem_insert_self 0 _, Finset.mem_insert_self 0 _⟩
                    | succ j =>
                      exact ⟨hsub_mem (a (s + j)) (inF' (s + j) (by omega)).1 (ha_ge (s + j) (by omega) (by omega)),
                             hsub_mem (b (s + j)) (inF' (s + j) (by omega)).2
                               ((ha_ge (s + j) (by omega) (by omega)).trans (hab.shape.le (s + j) (by omega)))⟩)
                have hgbr_lt : (g ∘ cons 0 b') (r - s + 1) < top := by
                  have hmem : b' (r - s) ∈ F :=
                    hsub_mem (b (s + (r - s))) (inF' (s + (r - s)) (by omega)).2 (by simpa [hsr] using hDbr)
                  simpa [Function.comp_apply, cons] using
                    hvm ▸ (rg.bound (b' (r - s)) hmem).trans_le (hE.shape.le m le_rfl)
                have hE_up := (ih ((g ∘ cons 0 b') (r - s + 1)) hgbr_lt
                  (r - s + 1) (g ∘ cons 0 a') (g ∘ cons 0 b') rfl).mpr hE_g
                have hprep := E_param_prefix s (p := a)
                  (fun i j hij hjs => hab.shape.left i j hij (hjs.le.trans hs_le))
                  (fun i hi => by
                    simpa [Function.comp_apply, cons, hg0] using ha_lt i hi)
                  hE_up
                have hsr1 : s + (r - s + 1) = r + 1 := by omega
                rw [hsr1] at hprep
                have hdrop := E_drop_at hs_pos hs_le hprep
                refine hdrop.congr (fun i hi => ?_) (fun i hi => ?_)
                · dsimp only [Function.comp_apply]
                  by_cases his : i < s
                  · simp [his, f, if_pos (ha_lt i his)]
                  · have hsi : s ≤ i := not_lt.mp his
                    have hnot : ¬ (i + 1 < s) := by omega
                    have hsub1 : i + 1 - s = (i - s) + 1 := by omega
                    have his_add : s + (i - s) = i := by omega
                    simp only [his, hnot, ↓reduceIte, hsub1, cons]
                    simpa [his_add] using (hfa_ge (i - s) (by omega)).symm
                · dsimp only [Function.comp_apply]
                  by_cases his : i < s
                  · simp [his, f, ← hab_eq i his, if_pos (ha_lt i his)]
                  · have hsi : s ≤ i := not_lt.mp his
                    have hnot : ¬ (i + 1 < s) := by omega
                    have hsub1 : i + 1 - s = (i - s) + 1 := by omega
                    have his_add : s + (i - s) = i := by omega
                    simp only [his, hnot, ↓reduceIte, hsub1, cons]
                    simpa [his_add] using (hfb_ge (i - s) (by omega)).symm
  exact fun m u v => hmain (v m) m u v rfl

/-! ## Section 4: Concrete `CutLowerData` witnesses, Core Commutation, and Exact `stepCore` -/

theorem cutLowerData_one : CutLowerData (1 : Ord0) where
  pinnedDownIn := by
    intro x hx
    have hx0 : x = 0 := Order.lt_one_iff.mp hx
    subst hx0
    refine ⟨0, ∅, 0, ⟨⟨fun _ => 0, ⟨fun i j h => by omega, by simp⟩, rfl⟩,
      fun w _ => zero_le⟩, fun _ => 0, ⟨fun i j h => by omega, by simp⟩, rfl,
      zero_lt_one⟩
  eqBelowTop := by
    intro n x y hE hyn i hi
    have hy0 : y n = 0 := Order.lt_one_iff.mp hyn
    exact (not_lt_zero (hy0 ▸ hE.shape.right i n hi le_rfl)).elim
  lowerBelow := by
    intro n x y hE hyn r hr _ _ _ _ _
    have hy0 : y n = 0 := Order.lt_one_iff.mp hyn
    have hn0 : n = 0 := by
      by_contra hne
      exact not_lt_zero (hy0 ▸ hE.shape.right 0 n (Nat.pos_of_ne_zero hne) le_rfl)
    have hr0 : r = 0 := by omega
    subst hr0
    exact hE.congr (fun _ _ => by simp [replacePrefix]) (fun _ _ => by simp [replacePrefix])

theorem cutLowerData_nat_succ : ∀ n : ℕ, CutLowerData ((n : Ord0) + 1)
  | 0 => by simpa using cutLowerData_one
  | n + 1 => by
      simpa [Nat.cast_succ] using cutLowerData_succ (cutLowerData_nat_succ n)

private lemma nat_le_of_strictMono {k : ℕ} {w : Fin (k + 1) → Ord0} (hw : StrictMono w) :
    ∀ i : Fin (k + 1), (i.1 : Ord0) ≤ w i := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact zero_le
  | succ i ih =>
    have hlt : w ⟨i, by omega⟩ < w ⟨i + 1, hi⟩ := hw (by simp [Fin.lt_def])
    have hle : (i : Ord0) ≤ w ⟨i, by omega⟩ := ih (by omega)
    simpa [Nat.cast_succ] using Order.succ_le_of_lt (hle.trans_lt hlt)

private lemma omega_le_of_proper_reach {a b : Ord0} (h : Reach a b) (hab : a < b) : ω ≤ a := by
  by_contra hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (not_le.mp hlt)
  cases n with
  | zero =>
    exact ne_of_lt hab (reach_zero_eq h).symm
  | succ n =>
    have hcov : (n : Ord0) ⋖ ((n + 1 : ℕ) : Ord0) := by
      rw [Nat.cast_succ]
      exact covBy_add_one (n : Ord0)
    exact not_covBy_of_proper_reach h hab hcov

private lemma omega_add_two_lt_eps0 : (ω + 1 + 1 : Ord0) < eps0 := by
  have hω : (ω : Ord0) < eps0 := by
    have h1 : (ω : Ord0) = omegaTower 1 := by simp [omegaTower]
    rw [h1]
    exact omegaTower_lt_eps0 1
  have hlim : Order.IsSuccLimit eps0 := by
    rw [← omega_opow_eps0]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_pos.ne'
  have hω1 : (ω + 1 : Ord0) < eps0 := by
    simpa [Order.succ_eq_add_one] using hlim.succ_lt hω
  simpa [Order.succ_eq_add_one] using hlim.succ_lt hω1

private def reachPairDem : PosDemand 2 :=
  {⟨⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩}

private lemma realizes_reachPairDem_iff (v : Fin 2 → Ord0) :
    Realizes reachPairDem v ↔ v 0 < v 1 ∧ Reach (v 0) (v 1) := by
  constructor
  · rintro ⟨hmono, hrows⟩
    refine ⟨hmono (by decide : (0 : Fin 2) < 1), ?_⟩
    have hE := hrows ⟨⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩
      (Finset.mem_singleton_self _)
    exact hE.congr
      (fun j hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp [padIdx])
      (fun j hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp [padIdx])
  · rintro ⟨hlt, hreach⟩
    refine ⟨fun a b hab => ?_, fun req hreq => ?_⟩
    · fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hlt
    · obtain rfl := Finset.mem_singleton.mp hreq
      exact hreach.congr
        (fun j hj => by obtain rfl : j = 0 := (by omega); simp [padIdx])
        (fun j hj => by obtain rfl : j = 0 := (by omega); simp [padIdx])

theorem cutLowerData_omega_add_two : CutLowerData (ω + 1 + 1 : Ord0) where
  pinnedDownIn := by
    intro x hx
    rcases lt_or_ge x ω with hxω | hωx
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hxω
      let v : Fin (n + 1) → Ord0 := fun i => (i.1 : Ord0)
      have hv_real : Realizes (∅ : PosDemand (n + 1)) v :=
        ⟨fun a b hab => by simpa [v] using hab, by simp⟩
      have hlc : LeastCoord (∅ : PosDemand (n + 1)) (Fin.last n) (n : Ord0) :=
        ⟨⟨v, hv_real, by simp [v]⟩, fun w hw => nat_le_of_strictMono hw.1 (Fin.last n)⟩
      have hlt_top : v (Fin.last n) < ω + 1 + 1 :=
        (Ordinal.natCast_lt_omega0 n).trans
          ((lt_add_one (ω : Ord0)).trans (lt_add_one (ω + 1 : Ord0)))
      exact ⟨n, ∅, Fin.last n, hlc, v, hv_real, by simp [v], hlt_top⟩
    · have hx' : x < Order.succ (ω + 1 : Ord0) := by simpa [Order.succ_eq_add_one] using hx
      rcases (Order.le_of_lt_succ hx').eq_or_lt with rfl | hlt
      · -- `x = ω + 1`
        have hv_real : Realizes reachPairDem ![ω, ω + 1] :=
          (realizes_reachPairDem_iff _).mpr ⟨lt_add_one ω, JointPinsCoreHardWalls.reach_omega_succ⟩
        have hlc : LeastCoord reachPairDem (Fin.last 1) (ω + 1) := by
          refine ⟨⟨![ω, ω + 1], hv_real, rfl⟩, fun w hw => ?_⟩
          obtain ⟨hltw, hreach⟩ := (realizes_reachPairDem_iff w).mp hw
          exact Order.succ_le_of_lt ((omega_le_of_proper_reach hreach hltw).trans_lt hltw)
        exact ⟨1, reachPairDem, Fin.last 1, hlc, ![ω, ω + 1], hv_real, rfl, lt_add_one (ω + 1 : Ord0)⟩
      · -- `x = ω`
        have hlt' : x < Order.succ (ω : Ord0) := by simpa [Order.succ_eq_add_one] using hlt
        have hx_eq : x = ω := le_antisymm (Order.le_of_lt_succ hlt') hωx
        subst hx_eq
        have hv_real : Realizes reachPairDem ![ω, ω + 1] :=
          (realizes_reachPairDem_iff _).mpr ⟨lt_add_one ω, JointPinsCoreHardWalls.reach_omega_succ⟩
        have hlc : LeastCoord reachPairDem 0 ω := by
          refine ⟨⟨![ω, ω + 1], hv_real, rfl⟩, fun w hw => ?_⟩
          obtain ⟨hltw, hreach⟩ := (realizes_reachPairDem_iff w).mp hw
          exact omega_le_of_proper_reach hreach hltw
        exact ⟨1, reachPairDem, 0, hlc, ![ω, ω + 1], hv_real, rfl, lt_add_one (ω + 1 : Ord0)⟩
  eqBelowTop := fun n x y hE hyn i hi =>
    cutLowerData_eps0.eqBelowTop n x y hE (hyn.trans omega_add_two_lt_eps0) i hi
  lowerBelow := fun n x y hE hyn r hr hfix q hqmono hqB hqle =>
    cutLowerData_eps0.lowerBelow n x y hE (hyn.trans omega_add_two_lt_eps0) r hr hfix q hqmono
      (fun i hi => (hqB i hi).trans omega_add_two_lt_eps0) hqle

theorem shiftIsoE_one : ShiftIsoE (1 : Ord0) := by
  simpa using shiftIsoE_of_cutLowerData_succ (D₀ := 0) (by simpa using cutLowerData_one)

theorem shiftIsoE_nat_succ (n : ℕ) : ShiftIsoE ((n : Ord0) + 1) :=
  shiftIsoE_of_cutLowerData_succ (cutLowerData_nat_succ n)

theorem shiftIsoE_omega_add_two : ShiftIsoE (ω + 1 + 1 : Ord0) :=
  shiftIsoE_of_cutLowerData_succ cutLowerData_omega_add_two

/-- **Core Shift Commutation:**
For any `D` with `ShiftIsoE D`, `Core (D + c) ↔ Core c` for every ordinal `c`. -/
theorem core_add_iff_of_shiftIsoE {D : Ord0} (hD : ShiftIsoE D) (c : Ord0) :
    Core (D + c) ↔ Core c := by
  constructor
  · intro hDc b hcb
    have hlt : D + c < D + b := add_lt_add_l hcb
    exact (hD 0 (fun _ => c) (fun _ => b)).mp (hDc (D + b) hlt)
  · intro hc b hDcb
    have hDb : D ≤ b := le_self_add.trans hDcb.le
    have hcb : c < b - D := by
      rw [← add_lt_add_iff_left D, Ordinal.add_sub_cancel_of_le hDb]
      exact hDcb
    have hreach := (hD 0 (fun _ => c) (fun _ => b - D)).mpr (hc (b - D) hcb)
    exact hreach.congr (fun _ _ => rfl) (fun _ _ => Ordinal.add_sub_cancel_of_le hDb)

/-- **Core Additive Principality:**
For any `D` with `ShiftIsoE D` and `D < C_E`, `D + C_E = C_E`. -/
theorem add_coreLimit_eq_of_shiftIsoE {D : Ord0} (hD : ShiftIsoE D)
    (hDC : D < coreLimit ordinal_omegaRegular) :
    D + coreLimit ordinal_omegaRegular = coreLimit ordinal_omegaRegular := by
  set C := coreLimit ordinal_omegaRegular
  refine le_antisymm ?_ le_add_self
  by_contra hlt
  have hC_lt : C < D + C := not_le.mp hlt
  let c : Ord0 := C - D
  have hDc : D + c = C := Ordinal.add_sub_cancel_of_le hDC.le
  have hc_lt : c < C := by
    rw [← add_lt_add_iff_left D, hDc]
    exact hC_lt
  have hcore_c : Core c :=
    (core_add_iff_of_shiftIsoE hD c).mp (hDc ▸ coreLimit_isCore ordinal_omegaRegular)
  exact not_lt.mpr (coreLimit_least ordinal_omegaRegular hcore_c) hc_lt

/-- **Lower bound on `stepCore` at any `ShiftIsoE` successor (no `CutLowerData` needed):**
For any `D₀` with `ShiftIsoE (D₀ + 1)`, `(D₀ + 1) + S_E ≤ (stepCore (D₀ + 1)).1`. -/
theorem add_stageOne_le_stepCore_of_shiftIsoE {D₀ : Ord0} (hS : ShiftIsoE (D₀ + 1))
    (hcnt : (Set.Iio (D₀ + 1)).Countable) :
    (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 ≤
      (stepCore ordinal_omegaRegular (D₀ + 1) hcnt).1 := by
  let D : Ord0 := D₀ + 1
  set S := (iterCore ordinal_omegaRegular 1).1
  set sc := (stepCore ordinal_omegaRegular D hcnt).1
  by_contra hlt
  have hsc_lt : sc < D + S := not_le.mp hlt
  have hD_le_sc : D ≤ sc := le_stepCore ordinal_omegaRegular D hcnt
  have hsub_lt : sc - D < S := sub_lt_of_lt_add hD_le_sc hsc_lt
  have hmem_Iio : sc - D ∈ Set.Iio S := hsub_lt
  rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular] at hmem_Iio
  obtain ⟨⟨k, P⟩, t, ht, hle_t⟩ := Set.mem_iUnion.mp hmem_Iio
  -- Build `q : ParamDemand D (k + 2)` pinning coordinate `0` to `D₀` and shifting `P` to `1..k+1`.
  let qPin : Fin (k + 2) → Option (Set.Iio D) :=
    Fin.cons (some ⟨D₀, Order.lt_succ D₀⟩) (fun _ => none)
  let qDem : PosDemand (k + 2) :=
    P.image fun req => ⟨req.1.castSucc, fun j => (req.2.1 j).succ, fun j => (req.2.2 j).succ⟩
  let q : ParamDemand D (k + 2) := ⟨qPin, qDem⟩
  have hltp : LeastTopParam q (D + t) := by
    constructor
    · obtain ⟨v, hv, hvt⟩ := ht.1
      let w : Fin (k + 2) → Ord0 := Fin.cons D₀ (fun i => D + v i)
      refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, by simpa [w] using congrArg (D + ·) hvt⟩
      · intro a b hab
        refine Fin.cases (motive := fun a => ∀ b, a < b → w a < w b) ?_ (fun a' => ?_) a b hab
        · intro b hb
          refine Fin.cases (motive := fun b => 0 < b → w 0 < w b)
            (fun h => absurd h (lt_irrefl _)) (fun b' _ => ?_) b hb
          simp only [w, Fin.cons_zero, Fin.cons_succ]
          exact (Order.lt_succ D₀).trans_le le_self_add
        · intro b hb
          refine Fin.cases (motive := fun b => a'.succ < b → w a'.succ < w b)
            (fun h => absurd h (not_lt.mpr (Fin.zero_le _))) (fun b' h => ?_) b hb
          simp only [w, Fin.cons_succ]
          exact add_lt_add_l (hv.1 (Fin.succ_lt_succ_iff.mp h))
      · intro req' hreq'
        obtain ⟨req, hreq, rfl⟩ := Finset.mem_image.mp hreq'
        have hrow := (hS req.1.1 _ _).mpr (hv.2 req hreq)
        refine hrow.congr (fun j hj => ?_) (fun j hj => ?_)
        · simp only [padIdx, Fin.val_castSucc, dif_pos (Nat.lt_succ_of_le hj), w, Fin.cons_succ, D]
        · simp only [padIdx, Fin.val_castSucc, dif_pos (Nat.lt_succ_of_le hj), w, Fin.cons_succ, D]
      · intro i p hip
        refine Fin.cases (motive := fun i => q.1 i = some p → w i = p.1) ?_ (fun i' => ?_) i hip
        · intro h
          simp only [q, qPin, Fin.cons_zero, Option.some.injEq] at h
          subst h
          simp [w]
        · intro h
          simp [q, qPin] at h
    · intro w hw
      have hw0 : w 0 = D₀ := hw.2 0 ⟨D₀, Order.lt_succ D₀⟩ (by simp [q, qPin])
      have hD_le : ∀ i : Fin (k + 1), D ≤ w i.succ := fun i =>
        Order.succ_le_of_lt (hw0 ▸ hw.1.1 (Fin.succ_pos i))
      let v : Fin (k + 1) → Ord0 := fun i => w i.succ - D
      have hv_real : Realizes P v := by
        refine ⟨fun a b hab => sub_lt_sub_of_le_of_lt (hD_le a) (hw.1.1 (Fin.succ_lt_succ_iff.mpr hab)),
          fun req hreq => ?_⟩
        have hmem : (⟨req.1.castSucc, fun j => (req.2.1 j).succ, fun j => (req.2.2 j).succ⟩ :
            RowReq (k + 2)) ∈ qDem := Finset.mem_image.mpr ⟨req, hreq, rfl⟩
        have hrow := hw.1.2 _ hmem
        have hrow' : E req.1.1 (fun j => D + padIdx v (v 0) req.2.1 j)
                               (fun j => D + padIdx v (v 0) req.2.2 j) :=
          hrow.congr
            (fun j hj => by
              simp only [Fin.val_castSucc] at hj
              simp only [padIdx, Fin.val_castSucc, dif_pos (Nat.lt_succ_of_le hj), v]
              exact (Ordinal.add_sub_cancel_of_le (hD_le _)).symm)
            (fun j hj => by
              simp only [Fin.val_castSucc] at hj
              simp only [padIdx, Fin.val_castSucc, dif_pos (Nat.lt_succ_of_le hj), v]
              exact (Ordinal.add_sub_cancel_of_le (hD_le _)).symm)
        exact (hS req.1.1 _ _).mp hrow'
      have ht_le : t ≤ v (Fin.last k) := ht.2 v hv_real
      have hadd := add_le_add_l (D := D) ht_le
      dsimp only [v] at hadd
      rw [Ordinal.add_sub_cancel_of_le (hD_le (Fin.last k))] at hadd
      exact hadd
  have hmem_sc : sc ∈ stepCoreSet D := by
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨k + 1, q⟩, D + t, hltp, ?_⟩)
    rw [← Ordinal.add_sub_cancel_of_le hD_le_sc]
    exact add_le_add_l hle_t
  exact lt_irrefl sc (leastStrictBound_gt ordinal_omegaRegular (stepCoreSet_countable hcnt) sc hmem_sc)

/-- **Exact `stepCore` Formula and Additive Principality of `S_E` under `CutLowerData (D₀ + 1)`:**
For every `D₀` with `CutLowerData (D₀ + 1)`:
1. `(D₀ + 1) + S_E = S_E`, and
2. `(stepCore ordinal_omegaRegular (D₀ + 1) hcnt).1 = (D₀ + 1) + S_E`. -/
theorem add_stageOne_eq_of_cutLowerData_succ {D₀ : Ord0} (hCut : CutLowerData (D₀ + 1)) :
    (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1 := by
  have hS_iso : ShiftIsoE (D₀ + 1) := shiftIsoE_of_cutLowerData_succ hCut
  have hle_S : D₀ + 1 ≤ (iterCore ordinal_omegaRegular 1).1 := by
    have hD0_lt : D₀ < (iterCore ordinal_omegaRegular 1).1 := by
      obtain ⟨k, P, i, hlc, w, hw, hwi, hwt⟩ := hCut.pinnedDownIn D₀ (Order.lt_succ D₀)
      obtain ⟨t, ht⟩ := exists_leastTop ⟨w, hw⟩
      obtain ⟨wt, hwt_real, hwt_eq⟩ := ht.1
      have hD0_le_t : D₀ ≤ t :=
        (hlc.2 wt hwt_real).trans ((hwt_real.1.monotone (Fin.le_last i)).trans_eq hwt_eq)
      rw [← Set.mem_Iio, Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
      exact Set.mem_iUnion.mpr ⟨⟨k, P⟩, t, ht, hD0_le_t⟩
    exact Order.succ_le_of_lt hD0_lt
  have hcnt : (Set.Iio (D₀ + 1)).Countable :=
    (iterCore ordinal_omegaRegular 1).2.mono (Set.Iio_subset_Iio hle_S)
  have h1 := add_stageOne_le_stepCore_of_shiftIsoE hS_iso hcnt
  have h2 := stepCore_eq_stageOne_of_le_cut ordinal_omegaRegular hCut hcnt le_rfl
  rw [h2] at h1
  exact le_antisymm h1 le_add_self

theorem stepCore_eq_add_stageOne_of_cutLowerData_succ {D₀ : Ord0} (hCut : CutLowerData (D₀ + 1))
    (hcnt : (Set.Iio (D₀ + 1)).Countable) :
    (stepCore ordinal_omegaRegular (D₀ + 1) hcnt).1 =
      (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 := by
  rw [stepCore_eq_stageOne_of_le_cut ordinal_omegaRegular hCut hcnt le_rfl,
    add_stageOne_eq_of_cutLowerData_succ hCut]

/-- Unconditional additive principality at `ω + 2` and below `ω²` for both `S_E` and `C_E`. -/
theorem omega_add_two_add_stageOne_eq :
    (ω + 1 + 1 : Ord0) + (iterCore ordinal_omegaRegular 1).1 =
      (iterCore ordinal_omegaRegular 1).1 :=
  add_stageOne_eq_of_cutLowerData_succ cutLowerData_omega_add_two

theorem mul_nat_omega_add_two_add_stageOne_eq (n : ℕ) :
    (ω + 1 + 1 : Ord0) * (n : Ord0) + (iterCore ordinal_omegaRegular 1).1 =
      (iterCore ordinal_omegaRegular 1).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one, add_assoc, omega_add_two_add_stageOne_eq, ih]

private lemma exists_nat_mul_omega_gt {α : Ord0} (hα : α < ω * ω) :
    ∃ n : ℕ, α < (ω : Ord0) * (n : Ord0) := by
  have hdiv : α / ω < ω := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hα
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
  refine ⟨n + 1, ?_⟩
  have h1 : α < ω * (α / ω + 1) := by
    simpa [Order.succ_eq_add_one] using Ordinal.lt_mul_succ_div α Ordinal.omega0_ne_zero
  rw [hn, ← Nat.cast_succ] at h1
  exact h1

theorem add_stageOne_eq_of_lt_omega_sq {α : Ord0} (hα : α < ω * ω) :
    α + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1 := by
  set S := (iterCore ordinal_omegaRegular 1).1
  refine le_antisymm ?_ le_add_self
  obtain ⟨n, hn⟩ := exists_nat_mul_omega_gt hα
  have hle1 : α ≤ (ω + 1 + 1 : Ord0) * (n : Ord0) :=
    hn.le.trans (mul_le_mul_left (le_trans (Order.lt_succ ω).le
      (lt_add_one (ω + 1 : Ord0)).le) (n : Ord0))
  exact (add_le_add_left hle1 S).trans_eq (mul_nat_omega_add_two_add_stageOne_eq n)

theorem omega_add_two_add_coreLimit_eq :
    (ω + 1 + 1 : Ord0) + coreLimit ordinal_omegaRegular = coreLimit ordinal_omegaRegular := by
  have hlt : (ω + 1 + 1 : Ord0) < coreLimit ordinal_omegaRegular := by
    have hS_pos : (0 : Ord0) < (iterCore ordinal_omegaRegular 1).1 :=
      (zero_le : (0 : Ord0) ≤ botElem ordinal_omegaRegular).trans_lt (botElem_lt_stageOne ordinal_omegaRegular)
    have h1 : (ω + 1 + 1 : Ord0) < (ω + 1 + 1 : Ord0) + (iterCore ordinal_omegaRegular 1).1 := by
      simpa using add_lt_add_l (D := (ω + 1 + 1 : Ord0)) hS_pos
    rw [omega_add_two_add_stageOne_eq] at h1
    exact h1.trans_le (iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1)
  exact add_coreLimit_eq_of_shiftIsoE shiftIsoE_omega_add_two hlt

theorem add_coreLimit_eq_of_lt_omega_sq {α : Ord0} (hα : α < ω * ω) :
    α + coreLimit ordinal_omegaRegular = coreLimit ordinal_omegaRegular := by
  set C := coreLimit ordinal_omegaRegular
  refine le_antisymm ?_ le_add_self
  have hstep : ∀ n : ℕ, (ω + 1 + 1 : Ord0) * (n : Ord0) + C = C := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, add_assoc, omega_add_two_add_coreLimit_eq, ih]
  obtain ⟨n, hn⟩ := exists_nat_mul_omega_gt hα
  have hle1 : α ≤ (ω + 1 + 1 : Ord0) * (n : Ord0) :=
    hn.le.trans (mul_le_mul_left (le_trans (Order.lt_succ ω).le
      (lt_add_one (ω + 1 : Ord0)).le) (n : Ord0))
  exact (add_le_add_left hle1 C).trans_eq (hstep n)

/-! ## Section 5: General Closure Law, Additive-Principality Criterion & Strict-Gap Criterion -/

/-- **Single-Parameter Additive-Principality Law (no `CutLowerData` needed):**
For ANY `D₀ < S_E` with `ShiftIsoE (D₀ + 1)`, if the single width-1 relation
`E 1 (D₀, S_E) (D₀, C_E)` holds, then `(D₀ + 1) + S_E = S_E`. -/
theorem add_stageOne_eq_of_shiftIsoE_and_E1 {D₀ : Ord0}
    (hD0 : D₀ < (iterCore ordinal_omegaRegular 1).1)
    (hS : ShiftIsoE (D₀ + 1))
    (hE1 : E 1 (cons D₀ (fun _ => (iterCore ordinal_omegaRegular 1).1))
               (cons D₀ (fun _ => coreLimit ordinal_omegaRegular))) :
    (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1 := by
  classical
  let D : Ord0 := D₀ + 1
  set S := (iterCore ordinal_omegaRegular 1).1
  set C := coreLimit ordinal_omegaRegular
  have hSC : S ≤ C := iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1
  have hD_lt_S : D < S := by
    have hle : D ≤ S := Order.succ_le_of_lt hD0
    rcases hle.eq_or_lt with heq | hlt
    · exfalso
      have hcovS : D₀ ⋖ S := heq ▸ covBy_add_one D₀
      exact stageOne_not_covBy ordinal_omegaRegular D₀ hcovS
    · exact hlt
  have hD_lt_C : D < C := hD_lt_S.trans_le hSC
  have hDC_eq : D + C = C := add_coreLimit_eq_of_shiftIsoE hS hD_lt_C
  refine le_antisymm ?_ le_add_self
  by_contra hlt
  have hS_lt : S < D + S := not_le.mp hlt
  have hsub_lt : S - D < S := sub_lt_of_lt_add hD_lt_S.le hS_lt
  have hmem_Iio : S - D ∈ Set.Iio S := hsub_lt
  rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular] at hmem_Iio
  obtain ⟨⟨k, P⟩, t, ht, hle_t⟩ := Set.mem_iUnion.mp hmem_Iio
  obtain ⟨v, hv, hvt⟩ := ht.1
  have ht_lt_S : t < S := by
    rw [← Set.mem_Iio, Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
    exact Set.mem_iUnion.mpr ⟨⟨k, P⟩, t, ht, le_rfl⟩
  have hDt_lt_C : D + t < C := by
    rw [← hDC_eq]
    exact add_lt_add_l (ht_lt_S.trans_le hSC)
  let w : Fin (k + 2) → Ord0 := Fin.cons D₀ (fun i => D + v i)
  have hw_mono : StrictMono w := by
    intro a b hab
    refine Fin.cases (motive := fun a => ∀ b, a < b → w a < w b) ?_ (fun a' => ?_) a b hab
    · intro b hb
      refine Fin.cases (motive := fun b => 0 < b → w 0 < w b)
        (fun h => absurd h (lt_irrefl _)) (fun b' _ => ?_) b hb
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      exact (Order.lt_succ D₀).trans_le le_self_add
    · intro b hb
      refine Fin.cases (motive := fun b => a'.succ < b → w a'.succ < w b)
        (fun h => absurd h (not_lt.mpr (Fin.zero_le _))) (fun b' h => ?_) b hb
      simp only [w, Fin.cons_succ]
      exact add_lt_add_l (hv.1 (Fin.succ_lt_succ_iff.mp h))
  let F : Finset Ord0 := Finset.univ.image w
  have hF_low : ∀ x ∈ F, x < (cons D₀ (fun _ => C)) 1 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hj_le : w j ≤ D + t := by
      have := hw_mono.monotone (Fin.le_last j)
      simpa [w, hvt] using this
    simpa [cons] using hj_le.trans_lt hDt_lt_C
  obtain ⟨f, rf⟩ := hE1.respond F hF_low
  have hfD0 : f D₀ = D₀ := by
    have hmem : D₀ ∈ F := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [w]⟩
    simpa [cons] using rf.pin 0 (Nat.zero_le 1) hmem
  have hD_le_fw : ∀ i : Fin (k + 1), D ≤ f (D + v i) := fun i => by
    have h0_mem : w 0 ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ 0)
    have hi_mem : w i.succ ∈ F := Finset.mem_image_of_mem w (Finset.mem_univ i.succ)
    have hlt_w : w 0 < w i.succ := hw_mono (Fin.succ_pos i)
    have hmono := rf.mono (w 0) h0_mem (w i.succ) hi_mem hlt_w
    simp only [w, Fin.cons_zero, Fin.cons_succ, hfD0] at hmono
    exact Order.succ_le_of_lt hmono
  let v' : Fin (k + 1) → Ord0 := fun i => f (D + v i) - D
  have hv'_real : Realizes P v' := by
    refine ⟨fun a b hab => sub_lt_sub_of_le_of_lt (hD_le_fw a)
      (rf.mono (w a.succ) (Finset.mem_image_of_mem w (Finset.mem_univ _))
        (w b.succ) (Finset.mem_image_of_mem w (Finset.mem_univ _))
        (hw_mono (Fin.succ_lt_succ_iff.mpr hab))),
      fun req hreq => ?_⟩
    have hrow_up : E req.1.1 (fun j => D + padIdx v (v 0) req.2.1 j)
                             (fun j => D + padIdx v (v 0) req.2.2 j) :=
      (hS req.1.1 _ _).mpr (hv.2 req hreq)
    have hrow_f := rf.keep req.1.1 _ _ hrow_up (fun j hj =>
      ⟨by
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hj)]
          exact Finset.mem_image.mpr ⟨(req.2.1 ⟨j, Nat.lt_succ_of_le hj⟩).succ, Finset.mem_univ _, by simp [w]⟩,
       by
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hj)]
          exact Finset.mem_image.mpr ⟨(req.2.2 ⟨j, Nat.lt_succ_of_le hj⟩).succ, Finset.mem_univ _, by simp [w]⟩⟩)
    have hrow_v' : E req.1.1 (fun j => D + padIdx v' (v' 0) req.2.1 j)
                             (fun j => D + padIdx v' (v' 0) req.2.2 j) :=
      hrow_f.congr
        (fun j hj => by
          simp only [Function.comp_apply, padIdx, dif_pos (Nat.lt_succ_of_le hj), v']
          exact (Ordinal.add_sub_cancel_of_le (hD_le_fw (req.2.1 ⟨j, Nat.lt_succ_of_le hj⟩))).symm)
        (fun j hj => by
          simp only [Function.comp_apply, padIdx, dif_pos (Nat.lt_succ_of_le hj), v']
          exact (Ordinal.add_sub_cancel_of_le (hD_le_fw (req.2.2 ⟨j, Nat.lt_succ_of_le hj⟩))).symm)
    exact (hS req.1.1 _ _).mp hrow_v'
  have ht_le_v' : t ≤ v' (Fin.last k) := ht.2 v' hv'_real
  have hDt_le : D + t ≤ f (D + t) := by
    have hadd := add_le_add_l (D := D) ht_le_v'
    dsimp only [v'] at hadd
    rw [Ordinal.add_sub_cancel_of_le (hD_le_fw (Fin.last k)), hvt] at hadd
    exact hadd
  have hbd : f (D + t) < S := by
    have hmem : D + t ∈ F :=
      Finset.mem_image.mpr ⟨Fin.last (k + 1), Finset.mem_univ _, by simp [w, hvt]⟩
    simpa [cons] using rf.bound (D + t) hmem
  have hS_le_Dt : S ≤ D + t := by
    rw [← Ordinal.add_sub_cancel_of_le hD_lt_S.le]
    exact add_le_add_l hle_t
  exact not_lt.mpr (hS_le_Dt.trans hDt_le) hbd

/-- **General Additive-Principality Criterion for `S_E = C_E`:**
If `S_E = C_E`, then `S_E` is additively principal above every `ShiftIsoE`-successor `< S_E`. -/
theorem stageOne_eq_coreLimit_imp_add_principal_of_shiftIsoE
    (heq : (iterCore ordinal_omegaRegular 1).1 = coreLimit ordinal_omegaRegular)
    {D₀ : Ord0} (hD0 : D₀ < (iterCore ordinal_omegaRegular 1).1) (hS : ShiftIsoE (D₀ + 1)) :
    (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1 := by
  have hE1 : E 1 (cons D₀ (fun _ => (iterCore ordinal_omegaRegular 1).1))
                 (cons D₀ (fun _ => coreLimit ordinal_omegaRegular)) :=
    (JointPinsStageOneParamThreshold.stageOne_eq_coreLimit_iff_forall_E1 ordinal_omegaRegular).mp
      heq D₀ hD0
  exact add_stageOne_eq_of_shiftIsoE_and_E1 hD0 hS hE1

/-- **General Strict-Gap Criterion for `S_E < C_E`:**
If there exists ANY `D₀ < S_E` with `ShiftIsoE (D₀ + 1)` and `S_E < (D₀ + 1) + S_E`,
then `S_E < C_E`. -/
theorem stageOne_lt_coreLimit_of_shiftIsoE_non_principal
    (h : ∃ D₀ < (iterCore ordinal_omegaRegular 1).1,
      ShiftIsoE (D₀ + 1) ∧
      (iterCore ordinal_omegaRegular 1).1 < (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1) :
    (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular := by
  obtain ⟨D₀, hD0, hS, hlt⟩ := h
  have hle : (iterCore ordinal_omegaRegular 1).1 ≤ coreLimit ordinal_omegaRegular :=
    iterCore_le_core ordinal_omegaRegular (coreLimit_isCore _) 1
  exact lt_of_le_of_ne hle fun heq =>
    ne_of_lt hlt (stageOne_eq_coreLimit_imp_add_principal_of_shiftIsoE heq hD0 hS).symm

/-- **Gap Dichotomy on `E`:**
If `S_E < C_E`, then either:
- (Additive-principality failure) some `D₀ < S_E` with `ShiftIsoE (D₀ + 1)` satisfies
  `S_E < (D₀ + 1) + S_E`, OR
- (`ShiftIsoE`-successor desert) `S_E` absorbs every `ShiftIsoE`-successor below it, and
  there exists a failing parameter `p < S_E` (`¬ E 1 (p, S_E) (p, C_E)`) strictly above every
  `CutLowerData` cut `B` (in particular `ε₀ ≤ p`). -/
theorem shiftIsoE_gap_dichotomy
    (hgap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    (∃ D₀ < (iterCore ordinal_omegaRegular 1).1,
      ShiftIsoE (D₀ + 1) ∧
      (iterCore ordinal_omegaRegular 1).1 < (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1) ∨
    ((∀ D₀ < (iterCore ordinal_omegaRegular 1).1, ShiftIsoE (D₀ + 1) →
        (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1) ∧
     ∃ p < (iterCore ordinal_omegaRegular 1).1,
       ¬ E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
             (cons p (fun _ => coreLimit ordinal_omegaRegular)) ∧
       ∀ B : Ord0, CutLowerData B → B ≤ p) := by
  by_cases hex : ∃ D₀ < (iterCore ordinal_omegaRegular 1).1,
      ShiftIsoE (D₀ + 1) ∧
      (iterCore ordinal_omegaRegular 1).1 < (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1
  · exact Or.inl hex
  · refine Or.inr ⟨?_, ?_⟩
    · intro D₀ hD0 hS
      have hle : (D₀ + 1) + (iterCore ordinal_omegaRegular 1).1 ≤ (iterCore ordinal_omegaRegular 1).1 :=
        not_lt.mp fun hlt => hex ⟨D₀, hD0, hS, hlt⟩
      exact le_antisymm hle le_add_self
    · have hnot : ¬ ∀ p < (iterCore ordinal_omegaRegular 1).1,
          E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
              (cons p (fun _ => coreLimit ordinal_omegaRegular)) := by
        intro hall
        exact ne_of_lt hgap
          ((JointPinsStageOneParamThreshold.stageOne_eq_coreLimit_iff_forall_E1
            ordinal_omegaRegular).mpr hall)
      push Not at hnot
      obtain ⟨p, hp, hfail⟩ := hnot
      refine ⟨p, hp, hfail, fun B hB => le_of_not_gt fun hpB => ?_⟩
      exact hfail (stageOne_E1_coreLimit_of_cut ordinal_omegaRegular hB hpB)

#print axioms cutLowerData_succ
#print axioms E_raise_prefix_eq_of_cut
#print axioms E_raise_prefix_lt_of_cutSucc
#print axioms shiftIsoE_of_cutLowerData_succ
#print axioms shiftIsoE_omega_add_two
#print axioms core_add_iff_of_shiftIsoE
#print axioms add_coreLimit_eq_of_shiftIsoE
#print axioms add_stageOne_le_stepCore_of_shiftIsoE
#print axioms add_stageOne_eq_of_cutLowerData_succ
#print axioms stepCore_eq_add_stageOne_of_cutLowerData_succ
#print axioms add_stageOne_eq_of_lt_omega_sq
#print axioms add_coreLimit_eq_of_lt_omega_sq
#print axioms add_stageOne_eq_of_shiftIsoE_and_E1
#print axioms stageOne_eq_coreLimit_imp_add_principal_of_shiftIsoE
#print axioms stageOne_lt_coreLimit_of_shiftIsoE_non_principal
#print axioms shiftIsoE_gap_dichotomy

end LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift

