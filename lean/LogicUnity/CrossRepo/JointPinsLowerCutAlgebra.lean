import LogicUnity.CrossRepo.JointPinsCutClosureAlgebra
import LogicUnity.CrossRepo.JointPinsOpusLowerCut
import LogicUnity.CrossRepo.JointPinsOpusLowerToRestart
import LogicUnity.CrossRepo.JointPinsOpusMovingRow

/-!
# JOINTPINS (`E`-Side): `LowerCut` Closure Algebra and Unconditional ZFC `LowerCut (ε₀ · ω + 3)` & `((ε₀ · ω + 3) * ω)`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side):
*"Does the closure stop at stage one (`S_E = C_E`)?"*

`JointPinsOpusLowerCut` (`A-R1604`) showed that the `CutLowerData` engine never used its
`eqBelowTop` field, defining `LowerCut B` (`PinnedDownIn B` + `LowerBelow B`), while
`JointPinsOpusMovingRow` (and unconditionally in ZFC at `ε₀ · ω + 2`) showed that `CutLowerData B`
fails for all `B > ε₀`.

This module proves that the **entire** closure algebra of `JointPinsCutClosureAlgebra` survives
verbatim for `LowerCut` (never using `eqBelowTop`), and proves **`LowerCut (ε₀ · ω + 3)`**
unconditionally in ZFC — strictly separating `LowerCut` from `CutLowerData` in ZFC and
bootstrapping `LowerCut`, `RelCut`, `ShiftIsoE`, parameter closure, and `S_E`/`S_min`/`C_E`
absorption strictly above `ε₀`.

## Main results (all unconditional in ZFC)

1. **Full `LowerCut` Closure Algebra (`Section 1`):**
   - `hardWallE_of_lowerCut_succ`, `lowerCut_zero`, `lowerCut_mono_of_pinnedDownIn`,
     `lowerCut_iSup`, `lowerCut_iSup_nat`, `lowerCut_succ`.
   - `E_raise_prefix_eq_of_lowerCut`, `E_raise_prefix_lt_of_lowerCut_succ`.
   - `shiftIsoE_of_lowerCut_succ : LowerCut (H + 1) → ShiftIsoE (H + 1)`.
   - `lowerCut_add_of_succ : LowerCut (H + 1) → LowerCut B → LowerCut ((H + 1) + B)`.
   - `lowerCut_mul_nat_of_succ`, `lowerCut_mul_omega_of_succ`.
   - `relCut_add_of_lowerCut_succ`, `relCut_mul_omega_of_lowerCut_succ`.

2. **`LowerCut`-Absorption and `ω`-Bootstrapping for `S_E`, `S_min`, and `C_E` (`Section 2`):**
   - `add_lt_stageOne_of_lowerCut_succ`, `add_stageOne_eq_of_lowerCut_succ`,
     `mul_omega_le_stageOne_of_lowerCut_succ`.
   - `add_lt_coordMinBound_of_lowerCut_succ`, `add_coordMinBound_eq_of_lowerCut_succ`,
     `mul_omega_le_coordMinBound_of_lowerCut_succ`.
   - `add_leastCore_eq_of_lowerCut_succ`.

3. **Unconditional ZFC Proof of `LowerCut (ε₀ · ω + 3)` (`Section 3`):**
   - `pinnedDownIn_eps0_mul_omega_add_three : PinnedDownIn (eps0 * ω + 3)` (including pinning of
     all intermediate ordinals `ε₀ · q + r` with `q ≥ 1, 0 < r < ε₀`).
   - `not_E_moving_below_eps0_mul_omega`: no row `E (k + 1) x y` with `y k = ε₀ · ω + 1`,
     `y (k + 1) = ε₀ · ω + 2` can have `x k < ε₀ · ω`.
   - `lowerBelow_eps0_mul_omega_add_three : LowerBelow (eps0 * ω + 3)`.
   - `lowerCut_eps0_mul_omega_add_three : LowerCut (eps0 * ω + 3)`.

4. **Unconditional ZFC Consequences Above `ε₀` (`Section 4`):**
   - `relCut_eps0_mul_omega_add_three`, `shiftIsoE_eps0_mul_omega_add_three`.
   - `lowerCut_eps0_mul_omega_add_three_mul_omega : LowerCut ((eps0 * ω + 3) * ω)`,
     `relCut_eps0_mul_omega_add_three_mul_omega : RelCut ((eps0 * ω + 3) * ω)`.
   - `lowerCut_strictly_stronger_than_cutLowerData`:
     `LowerCut (eps0 * ω + 3) ∧ ¬ CutLowerData (eps0 * ω + 3)`.
   - `eps0_mul_omega_add_three_mul_omega_le_stageOne : (eps0 * ω + 3) * ω ≤ S_E`.
   - `add_stageOne_eq_eps0_mul_omega_add_three`, `add_coordMinBound_eq_eps0_mul_omega_add_three`,
     `add_leastCore_eq_eps0_mul_omega_add_three`.
   - `leastTopParam_lt_stageOne_of_lt_mul_omega`: parameter closure below `(ε₀ · ω + 3) * ω`.
-/

namespace LogicUnity.CrossRepo.JointPinsLowerCutAlgebra

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
  (pinnedDownIn_eps0 E_lower_below_eps0 cutLowerData_eps0
   ordinal_eq_of_le_eps0 ordinal_eq_of_x_lt_eps0 not_eq_of_R1_preserving
   exists_isominimal_below exists_pointwiseLeast_coord_of_lt_eps0 E_of_reach_between)
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
  (not_pinnedBelowIn_of_reach eps0_ne_zero
   lt_eps0_mul_omega_iff eps0_mul_add_lt_iff eps0_mul_add_le_iff eps0_mul_add_eq_iff
   eps0_mul_nat_lt_eps0_mul_omega eps0_mul_nat_add_lt_eps0_mul_omega
   ReachSpec reachSpec_iff
   reach_lt_eps0_mul_omega_iff reach_eps0_mul_add_iff reach_eps0_mul_of_le
   E_succ_lt_eps0_mul_omega_iff reach_eps0_mul_omega reach_eps0_to_eps0_mul_omega
   E_eq_below_top_of_le_eps0_mul_omega eps0_mul_omega_lt_top_of_proper_move
   reach_eps0_mul_omega_iff E_succ_eps0_mul_omega_iff)
open LogicUnity.CrossRepo.JointPinsCoordMinClosure
open LogicUnity.CrossRepo.JointPinsCutClosureAlgebra
  (ShiftIsoE prepend E_prepend_prefix E_prepend_drop_head add_leastCore_eq_of_shiftIsoE)
open LogicUnity.CrossRepo.JointPinsOpusLowerCut
open LogicUnity.CrossRepo.JointPinsOpusRestart (RelCut)
open LogicUnity.CrossRepo.JointPinsOpusLowerToRestart (relCut_of_lowerCut)
open LogicUnity.CrossRepo.JointPinsOpusMovingRow (shiftRow shiftDemand row_of_realizes_shift)
open scoped Ordinal

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### Section 1: Full `LowerCut` Closure Algebra -/

section LowerCutAlgebra

private theorem reach_down {a b c : O} (h : Reach a c) (hab : a ≤ b) (hbc : b ≤ c) :
    Reach a b := by
  refine unfold_E.mpr ⟨⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => hab⟩,
    fun F low => ?_⟩
  obtain ⟨f, r⟩ := h.respond F (fun p hp => (low p hp).trans_le hbc)
  exact ⟨f, r.mono, r.fix, fun _ _ hb => absurd (low b hb) (lt_irrefl b), r.bound, r.keep⟩

/-- **Exact necessity at successor cuts:** `LowerCut (H + 1)` forces `HardWallE H`. -/
theorem hardWallE_of_lowerCut_succ {H : O} (hH : LowerCut (H + 1)) : HardWallE H := by
  intro a ha c hc hreach
  have hlt : a < H + 1 := Order.lt_add_one_iff.mpr ha
  have hle : H + 1 ≤ c := Order.add_one_le_iff.mpr hc
  have hreach' : Reach a (H + 1) := reach_down hreach hlt.le hle
  exact not_pinnedBelowIn_of_reach hreach' hlt (hH.pinnedDownIn a hlt)

/-- `LowerCut 0` holds vacuously. -/
theorem lowerCut_zero : LowerCut (0 : O) where
  pinnedDownIn _ ha := absurd ha (not_lt_of_ge zero_le)
  lowerBelow _ _ _ _ hy := absurd hy (not_lt_of_ge zero_le)

/-- Any cut `B₁ ≤ B₂` inheriting `lowerBelow` from `LowerCut B₂` needs only `PinnedDownIn B₁`. -/
theorem lowerCut_mono_of_pinnedDownIn {B₁ B₂ : O} (h12 : B₁ ≤ B₂)
    (hB₂ : LowerCut B₂) (hpin : PinnedDownIn B₁) : LowerCut B₁ where
  pinnedDownIn := hpin
  lowerBelow n x y hE hy r hr hfix q hqm hqB₁ hqle :=
    hB₂.lowerBelow n x y hE (hy.trans_le h12) r hr hfix q hqm
      (fun i hi => (hqB₁ i hi).trans_le h12) hqle

/-- **Directed-supremum closure of `LowerCut`:** if `f : ι → O` is a nonempty directed family of
`LowerCut` cuts, then `⨆ i, f i` satisfies `LowerCut`. -/
theorem lowerCut_iSup {ι : Type*} [Nonempty ι] [Small.{0} ι]
    (f : ι → O) (hdir : Directed (· ≤ ·) f) (hf : ∀ i, LowerCut (f i)) :
    LowerCut (⨆ i, f i) := by
  have hbdd : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := (lt_ciSup_iff hbdd).mp ha
    exact ((hf i).pinnedDownIn a hi).mono (le_ciSup hbdd i)
  · intro n x y hE hy r hr hfix q hqm hqB hqle
    obtain ⟨j₀, hj₀⟩ := (lt_ciSup_iff hbdd).mp hy
    have hex : ∀ m ≤ r, ∃ j : ι, y n < f j ∧ ∀ i < m, q i < f j := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨j₀, hj₀, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨j₁, hj₁y, hj₁q⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨j₂, hj₂⟩ := (lt_ciSup_iff hbdd).mp (hqB m hm)
        obtain ⟨j, h1j, h2j⟩ := hdir j₁ j₂
        refine ⟨j, hj₁y.trans_le h1j, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · exact (hj₁q i hilt).trans_le h1j
        · exact hj₂.trans_le h2j
    obtain ⟨j, hjy, hjq⟩ := hex r le_rfl
    exact (hf j).lowerBelow n x y hE hjy r hr hfix q hqm hjq hqle

/-- Monotone `ℕ`-sequence specialization of `lowerCut_iSup`. -/
theorem lowerCut_iSup_nat (f : ℕ → O) (hmono : Monotone f) (hf : ∀ n, LowerCut (f n)) :
    LowerCut (⨆ n, f n) :=
  lowerCut_iSup f (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩) hf

private def liftRowReqOne {k : ℕ} (r : RowReq (k + 1)) : RowReq (k + 2) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨(r.2.1 i).1, by omega⟩, fun i => ⟨(r.2.2 i).1, by omega⟩)⟩

/-- **Successor lifting of `LowerCut`:** `LowerCut (H + 1) → LowerCut (H + 1 + 1)`. -/
theorem lowerCut_succ {H : O} (hH : LowerCut (H + 1)) : LowerCut (H + 1 + 1) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases (Order.lt_add_one_iff.mp ha).lt_or_eq with hlt | rfl
    · exact (hH.pinnedDownIn a hlt).mono le_self_add
    · obtain ⟨k, D, i, hlc, v, hv, hvi, htop⟩ := hH.pinnedDownIn H (lt_add_one H)
      have hv_last : v (Fin.last k) = H := by
        apply le_antisymm (Order.le_of_lt_add_one htop)
        rw [← hvi]
        exact hv.1.monotone (Fin.le_last i)
      let D' : PosDemand (k + 2) := D.image liftRowReqOne
      let v' : Fin (k + 2) → O := fun j =>
        if hj : j.1 < k + 1 then v ⟨j.1, hj⟩ else H + 1
      have hv'_left (j : Fin (k + 1)) : v' ⟨j.1, by omega⟩ = v j := by
        simp only [v', dif_pos j.2]
      have hv'_last : v' (Fin.last (k + 1)) = H + 1 := by simp [v']
      have hv'_mono : StrictMono v' := by
        intro j₁ j₂ h12
        change j₁.1 < j₂.1 at h12
        by_cases h1 : j₁.1 < k + 1 <;> by_cases h2 : j₂.1 < k + 1
        · simp only [v', dif_pos h1, dif_pos h2]; exact hv.1 h12
        · simp only [v', dif_pos h1, dif_neg h2]
          exact (hv.1.monotone (Fin.le_last ⟨j₁.1, h1⟩)).trans_lt (hv_last ▸ lt_add_one H)
        · omega
        · omega
      have hv'_real : Realizes D' v' := by
        refine ⟨hv'_mono, fun r' hr' => ?_⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        refine (hv.2 r hr).congr (fun l hl => ?_) (fun l hl => ?_)
        · simp [liftRowReqOne, padIdx, hl, hv'_left]
        · simp [liftRowReqOne, padIdx, hl, hv'_left]
      refine ⟨k + 1, D', Fin.last (k + 1), ⟨⟨v', hv'_real, hv'_last⟩, fun w hw => ?_⟩,
        v', hv'_real, hv'_last, hv'_last ▸ lt_add_one (H + 1)⟩
      let w₀ : Fin (k + 1) → O := fun j => w ⟨j.1, by omega⟩
      have hw₀_real : Realizes D w₀ := by
        refine ⟨fun a b hab => hw.1 (by simpa using hab), fun r hr => ?_⟩
        have hr' : liftRowReqOne r ∈ D' := Finset.mem_image_of_mem liftRowReqOne hr
        refine (hw.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
        · simp [liftRowReqOne, padIdx, w₀]
        · simp [liftRowReqOne, padIdx, w₀]
      have hH_le : H ≤ w₀ i := hlc.2 w₀ hw₀_real
      have hlt_w : w₀ i < w (Fin.last (k + 1)) := by
        have hlt_fin : (⟨i.1, by omega⟩ : Fin (k + 2)) < Fin.last (k + 1) := by
          change i.1 < k + 1; exact i.2
        exact hw.1 hlt_fin
      exact Order.add_one_le_iff.mpr (hH_le.trans_lt hlt_w)
  · intro n x y hE hy r hr hfix q hqm _ hqle
    rcases (Order.lt_add_one_iff.mp hy).lt_or_eq with hlt | heq
    · refine hH.lowerBelow n x y hE hlt r hr hfix q hqm (fun i hi => ?_) hqle
      have hxi : x i < H + 1 := (hfix i hi ▸ hE.shape.right i n (hi.trans_le hr) le_rfl).trans hlt
      exact (hqle i hi).trans_lt hxi
    · refine E_lower_prefix_of_lowerCut hH (y n) n x y rfl hE r hr hfix q hqm (fun i hi => ?_) hqle
      have hxi : x i < H + 1 := heq ▸ (hfix i hi ▸ hE.shape.right i n (hi.trans_le hr) le_rfl)
      exact (hqle i hi).trans_lt hxi

/-- **Prefix raising when `x s = B`:** under `LowerCut B`, dropping a fixed prefix
`x i = y i < B` (`i < s ≤ n`) when `x s = B` preserves `E`. -/
theorem E_raise_prefix_eq_of_lowerCut {B : O} (hB : LowerCut B) :
    ∀ (n : ℕ) (x y : ℕ → O), E n x y →
      ∀ (s : ℕ), s ≤ n → (∀ i < s, x i = y i ∧ x i < B) → x s = B →
      E (n - s) (fun i => x (i + s)) (fun i => y (i + s)) := by
  intro n x y hE s hs _ hxs
  classical
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj; exact hE.shape.left (i + s) (j + s) (by omega) (by omega)
  · intro i j hij hj; exact hE.shape.right (i + s) (j + s) (by omega) (by omega)
  · intro i hi; exact hE.shape.le (i + s) (by omega)
  · have htop_eq : y (n - s + s) = y n := by rw [Nat.sub_add_cancel hs]
    rw [htop_eq] at low
    have hByn : B ≤ y n := hxs ▸ (hE.shape.le s hs).trans
      (by rcases hs.eq_or_lt with rfl | hlt; exact le_rfl; exact (hE.shape.right s n hlt le_rfl).le)
    have hBxn : B ≤ x n := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hE hByn
    let Flow := F.filter (· < B)
    have witness (p : {a // a ∈ Flow}) :
        ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)) (v : Fin (k + 1) → O),
          LeastCoord D i p.1 ∧ Realizes D v ∧ v i = p.1 ∧ v (Fin.last k) < B := by
      obtain ⟨k, D, i, hlc, v, hv, hvi, hvt⟩ :=
        hB.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
      exact ⟨k, D, i, v, hlc, hv, hvi, hvt⟩
    choose kp Dp ip vp hlcp hRp heqp htopp using witness
    let Fplus : Finset O :=
      F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (vp p))
    have hF_sub : F ⊆ Fplus := Finset.subset_union_left
    have hvp_sub (p : {a // a ∈ Flow}) (j : Fin (kp p + 1)) : vp p j ∈ Fplus :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hlowPlus : ∀ a ∈ Fplus, a < y n := by
      intro a ha
      rcases Finset.mem_union.mp ha with haF | haW
      · exact low a haF
      · obtain ⟨p, _, hap⟩ := Finset.mem_biUnion.mp haW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hap
        exact ((hRp p).1.monotone (Fin.le_last j)).trans_lt ((htopp p).trans_le hByn)
    obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
    have hle_below : ∀ a ∈ F, a < B → a ≤ f a := by
      intro a haF haB
      let p : {a // a ∈ Flow} := ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩⟩
      have hrealp : Realizes (Dp p) (f ∘ vp p) :=
        (hRp p).map (hvp_sub p) rf.mono rf.keep
      have := (hlcp p).2 (f ∘ vp p) hrealp
      simpa [Function.comp_apply, heqp p] using this
    let f' : O → O := fun a => if a < B then a else f a
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      dsimp only [f']
      split_ifs with haB hbB hbB
      · exact hab
      · exact (hle_below a ha haB).trans_lt (rf.mono a (hF_sub ha) b (hF_sub hb) hab)
      · exact absurd (hab.trans hbB) haB
      · exact rf.mono a (hF_sub ha) b (hF_sub hb) hab
    · intro a ha ha0
      have haB : a < B := by simpa [hxs] using ha0
      simp only [f', if_pos haB]
    · intro i hi hyF
      have hgeB : B ≤ y (i + s) := by
        have hxle : x s ≤ x (i + s) := by
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · simp
          · exact (hE.shape.left s (i + s) (by omega) (by omega)).le
        exact hxs ▸ hxle.trans (hE.shape.le (i + s) (by omega))
      simp only [f', if_neg (not_lt.mpr hgeB)]
      exact rf.pin (i + s) (by omega) (hF_sub hyF)
    · intro a ha
      rw [Nat.sub_add_cancel hs]
      dsimp only [f']
      split_ifs with haB
      · exact haB.trans_le hBxn
      · exact rf.bound a (hF_sub ha)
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
        have huv_eq : ∀ i < t, u i = v i := by
          intro i hi
          have hilt : i < m := hi.trans_le ht_le
          rcases lt_or_ge (v i) B with hviB | hBvi
          · exact eq_of_pinnedBelowIn hEuv hilt ((hB.pinnedDownIn (v i) hviB).mono hBvm)
          · exact absurd
              (lt_of_pinnedBelowIn hEuv hilt ((hu_lt i hi).trans_le hBvi)
                ((hB.pinnedDownIn (u i) (hu_lt i hi)).mono hBvm))
              (lt_irrefl (u i))
        have hstep := E_lower_prefix_of_lowerCut hB _ m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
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

/-- **Prefix raising when `H + 1 < x s`:** under `LowerCut (H + 1)`, replacing a fixed prefix
`< H + 1` by the single fixed pin `H + 1` preserves `E`. -/
theorem E_raise_prefix_lt_of_lowerCut_succ {H : O} (hH : LowerCut (H + 1)) :
    ∀ (n : ℕ) (x y : ℕ → O), E n x y →
      ∀ (s : ℕ), s ≤ n → (∀ i < s, x i = y i ∧ x i < H + 1) → H + 1 < x s →
      E (n - s + 1) (cons (H + 1) (fun i => x (i + s))) (cons (H + 1) (fun i => y (i + s))) := by
  intro n x y hE s hs _ hxs
  classical
  have hH2 : LowerCut (H + 1 + 1) := lowerCut_succ hH
  have hyn_ge : H + 1 + 1 ≤ y n := by
    have h1 : H + 1 + 1 ≤ x s := Order.add_one_le_iff.mpr hxs
    have h2 : x s ≤ y s := hE.shape.le s hs
    have h3 : y s ≤ y n := by
      rcases hs.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hE.shape.right s n hlt le_rfl).le
    exact h1.trans (h2.trans h3)
  have hxn_ge : H + 1 + 1 ≤ x n := cut_le_left_top_of_pinnedDownIn hH2.pinnedDownIn hE hyn_ge
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [cons]
        rcases Nat.eq_zero_or_pos j' with rfl | hjpos
        · simpa using hxs
        · exact hxs.trans (hE.shape.left s (j' + s) (by omega) (by omega))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [cons]
        exact hE.shape.left (i' + s) (j' + s) (by omega) (by omega)
  · intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [cons]
        have hys : H + 1 < y s := hxs.trans_le (hE.shape.le s hs)
        rcases Nat.eq_zero_or_pos j' with rfl | hjpos
        · simpa using hys
        · exact hys.trans (hE.shape.right s (j' + s) (by omega) (by omega))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [cons]
        exact hE.shape.right (i' + s) (j' + s) (by omega) (by omega)
  · intro i hi
    cases i with
    | zero => simp [cons]
    | succ i' => simp only [cons]; exact hE.shape.le (i' + s) (by omega)
  · have htop_eq : cons (H + 1) (fun i => y (i + s)) (n - s + 1) = y n := by
      simp [cons, Nat.sub_add_cancel hs]
    rw [htop_eq] at low
    let Flow := F.filter (· < H + 1 + 1)
    have witness (p : {a // a ∈ Flow}) :
        ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)) (v : Fin (k + 1) → O),
          LeastCoord D i p.1 ∧ Realizes D v ∧ v i = p.1 ∧ v (Fin.last k) < H + 1 + 1 := by
      obtain ⟨k, D, i, hlc, v, hv, hvi, hvt⟩ :=
        hH2.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
      exact ⟨k, D, i, v, hlc, hv, hvi, hvt⟩
    choose kp Dp ip vp hlcp hRp heqp htopp using witness
    let Fplus : Finset O :=
      F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (vp p))
    have hF_sub : F ⊆ Fplus := Finset.subset_union_left
    have hvp_sub (p : {a // a ∈ Flow}) (j : Fin (kp p + 1)) : vp p j ∈ Fplus :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hlowPlus : ∀ a ∈ Fplus, a < y n := by
      intro a ha
      rcases Finset.mem_union.mp ha with haF | haW
      · exact low a haF
      · obtain ⟨p, _, hap⟩ := Finset.mem_biUnion.mp haW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hap
        exact ((hRp p).1.monotone (Fin.le_last j)).trans_lt ((htopp p).trans_le hyn_ge)
    obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
    have hle_below : ∀ a ∈ F, a < H + 1 + 1 → a ≤ f a := by
      intro a haF haB
      let p : {a // a ∈ Flow} := ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩⟩
      have hrealp : Realizes (Dp p) (f ∘ vp p) :=
        (hRp p).map (hvp_sub p) rf.mono rf.keep
      have := (hlcp p).2 (f ∘ vp p) hrealp
      simpa [Function.comp_apply, heqp p] using this
    let f' : O → O := fun a => if a < H + 1 + 1 then a else f a
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      dsimp only [f']
      split_ifs with haB hbB hbB
      · exact hab
      · exact (hle_below a ha haB).trans_lt (rf.mono a (hF_sub ha) b (hF_sub hb) hab)
      · exact absurd (hab.trans hbB) haB
      · exact rf.mono a (hF_sub ha) b (hF_sub hb) hab
    · intro a ha ha0
      have haB : a < H + 1 + 1 := (show a < H + 1 from ha0).trans (lt_add_one (H + 1))
      simp only [f', if_pos haB]
    · intro i hi hyF
      cases i with
      | zero =>
        simp only [cons, f', if_pos (lt_add_one (H + 1))]
      | succ i' =>
        have hgeB : H + 1 + 1 ≤ y (i' + s) := by
          have hxle : x s ≤ x (i' + s) := by
            rcases Nat.eq_zero_or_pos i' with rfl | hipos
            · simp
            · exact (hE.shape.left s (i' + s) (by omega) (by omega)).le
          exact (Order.add_one_le_iff.mpr hxs).trans (hxle.trans (hE.shape.le (i' + s) (by omega)))
        simp only [cons, f', if_neg (not_lt.mpr hgeB)]
        exact rf.pin (i' + s) (by omega) (hF_sub hyF)
    · intro a ha
      have htop_x : cons (H + 1) (fun i => x (i + s)) (n - s + 1) = x n := by
        simp [cons, Nat.sub_add_cancel hs]
      rw [htop_x]
      dsimp only [f']
      split_ifs with haB
      · exact haB.trans_le hxn_ge
      · exact rf.bound a (hF_sub ha)
    · intro m u v hEuv inF
      rcases lt_or_ge (v m) (H + 1 + 1) with hvmB | hBvm
      · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
        · have huiB : u i < H + 1 + 1 := by
            rcases hi.eq_or_lt with rfl | hilt
            · exact (hEuv.shape.le _ le_rfl).trans_lt hvmB
            · exact ((hEuv.shape.le i hi).trans_lt (hEuv.shape.right i m hilt le_rfl)).trans hvmB
          simp only [Function.comp_apply, f', if_pos huiB]
        · have hviB : v i < H + 1 + 1 := by
            rcases hi.eq_or_lt with rfl | hilt
            · exact hvmB
            · exact (hEuv.shape.right i m hilt le_rfl).trans hvmB
          simp only [Function.comp_apply, f', if_pos hviB]
      · have hBum : H + 1 + 1 ≤ u m :=
          cut_le_left_top_of_pinnedDownIn hH2.pinnedDownIn hEuv hBvm
        have hEfu : E m (f ∘ u) (f ∘ v) :=
          rf.keep m u v hEuv (fun i hi => ⟨hF_sub (inF i hi).1, hF_sub (inF i hi).2⟩)
        have hex : ∃ i, H + 1 + 1 ≤ u i := ⟨m, hBum⟩
        let t : ℕ := Nat.find hex
        have ht_le : t ≤ m := Nat.find_min' hex hBum
        have hu_lt : ∀ i < t, u i < H + 1 + 1 := fun i hi => not_le.mp (Nat.find_min hex hi)
        have hu_ge : ∀ i, t ≤ i → i ≤ m → H + 1 + 1 ≤ u i := by
          intro i hti him
          rcases hti.eq_or_lt with rfl | hlt
          · exact Nat.find_spec hex
          · exact (Nat.find_spec hex).trans (hEuv.shape.left t i hlt him).le
        have huv_eq : ∀ i < t, u i = v i := by
          intro i hi
          have hilt : i < m := hi.trans_le ht_le
          rcases lt_or_ge (v i) (H + 1 + 1) with hviB | hBvi
          · exact eq_of_pinnedBelowIn hEuv hilt ((hH2.pinnedDownIn (v i) hviB).mono hBvm)
          · exact absurd
              (lt_of_pinnedBelowIn hEuv hilt ((hu_lt i hi).trans_le hBvi)
                ((hH2.pinnedDownIn (u i) (hu_lt i hi)).mono hBvm))
              (lt_irrefl (u i))
        have hstep := E_lower_prefix_of_lowerCut hH2 _ m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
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

/-- **Full `E`-shift isomorphism at any successor `LowerCut`:**
if `LowerCut (H + 1)` holds, then `E m (fun i => (H + 1) + u i) (fun i => (H + 1) + v i) ↔ E m u v`
for every width `m` and every `u, v : ℕ → O`. -/
theorem shiftIsoE_of_lowerCut_succ {H : O} (hH : LowerCut (H + 1)) : ShiftIsoE (H + 1) := by
  set D : O := H + 1
  have hmain : ∀ (top : O) (m : ℕ) (u v : ℕ → O), v m = top →
      (E m (fun i => D + u i) (fun i => D + v i) ↔ E m u v) := by
    intro top
    induction top using WellFoundedLT.induction with
    | ind top ih =>
    intro m u v htop
    classical
    constructor
    · -- Forward: `E m (D + u) (D + v) → E m u v`
      intro hE
      refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
      · intro i j hij hj; exact (add_lt_add_iff_left D).mp (hE.shape.left i j hij hj)
      · intro i j hij hj; exact (add_lt_add_iff_left D).mp (hE.shape.right i j hij hj)
      · intro i hi; exact (add_le_add_iff_left D).mp (hE.shape.le i hi)
      · let F' : Finset O := F.image (fun a => D + a)
        have hlow' : ∀ p ∈ F', p < D + v m := by
          intro p hp
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
          exact add_lt_add_right (low a ha) D
        have hF'_mem {a : O} (ha : a ∈ F) : D + a ∈ F' :=
          Finset.mem_image_of_mem (fun x => D + x) ha
        have hD_le_vm : D ≤ D + v m := le_self_add
        obtain ⟨k, Dpin, ipin, hlc, vpin, hvpin, hvpin_i, htop_pin⟩ :=
          hH.pinnedDownIn H (lt_add_one H)
        let Fplus : Finset O := F' ∪ Finset.univ.image vpin
        have hF'_sub : F' ⊆ Fplus := Finset.subset_union_left
        have hvpin_sub (j : Fin (k + 1)) : vpin j ∈ Fplus :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem vpin (Finset.mem_univ j))
        have hlowPlus : ∀ p ∈ Fplus, p < D + v m := by
          intro p hp
          rcases Finset.mem_union.mp hp with hpF | hpW
          · exact hlow' p hpF
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpW
            exact ((hvpin.1.monotone (Fin.le_last j)).trans_lt htop_pin).trans_le hD_le_vm
        obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
        have hH_le_fH : H ≤ f H := by
          have hreal : Realizes Dpin (f ∘ vpin) := hvpin.map hvpin_sub rf.mono rf.keep
          have := hlc.2 (f ∘ vpin) hreal
          simpa [Function.comp_apply, hvpin_i] using this
        have hH_mem : H ∈ Fplus := hvpin_i ▸ hvpin_sub ipin
        have hD_le_f : ∀ a ∈ F, D ≤ f (D + a) := by
          intro a ha
          have hH_lt : H < D + a := (lt_add_one H).trans_le le_self_add
          exact Order.add_one_le_iff.mpr
            (hH_le_fH.trans_lt (rf.mono H hH_mem (D + a) (hF'_sub (hF'_mem ha)) hH_lt))
        let g : O → O := fun a => f (D + a) - D
        have hDg (a : O) (ha : a ∈ F) : D + g a = f (D + a) :=
          Ordinal.add_sub_cancel_of_le (hD_le_f a ha)
        refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          apply (add_lt_add_iff_left D).mp
          rw [hDg a ha, hDg b hb]
          exact rf.mono (D + a) (hF'_sub (hF'_mem ha)) (D + b) (hF'_sub (hF'_mem hb))
            (add_lt_add_right hab D)
        · intro a ha hau0
          apply (add_left_cancel (a := D))
          rw [hDg a ha]
          exact rf.fix (D + a) (hF'_sub (hF'_mem ha)) (add_lt_add_right hau0 D)
        · intro i hi hvF
          apply (add_left_cancel (a := D))
          rw [hDg (v i) hvF]
          exact rf.pin i hi (hF'_sub (hF'_mem hvF))
        · intro a ha
          apply (add_lt_add_iff_left D).mp
          rw [hDg a ha]
          exact rf.bound (D + a) (hF'_sub (hF'_mem ha))
        · intro r a b hEab inF
          have hbr_lt : b r < top := htop ▸ low (b r) (inF r le_rfl).2
          have hE_add : E r (fun i => D + a i) (fun i => D + b i) :=
            (ih (b r) hbr_lt r a b rfl).mpr hEab
          have hEf : E r (f ∘ fun i => D + a i) (f ∘ fun i => D + b i) :=
            rf.keep r _ _ hE_add (fun i hi =>
              ⟨hF'_sub (hF'_mem (inF i hi).1), hF'_sub (hF'_mem (inF i hi).2)⟩)
          have hE_dg : E r (fun i => D + g (a i)) (fun i => D + g (b i)) :=
            hEf.congr
              (fun i hi => by simp [Function.comp_apply, hDg (a i) (inF i hi).1])
              (fun i hi => by simp [Function.comp_apply, hDg (b i) (inF i hi).2])
          have hgbr_lt : g (b r) < top := by
            rw [← htop]
            have hlt_um : g (b r) < u m := by
              apply (add_lt_add_iff_left D).mp
              rw [hDg (b r) (inF r le_rfl).2]
              exact rf.bound (D + b r) (hF'_sub (hF'_mem (inF r le_rfl).2))
            exact hlt_um.trans_le ((add_le_add_iff_left D).mp (hE.shape.le m le_rfl))
          exact (ih (g (b r)) hgbr_lt r (g ∘ a) (g ∘ b) rfl).mp hE_dg
    · -- Backward: `E m u v → E m (D + u) (D + v)`
      intro hE
      refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
      · intro i j hij hj; exact add_lt_add_right (hE.shape.left i j hij hj) D
      · intro i j hij hj; exact add_lt_add_right (hE.shape.right i j hij hj) D
      · intro i hi; exact add_le_add_right (hE.shape.le i hi) D
      · rcases (zero_le : (0 : O) ≤ v m).eq_or_lt with hvm0 | hvm_pos
        · have hvm0' : v m = 0 := hvm0.symm
          have hF_lt : ∀ p ∈ F, p < D := by
            intro p hp
            have := low p hp
            rwa [hvm0', add_zero] at this
          refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, ?_,
            fun _ _ _ hEab _ => hEab⟩
          · intro i hi hvF
            exact absurd (hF_lt _ hvF) (not_lt.mpr le_self_add)
          · intro a ha
            exact (hF_lt a ha).trans_le le_self_add
        · let F_high : Finset O :=
            insert 0 ((F.filter (fun p => D ≤ p)).image (fun p => p - D))
          have h0_mem : (0 : O) ∈ F_high := Finset.mem_insert_self 0 _
          have hhigh_mem {p : O} (hp : p ∈ F) (hDp : D ≤ p) : p - D ∈ F_high :=
            Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem (fun x => x - D) (Finset.mem_filter.mpr ⟨hp, hDp⟩))
          have hlow_high : ∀ a ∈ F_high, a < v m := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hvm_pos
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha'
              obtain ⟨hpF, hDp⟩ := Finset.mem_filter.mp hp
              apply (add_lt_add_iff_left D).mp
              rw [Ordinal.add_sub_cancel_of_le hDp]
              exact low p hpF
          obtain ⟨g, rg⟩ := hE.respond F_high hlow_high
          let f : O → O := fun p => if p < D then p else D + g (p - D)
          refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
          · intro a ha b hb hab
            dsimp only [f]
            split_ifs with haD hbD hbD
            · exact hab
            · exact haD.trans_le le_self_add
            · exact absurd (hab.trans hbD) haD
            · have hDa : D ≤ a := not_lt.mp haD
              have hDb : D ≤ b := not_lt.mp hbD
              have hsub_lt : a - D < b - D := by
                apply (add_lt_add_iff_left D).mp
                rw [Ordinal.add_sub_cancel_of_le hDa, Ordinal.add_sub_cancel_of_le hDb]
                exact hab
              exact add_lt_add_right
                (rg.mono (a - D) (hhigh_mem ha hDa) (b - D) (hhigh_mem hb hDb) hsub_lt) D
          · intro a ha hau0
            dsimp only [f]
            split_ifs with haD
            · rfl
            · have hDa : D ≤ a := not_lt.mp haD
              have hsub_lt : a - D < u 0 := by
                apply (add_lt_add_iff_left D).mp
                rwa [Ordinal.add_sub_cancel_of_le hDa]
              rw [rg.fix (a - D) (hhigh_mem ha hDa) hsub_lt, Ordinal.add_sub_cancel_of_le hDa]
          · intro i hi hvF
            dsimp only [f]
            have hsub : D + v i - D = v i := by
              apply add_left_cancel (a := D)
              exact Ordinal.add_sub_cancel_of_le le_self_add
            rw [if_neg (not_lt.mpr le_self_add), hsub]
            have hmem : v i ∈ F_high := by
              have := hhigh_mem hvF le_self_add
              rwa [hsub] at this
            rw [rg.pin i hi hmem]
          · intro a ha
            dsimp only [f]
            split_ifs with haD
            · exact haD.trans_le le_self_add
            · have hDa : D ≤ a := not_lt.mp haD
              exact add_lt_add_right (rg.bound (a - D) (hhigh_mem ha hDa)) D
          · intro r a b hEab inF
            rcases lt_or_ge (b r) D with hbrD | hDbr
            · refine hEab.congr (fun i hi => ?_) (fun i hi => ?_)
              · have haiD : a i < D := by
                  rcases hi.eq_or_lt with rfl | hilt
                  · exact (hEab.shape.le _ le_rfl).trans_lt hbrD
                  · exact ((hEab.shape.le i hi).trans_lt
                      (hEab.shape.right i r hilt le_rfl)).trans hbrD
                simp [Function.comp_apply, f, if_pos haiD]
              · have hbiD : b i < D := by
                  rcases hi.eq_or_lt with rfl | hilt
                  · exact hbrD
                  · exact (hEab.shape.right i r hilt le_rfl).trans hbrD
                simp [Function.comp_apply, f, if_pos hbiD]
            · have hDar : D ≤ a r := cut_le_left_top_of_pinnedDownIn hH.pinnedDownIn hEab hDbr
              have hex : ∃ i, D ≤ a i := ⟨r, hDar⟩
              let s : ℕ := Nat.find hex
              have hs_le : s ≤ r := Nat.find_min' hex hDar
              have ha_lt : ∀ i < s, a i < D := fun i hi => not_le.mp (Nat.find_min hex hi)
              have ha_ge : ∀ i, s ≤ i → i ≤ r → D ≤ a i := by
                intro i hsi hir
                rcases hsi.eq_or_lt with rfl | hlt
                · exact Nat.find_spec hex
                · exact (Nat.find_spec hex).trans (hEab.shape.left s i hlt hir).le
              have hab_eq : ∀ i < s, a i = b i := by
                intro i hi
                have hilt : i < r := hi.trans_le hs_le
                rcases lt_or_ge (b i) D with hbiD | hDbi
                · exact eq_of_pinnedBelowIn hEab hilt ((hH.pinnedDownIn (b i) hbiD).mono hDbr)
                · exact absurd
                    (lt_of_pinnedBelowIn hEab hilt ((ha_lt i hi).trans_le hDbi)
                      ((hH.pinnedDownIn (a i) (ha_lt i hi)).mono hDbr))
                    (lt_irrefl (a i))
              have hbr_sub_lt : b r - D < top := by
                rw [← htop]
                apply (add_lt_add_iff_left D).mp
                rw [Ordinal.add_sub_cancel_of_le hDbr]
                exact low (b r) (inF r le_rfl).2
              have hgb_sub_lt : g (b r - D) < top := by
                rw [← htop]
                exact (rg.bound (b r - D) (hhigh_mem (inF r le_rfl).2 hDbr)).trans_le
                  (hE.shape.le m le_rfl)
              rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
              · let a' : ℕ → O := fun i => a i - D
                let b' : ℕ → O := fun i => b i - D
                have hEab_sub : E r a' b' := by
                  have hEab_add : E r (fun i => D + a' i) (fun i => D + b' i) :=
                    hEab.congr
                      (fun i hi => (Ordinal.add_sub_cancel_of_le (ha_ge i (by omega) hi)).symm)
                      (fun i hi => (Ordinal.add_sub_cancel_of_le
                        ((ha_ge i (by omega) hi).trans (hEab.shape.le i hi))).symm)
                  exact (ih (b' r) hbr_sub_lt r a' b' rfl).mp hEab_add
                have hEgb_sub : E r (g ∘ a') (g ∘ b') :=
                  rg.keep r a' b' hEab_sub (fun i hi =>
                    ⟨hhigh_mem (inF i hi).1 (ha_ge i (by omega) hi),
                     hhigh_mem (inF i hi).2 ((ha_ge i (by omega) hi).trans (hEab.shape.le i hi))⟩)
                have hEgb_add : E r (fun i => D + g (a' i)) (fun i => D + g (b' i)) :=
                  (ih (g (b' r)) hgb_sub_lt r (g ∘ a') (g ∘ b') rfl).mpr hEgb_sub
                refine hEgb_add.congr (fun i hi => ?_) (fun i hi => ?_)
                · simp [Function.comp_apply, f, if_neg (not_lt.mpr (ha_ge i (by omega) hi)), a']
                · simp [Function.comp_apply, f,
                    if_neg (not_lt.mpr ((ha_ge i (by omega) hi).trans (hEab.shape.le i hi))), b']
              · rcases (Nat.find_spec hex).eq_or_lt with has_eq | has_gt
                · have hE_tail : E (r - s) (fun i => a (i + s)) (fun i => b (i + s)) :=
                    E_raise_prefix_eq_of_lowerCut hH r a b hEab s hs_le
                      (fun i hi => ⟨hab_eq i hi, ha_lt i hi⟩) has_eq.symm
                  let a' : ℕ → O := fun i => a (i + s) - D
                  let b' : ℕ → O := fun i => b (i + s) - D
                  have hbr'_eq : b' (r - s) = b r - D := by
                    simp [b', Nat.sub_add_cancel hs_le]
                  have hE_tail_sub : E (r - s) a' b' := by
                    have hadd : E (r - s) (fun i => D + a' i) (fun i => D + b' i) :=
                      hE_tail.congr
                        (fun i hi => (Ordinal.add_sub_cancel_of_le (ha_ge (i + s) (by omega) (by omega))).symm)
                        (fun i hi => (Ordinal.add_sub_cancel_of_le
                          ((ha_ge (i + s) (by omega) (by omega)).trans (hEab.shape.le (i + s) (by omega)))).symm)
                    exact (ih (b' (r - s)) (hbr'_eq ▸ hbr_sub_lt) (r - s) a' b' rfl).mp hadd
                  have hE_tail_g : E (r - s) (g ∘ a') (g ∘ b') :=
                    rg.keep (r - s) a' b' hE_tail_sub (fun i hi =>
                      ⟨hhigh_mem (inF (i + s) (by omega)).1 (ha_ge (i + s) (by omega) (by omega)),
                       hhigh_mem (inF (i + s) (by omega)).2
                         ((ha_ge (i + s) (by omega) (by omega)).trans (hEab.shape.le (i + s) (by omega)))⟩)
                  have hE_tail_fg : E (r - s) (fun i => D + g (a' i)) (fun i => D + g (b' i)) :=
                    (ih (g (b' (r - s))) (hbr'_eq ▸ hgb_sub_lt) (r - s) (g ∘ a') (g ∘ b') rfl).mpr hE_tail_g
                  have hpre := E_prepend_prefix hE_tail_fg s a
                    (fun i j hij hjs => hEab.shape.left i j hij (hjs.le.trans hs_le))
                    (fun i hi => (ha_lt i hi).trans_le le_self_add)
                  have hlen : s + (r - s) = r := by omega
                  rw [hlen] at hpre
                  refine hpre.congr (fun i hi => ?_) (fun i hi => ?_)
                  · dsimp only [prepend, Function.comp_apply, f]
                    split_ifs with his haiD haiD
                    · rfl
                    · exact absurd (ha_lt i his) haiD
                    · exact absurd haiD (not_lt.mpr (ha_ge i (not_lt.mp his) hi))
                    · simp [a', Nat.sub_add_cancel (not_lt.mp his)]
                  · dsimp only [prepend, Function.comp_apply, f]
                    split_ifs with his hbiD hbiD
                    · exact hab_eq i his
                    · exact absurd (hab_eq i his ▸ ha_lt i his) hbiD
                    · exact absurd hbiD
                        (not_lt.mpr ((ha_ge i (not_lt.mp his) hi).trans (hEab.shape.le i hi)))
                    · simp [b', Nat.sub_add_cancel (not_lt.mp his)]
                · have hE_tail : E (r - s + 1) (cons D (fun i => a (i + s))) (cons D (fun i => b (i + s))) :=
                    E_raise_prefix_lt_of_lowerCut_succ hH r a b hEab s hs_le
                      (fun i hi => ⟨hab_eq i hi, ha_lt i hi⟩) has_gt
                  let a' : ℕ → O := cons 0 (fun i => a (i + s) - D)
                  let b' : ℕ → O := cons 0 (fun i => b (i + s) - D)
                  have hbr'_eq : b' (r - s + 1) = b r - D := by
                    simp [b', cons, Nat.sub_add_cancel hs_le]
                  have hE_tail_sub : E (r - s + 1) a' b' := by
                    have hadd : E (r - s + 1) (fun i => D + a' i) (fun i => D + b' i) :=
                      hE_tail.congr
                        (fun i hi => by
                          cases i with
                          | zero => simp [cons, a']
                          | succ j =>
                            simp only [cons, a']
                            exact (Ordinal.add_sub_cancel_of_le (ha_ge (j + s) (by omega) (by omega))).symm)
                        (fun i hi => by
                          cases i with
                          | zero => simp [cons, b']
                          | succ j =>
                            simp only [cons, b']
                            exact (Ordinal.add_sub_cancel_of_le
                              ((ha_ge (j + s) (by omega) (by omega)).trans
                                (hEab.shape.le (j + s) (by omega)))).symm)
                    exact (ih (b' (r - s + 1)) (hbr'_eq ▸ hbr_sub_lt) (r - s + 1) a' b' rfl).mp hadd
                  have hE_tail_g : E (r - s + 1) (g ∘ a') (g ∘ b') :=
                    rg.keep (r - s + 1) a' b' hE_tail_sub (fun i hi => by
                      cases i with
                      | zero => exact ⟨h0_mem, h0_mem⟩
                      | succ j =>
                        simp only [a', b', cons]
                        exact ⟨hhigh_mem (inF (j + s) (by omega)).1 (ha_ge (j + s) (by omega) (by omega)),
                          hhigh_mem (inF (j + s) (by omega)).2
                            ((ha_ge (j + s) (by omega) (by omega)).trans
                              (hEab.shape.le (j + s) (by omega)))⟩)
                  have hE_tail_fg : E (r - s + 1) (fun i => D + g (a' i)) (fun i => D + g (b' i)) :=
                    (ih (g (b' (r - s + 1))) (hbr'_eq ▸ hgb_sub_lt) (r - s + 1) (g ∘ a') (g ∘ b') rfl).mpr
                      hE_tail_g
                  have hE_cons : E (r - s + 1)
                      (cons (D + g 0) (fun i => D + g (a (i + s) - D)))
                      (cons (D + g 0) (fun i => D + g (b (i + s) - D))) :=
                    hE_tail_fg.congr
                      (fun i _ => by cases i <;> rfl)
                      (fun i _ => by cases i <;> rfl)
                  have hpre := E_prepend_drop_head hE_cons s hs_pos a
                    (fun i j hij hjs => hEab.shape.left i j hij (hjs.le.trans hs_le))
                    (fun i hi => (ha_lt i hi).trans_le le_self_add)
                  have hlen : s + (r - s) = r := by omega
                  rw [hlen] at hpre
                  refine hpre.congr (fun i hi => ?_) (fun i hi => ?_)
                  · dsimp only [prepend, Function.comp_apply, f]
                    split_ifs with his haiD haiD
                    · rfl
                    · exact absurd (ha_lt i his) haiD
                    · exact absurd haiD (not_lt.mpr (ha_ge i (not_lt.mp his) hi))
                    · simp [Nat.sub_add_cancel (not_lt.mp his)]
                  · dsimp only [prepend, Function.comp_apply, f]
                    split_ifs with his hbiD hbiD
                    · exact hab_eq i his
                    · exact absurd (hab_eq i his ▸ ha_lt i his) hbiD
                    · exact absurd hbiD
                        (not_lt.mpr ((ha_ge i (not_lt.mp his) hi).trans (hEab.shape.le i hi)))
                    · simp [Nat.sub_add_cancel (not_lt.mp his)]
  intro m u v
  exact hmain (v m) m u v rfl

private def liftRowLeft {k₁ k₂ : ℕ} (r : RowReq (k₁ + 1)) : RowReq ((k₁ + 1 + k₂) + 1) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨(r.2.1 i).1, by omega⟩, fun i => ⟨(r.2.2 i).1, by omega⟩)⟩

private def liftRowRight {k₁ k₂ : ℕ} (r : RowReq (k₂ + 1)) : RowReq ((k₁ + 1 + k₂) + 1) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨k₁ + 1 + (r.2.1 i).1, by omega⟩,
     fun i => ⟨k₁ + 1 + (r.2.2 i).1, by omega⟩)⟩

/-- **Additive closure of `LowerCut`:**
if `LowerCut (H + 1)` and `LowerCut B`, then `LowerCut ((H + 1) + B)`. -/
theorem lowerCut_add_of_succ {H B : O}
    (hH : LowerCut (H + 1)) (hB : LowerCut B) :
    LowerCut ((H + 1) + B) := by
  classical
  set D : O := H + 1
  have hiso : ShiftIsoE D := shiftIsoE_of_lowerCut_succ hH
  refine ⟨?_, ?_⟩
  · -- Field 1: `PinnedDownIn (D + B)`
    intro a ha
    rcases lt_or_ge a D with haD | hDa
    · exact (hH.pinnedDownIn a haD).mono le_self_add
    · let b : O := a - D
      have hDb : D + b = a := Ordinal.add_sub_cancel_of_le hDa
      have hbB : b < B := (add_lt_add_iff_left D).mp (hDb.symm ▸ ha)
      obtain ⟨k₁, D₁, i₁, hlc₁, v₁, hv₁, hv₁i₁, htop₁⟩ := hH.pinnedDownIn H (lt_add_one H)
      have hv₁_last : v₁ (Fin.last k₁) = H := by
        apply le_antisymm (Order.le_of_lt_add_one htop₁)
        rw [← hv₁i₁]
        exact hv₁.1.monotone (Fin.le_last i₁)
      obtain ⟨k₂, D₂, i₂, hlc₂, v₂, hv₂, hv₂i₂, htop₂⟩ := hB.pinnedDownIn b hbB
      let k : ℕ := k₁ + 1 + k₂
      let Dcat : PosDemand (k + 1) :=
        D₁.image (liftRowLeft (k₂ := k₂)) ∪ D₂.image (liftRowRight (k₁ := k₁))
      let v : Fin (k + 1) → O := fun j =>
        if hj : j.1 < k₁ + 1 then v₁ ⟨j.1, hj⟩ else D + v₂ ⟨j.1 - (k₁ + 1), by omega⟩
      have hv_left (j : Fin (k₁ + 1)) : v ⟨j.1, by omega⟩ = v₁ j := by
        simp only [v, dif_pos j.2]
      have hv_right (j : Fin (k₂ + 1)) : v ⟨k₁ + 1 + j.1, by omega⟩ = D + v₂ j := by
        have hnot : ¬ k₁ + 1 + j.1 < k₁ + 1 := by omega
        simp only [v, dif_neg hnot]
        congr 2; apply Fin.ext; dsimp; omega
      have hv_mono : StrictMono v := by
        intro j₁ j₂ h12
        change j₁.1 < j₂.1 at h12
        by_cases h1 : j₁.1 < k₁ + 1 <;> by_cases h2 : j₂.1 < k₁ + 1
        · simp only [v, dif_pos h1, dif_pos h2]; exact hv₁.1 h12
        · simp only [v, dif_pos h1, dif_neg h2]
          have hle1 : v₁ ⟨j₁.1, h1⟩ ≤ H := hv₁_last ▸ hv₁.1.monotone (Fin.le_last ⟨j₁.1, h1⟩)
          exact (hle1.trans_lt (lt_add_one H)).trans_le le_self_add
        · omega
        · simp only [v, dif_neg h1, dif_neg h2]
          exact add_lt_add_right (hv₂.1 (by change j₁.1 - (k₁ + 1) < j₂.1 - (k₁ + 1); omega)) D
      have hv_real : Realizes Dcat v := by
        refine ⟨hv_mono, fun r hr => ?_⟩
        rcases Finset.mem_union.mp hr with hr₁ | hr₂
        · obtain ⟨r₁, hr₁', rfl⟩ := Finset.mem_image.mp hr₁
          refine (hv₁.2 r₁ hr₁').congr (fun l hl => ?_) (fun l hl => ?_)
          · simp [liftRowLeft, padIdx, hl, hv_left]
          · simp [liftRowLeft, padIdx, hl, hv_left]
        · obtain ⟨r₂, hr₂', rfl⟩ := Finset.mem_image.mp hr₂
          have hshift := (hiso r₂.1.1
            (padIdx v₂ (v₂ 0) r₂.2.1)
            (padIdx v₂ (v₂ 0) r₂.2.2)).mpr (hv₂.2 r₂ hr₂')
          refine hshift.congr (fun l hl => ?_) (fun l hl => ?_)
          · simp [liftRowRight, padIdx, hl, hv_right]
          · simp [liftRowRight, padIdx, hl, hv_right]
      let idx : Fin (k + 1) := ⟨k₁ + 1 + i₂.1, by omega⟩
      have hv_idx : v idx = a := by rw [hv_right i₂, hv₂i₂, hDb]
      have hv_last : v (Fin.last k) < D + B := by
        have hlast_eq : Fin.last k = (⟨k₁ + 1 + (Fin.last k₂).1, by omega⟩ : Fin (k + 1)) := by
          ext; simp [k]
        rw [hlast_eq, hv_right (Fin.last k₂)]
        exact add_lt_add_right htop₂ D
      refine ⟨k, Dcat, idx, ⟨⟨v, hv_real, hv_idx⟩, fun w hw => ?_⟩, v, hv_real, hv_idx, hv_last⟩
      let w₁ : Fin (k₁ + 1) → O := fun j => w ⟨j.1, by omega⟩
      have hw₁_real : Realizes D₁ w₁ := by
        refine ⟨fun x y hxy => hw.1 (by simp only [Fin.lt_def]; exact hxy), fun r₁ hr₁ => ?_⟩
        have hr' : liftRowLeft (k₂ := k₂) r₁ ∈ Dcat :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr₁)
        refine (hw.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
        · simp [liftRowLeft, padIdx, w₁]
        · simp [liftRowLeft, padIdx, w₁]
      have hH_le : H ≤ w ⟨k₁, by omega⟩ :=
        (hlc₁.2 w₁ hw₁_real).trans (hw₁_real.1.monotone (Fin.le_last i₁))
      have hD_le_right (j : Fin (k₂ + 1)) : D ≤ w ⟨k₁ + 1 + j.1, Nat.add_lt_add_left j.2 (k₁ + 1)⟩ := by
        have hlt_fin : (⟨k₁, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ k₁) (Nat.le_add_right _ _))⟩ : Fin (k + 1)) <
            ⟨k₁ + 1 + j.1, Nat.add_lt_add_left j.2 (k₁ + 1)⟩ :=
          Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k₁) (Nat.le_add_right _ _))
        exact Order.add_one_le_iff.mpr (hH_le.trans_lt (hw.1 hlt_fin))
      let w₂ : Fin (k₂ + 1) → O := fun j => w ⟨k₁ + 1 + j.1, by omega⟩ - D
      have hDw₂ (j : Fin (k₂ + 1)) : D + w₂ j = w ⟨k₁ + 1 + j.1, by omega⟩ :=
        Ordinal.add_sub_cancel_of_le (hD_le_right j)
      have hw₂_real : Realizes D₂ w₂ := by
        refine ⟨fun x y hxy => ?_, fun r₂ hr₂ => ?_⟩
        · apply (add_lt_add_iff_left D).mp
          rw [hDw₂ x, hDw₂ y]
          exact hw.1 (by simp only [Fin.lt_def]; exact Nat.add_lt_add_left hxy _)
        · have hr' : liftRowRight (k₁ := k₁) r₂ ∈ Dcat :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr₂)
          have hE_add : E r₂.1.1 (fun l => D + padIdx w₂ (w₂ 0) r₂.2.1 l)
              (fun l => D + padIdx w₂ (w₂ 0) r₂.2.2 l) := by
            refine (hw.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
            · have hl' : l < r₂.1.1 + 1 := Nat.lt_succ_of_le hl
              simp [liftRowRight, padIdx, hl', hDw₂]
            · have hl' : l < r₂.1.1 + 1 := Nat.lt_succ_of_le hl
              simp [liftRowRight, padIdx, hl', hDw₂]
          exact (hiso _ _ _).mp hE_add
      have hb_le : b ≤ w₂ i₂ := hlc₂.2 w₂ hw₂_real
      calc
        a = D + b := hDb.symm
        _ ≤ D + w₂ i₂ := add_le_add_right hb_le D
        _ = w idx := hDw₂ i₂
  · -- Field 2: `LowerBelow (D + B)`
    intro n x y hE hy r hr hfix q hqm hqB hqle
    rcases lt_or_ge (y n) D with hynD | hDyn
    · refine hH.lowerBelow n x y hE hynD r hr hfix q hqm (fun i hi => ?_) hqle
      have hxi : x i < D := (hfix i hi ▸ hE.shape.right i n (hi.trans_le hr) le_rfl).trans hynD
      exact (hqle i hi).trans_lt hxi
    · by_cases hall_lt : ∀ i < r, q i < D
      · exact E_lower_prefix_of_lowerCut hH (y n) n x y rfl hE r hr hfix q hqm hall_lt hqle
      · push Not at hall_lt
        have hexq : ∃ i, i < r ∧ D ≤ q i := hall_lt
        let t : ℕ := Nat.find hexq
        have ht_spec : t < r ∧ D ≤ q t := Nat.find_spec hexq
        have ht_lt_r : t < r := ht_spec.1
        have hDqt : D ≤ q t := ht_spec.2
        have hq_lt_D : ∀ i < t, q i < D := fun i hi => by
          by_contra hge; exact Nat.find_min hexq hi ⟨hi.trans ht_lt_r, not_lt.mp hge⟩
        have hq_ge_D : ∀ i, t ≤ i → i < r → D ≤ q i := by
          intro i hti hir
          rcases hti.eq_or_lt with rfl | hlt
          · exact hDqt
          · exact hDqt.trans (hqm t i hlt hir).le
        have hDx_ge : ∀ i, t ≤ i → i ≤ n → D ≤ x i := by
          intro i hti hin
          have hDxt : D ≤ x t := hDqt.trans (hqle t ht_lt_r)
          rcases hti.eq_or_lt with rfl | hlt
          · exact hDxt
          · exact hDxt.trans (hE.shape.left t i hlt hin).le
        have hyn_sub : y n - D < B := by
          apply (add_lt_add_iff_left D).mp
          rwa [Ordinal.add_sub_cancel_of_le hDyn]
        let x₁ : ℕ → O := replacePrefix x t q
        let y₁ : ℕ → O := replacePrefix y t q
        have hE₁ : E n x₁ y₁ :=
          E_lower_prefix_of_lowerCut hH (y n) n x y rfl hE t (ht_lt_r.le.trans hr)
            (fun i hi => hfix i (hi.trans ht_lt_r))
            q (fun i j hij hjt => hqm i j hij (hjt.trans ht_lt_r))
            hq_lt_D (fun i hi => hqle i (hi.trans ht_lt_r))
        have hy₁_eq : ∀ i, t ≤ i → y₁ i = y i := fun i hti => by
          simp [y₁, replacePrefix, if_neg (not_lt.mpr hti)]
        have hx₁_eq : ∀ i, t ≤ i → x₁ i = x i := fun i hti => by
          simp [x₁, replacePrefix, if_neg (not_lt.mpr hti)]
        have hpref₁ : ∀ i < t, x₁ i = y₁ i ∧ x₁ i < D := fun i hi => by
          simp [x₁, y₁, replacePrefix, hi, hq_lt_D i hi]
        have finish_from_tail
            (hE_hi : E (n - t)
              (fun j => D + replacePrefix (fun l => x (l + t) - D) (r - t) (fun l => q (l + t) - D) j)
              (fun j => D + replacePrefix (fun l => y (l + t) - D) (r - t) (fun l => q (l + t) - D) j)) :
            E n (replacePrefix x r q) (replacePrefix y r q) := by
          have hpre := E_prepend_prefix hE_hi t q
            (fun i j hij hjt => hqm i j hij (hjt.trans ht_lt_r))
            (fun i hi => (hq_lt_D i hi).trans_le le_self_add)
          have hlen : t + (n - t) = n := by omega
          rw [hlen] at hpre
          refine hpre.congr (fun i hi => ?_) (fun i hi => ?_)
          · by_cases hit : i < t
            · simp [prepend, replacePrefix, hit, hit.trans ht_lt_r]
            · by_cases hir : i < r
              · have h1 : i - t < r - t := by omega
                have h2 : i - t + t = i := by omega
                simp only [prepend, replacePrefix, if_neg hit, if_pos hir, if_pos h1, h2]
                exact Ordinal.add_sub_cancel_of_le (hq_ge_D i (not_lt.mp hit) hir)
              · have h1 : ¬ i - t < r - t := by omega
                have h2 : i - t + t = i := by omega
                simp only [prepend, replacePrefix, if_neg hit, if_neg hir, if_neg h1, h2]
                exact Ordinal.add_sub_cancel_of_le (hDx_ge i (not_lt.mp hit) hi)
          · by_cases hit : i < t
            · simp [prepend, replacePrefix, hit, hit.trans ht_lt_r]
            · by_cases hir : i < r
              · have h1 : i - t < r - t := by omega
                have h2 : i - t + t = i := by omega
                simp only [prepend, replacePrefix, if_neg hit, if_pos hir, if_pos h1, h2]
                exact Ordinal.add_sub_cancel_of_le (hq_ge_D i (not_lt.mp hit) hir)
              · have h1 : ¬ i - t < r - t := by omega
                have h2 : i - t + t = i := by omega
                simp only [prepend, replacePrefix, if_neg hit, if_neg hir, if_neg h1, h2]
                exact Ordinal.add_sub_cancel_of_le
                  ((hDx_ge i (not_lt.mp hit) hi).trans (hE.shape.le i hi))
        rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
        · let x' : ℕ → O := fun j => x j - D
          let y' : ℕ → O := fun j => y j - D
          let q' : ℕ → O := fun j => q j - D
          have hE_sub : E n x' y' := by
            have hadd : E n (fun j => D + x' j) (fun j => D + y' j) :=
              hE.congr
                (fun j hj => (Ordinal.add_sub_cancel_of_le (hDx_ge j (by omega) hj)).symm)
                (fun j hj => (Ordinal.add_sub_cancel_of_le
                  ((hDx_ge j (by omega) hj).trans (hE.shape.le j hj))).symm)
            exact (hiso _ _ _).mp hadd
          have hlow := hB.lowerBelow n x' y' hE_sub hyn_sub r hr
            (fun i hi => by simp [x', y', hfix i hi])
            q'
            (fun i j hij hj => by
              apply (add_lt_add_iff_left D).mp
              rw [Ordinal.add_sub_cancel_of_le (hq_ge_D i (by omega) (hij.trans hj)),
                  Ordinal.add_sub_cancel_of_le (hq_ge_D j (by omega) hj)]
              exact hqm i j hij hj)
            (fun i hi => by
              apply (add_lt_add_iff_left D).mp
              rw [Ordinal.add_sub_cancel_of_le (hq_ge_D i (by omega) hi)]
              exact hqB i hi)
            (fun i hi => by
              apply (add_le_add_iff_left D).mp
              rw [Ordinal.add_sub_cancel_of_le (hq_ge_D i (by omega) hi),
                  Ordinal.add_sub_cancel_of_le (hDx_ge i (by omega) (hi.le.trans hr))]
              exact hqle i hi)
          have hadd_low := (hiso _ _ _).mpr hlow
          refine hadd_low.congr (fun j hj => ?_) (fun j hj => ?_)
          · dsimp only [replacePrefix, x', q']
            split_ifs with hjr
            · exact Ordinal.add_sub_cancel_of_le (hq_ge_D j (by omega) hjr)
            · exact Ordinal.add_sub_cancel_of_le (hDx_ge j (by omega) hj)
          · dsimp only [replacePrefix, y', q']
            split_ifs with hjr
            · exact Ordinal.add_sub_cancel_of_le (hq_ge_D j (by omega) hjr)
            · exact Ordinal.add_sub_cancel_of_le ((hDx_ge j (by omega) hj).trans (hE.shape.le j hj))
        · rcases (hDx_ge t le_rfl (ht_lt_r.le.trans hr)).eq_or_lt with hxt_eq | hxt_gt
          · have hE_tail : E (n - t) (fun j => x₁ (j + t)) (fun j => y₁ (j + t)) :=
              E_raise_prefix_eq_of_lowerCut hH n x₁ y₁ hE₁ t (ht_lt_r.le.trans hr)
                hpref₁ (by rw [hx₁_eq t le_rfl, hxt_eq])
            let x' : ℕ → O := fun j => x (j + t) - D
            let y' : ℕ → O := fun j => y (j + t) - D
            let q' : ℕ → O := fun j => q (j + t) - D
            have hE_sub : E (n - t) x' y' := by
              have hadd : E (n - t) (fun j => D + x' j) (fun j => D + y' j) :=
                hE_tail.congr
                  (fun j hj => by
                    rw [hx₁_eq (j + t) (by omega)]
                    exact (Ordinal.add_sub_cancel_of_le (hDx_ge (j + t) (by omega) (by omega))).symm)
                  (fun j hj => by
                    rw [hy₁_eq (j + t) (by omega)]
                    exact (Ordinal.add_sub_cancel_of_le
                      ((hDx_ge (j + t) (by omega) (by omega)).trans (hE.shape.le (j + t) (by omega)))).symm)
              exact (hiso _ _ _).mp hadd
            have hy'top : y' (n - t) < B := by
              simpa [y', Nat.sub_add_cancel (ht_lt_r.le.trans hr)] using hyn_sub
            have hlow := hB.lowerBelow (n - t) x' y' hE_sub hy'top (r - t) (by omega)
              (fun j hj => by simp [x', y', hfix (j + t) (by omega)])
              q'
              (fun i j hij hj => by
                apply (add_lt_add_iff_left D).mp
                rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (i + t) (by omega) (by omega)),
                    Ordinal.add_sub_cancel_of_le (hq_ge_D (j + t) (by omega) (by omega))]
                exact hqm (i + t) (j + t) (by omega) (by omega))
              (fun j hj => by
                apply (add_lt_add_iff_left D).mp
                rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (j + t) (by omega) (by omega))]
                exact hqB (j + t) (by omega))
              (fun j hj => by
                apply (add_le_add_iff_left D).mp
                rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (j + t) (by omega) (by omega)),
                    Ordinal.add_sub_cancel_of_le (hDx_ge (j + t) (by omega) (by omega))]
                exact hqle (j + t) (by omega))
            exact finish_from_tail ((hiso _ _ _).mpr hlow)
          · have hE_tail : E (n - t + 1) (cons D (fun j => x₁ (j + t))) (cons D (fun j => y₁ (j + t))) :=
              E_raise_prefix_lt_of_lowerCut_succ hH n x₁ y₁ hE₁ t (ht_lt_r.le.trans hr)
                hpref₁ (by rw [hx₁_eq t le_rfl]; exact hxt_gt)
            let x' : ℕ → O := cons 0 (fun j => x (j + t) - D)
            let y' : ℕ → O := cons 0 (fun j => y (j + t) - D)
            have hE_sub : E (n - t + 1) x' y' := by
              have hadd : E (n - t + 1) (fun j => D + x' j) (fun j => D + y' j) :=
                hE_tail.congr
                  (fun j hj => by
                    cases j with
                    | zero => simp [cons, x']
                    | succ l =>
                      simp only [cons, x', hx₁_eq (l + t) (by omega)]
                      exact (Ordinal.add_sub_cancel_of_le (hDx_ge (l + t) (by omega) (by omega))).symm)
                  (fun j hj => by
                    cases j with
                    | zero => simp [cons, y']
                    | succ l =>
                      simp only [cons, y', hy₁_eq (l + t) (by omega)]
                      exact (Ordinal.add_sub_cancel_of_le
                        ((hDx_ge (l + t) (by omega) (by omega)).trans (hE.shape.le (l + t) (by omega)))).symm)
              exact (hiso _ _ _).mp hadd
            have hy'top : y' (n - t + 1) < B := by
              simpa [y', cons, Nat.sub_add_cancel (ht_lt_r.le.trans hr)] using hyn_sub
            rcases hDqt.eq_or_lt with hqt_eq | hqt_gt
            · let φ : ℕ → ℕ := fun j => if j = 0 then 0 else j + 1
              have hres := hE_sub.restrict (m := n - t) (φ := φ)
                (fun i j hij hj => by dsimp only [φ]; split_ifs <;> omega)
                (by simp [φ])
                (by dsimp only [φ]; split_ifs <;> omega)
              let x'' : ℕ → O := fun j => x' (φ j)
              let y'' : ℕ → O := fun j => y' (φ j)
              let q' : ℕ → O := fun j => q (j + t) - D
              have hq'0 : q' 0 = 0 := by simp [q', ← hqt_eq]
              have hy''top : y'' (n - t) < B := by
                have hnt_pos : 0 < n - t := by omega
                have hφ_top : φ (n - t) = n - t + 1 := by simp [φ, Nat.ne_of_gt hnt_pos]
                simpa [y'', hφ_top] using hy'top
              have hlow := hB.lowerBelow (n - t) x'' y'' hres hy''top (r - t) (by omega)
                (fun j hj => by
                  cases j with
                  | zero => simp [x'', y'', φ, x', y', cons]
                  | succ l => simp [x'', y'', φ, x', y', cons, hfix (l + 1 + t) (by omega)])
                q'
                (fun i j hij hj => by
                  apply (add_lt_add_iff_left D).mp
                  rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (i + t) (by omega) (by omega)),
                      Ordinal.add_sub_cancel_of_le (hq_ge_D (j + t) (by omega) (by omega))]
                  exact hqm (i + t) (j + t) (by omega) (by omega))
                (fun j hj => by
                  apply (add_lt_add_iff_left D).mp
                  rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (j + t) (by omega) (by omega))]
                  exact hqB (j + t) (by omega))
                (fun j hj => by
                  cases j with
                  | zero => simp [x'', φ, x', cons, hq'0]
                  | succ l =>
                    simp only [x'', φ, Nat.succ_ne_zero, ↓reduceIte, x', cons, q']
                    apply (add_le_add_iff_left D).mp
                    rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (l + 1 + t) (by omega) (by omega)),
                        Ordinal.add_sub_cancel_of_le (hDx_ge (l + 1 + t) (by omega) (by omega))]
                    exact hqle (l + 1 + t) (by omega))
              have hadd_low := (hiso _ _ _).mpr hlow
              refine finish_from_tail (hadd_low.congr (fun j hj => ?_) (fun j hj => ?_))
              · dsimp only [replacePrefix]
                split_ifs with hlt
                · rfl
                · have hjpos : j ≠ 0 := by omega
                  simp [x'', φ, hjpos, x', cons]
              · dsimp only [replacePrefix]
                split_ifs with hlt
                · rfl
                · have hjpos : j ≠ 0 := by omega
                  simp [y'', φ, hjpos, y', cons]
            · let q' : ℕ → O := cons 0 (fun j => q (j + t) - D)
              have hq'1_pos : (0 : O) < q (0 + t) - D := by
                apply (add_lt_add_iff_left D).mp
                rw [Nat.zero_add, add_zero, Ordinal.add_sub_cancel_of_le hDqt]
                exact hqt_gt
              have hlow := hB.lowerBelow (n - t + 1) x' y' hE_sub hy'top (r - t + 1) (by omega)
                (fun j hj => by
                  cases j with
                  | zero => simp [x', y', cons]
                  | succ l => simp [x', y', cons, hfix (l + t) (by omega)])
                q'
                (fun i j hij hj => by
                  cases i with
                  | zero =>
                    cases j with
                    | zero => omega
                    | succ l =>
                      simp only [q', cons]
                      rcases Nat.eq_zero_or_pos l with rfl | hlpos
                      · exact hq'1_pos
                      · apply hq'1_pos.trans
                        apply (add_lt_add_iff_left D).mp
                        rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (0 + t) (by omega) (by omega)),
                            Ordinal.add_sub_cancel_of_le (hq_ge_D (l + t) (by omega) (by omega))]
                        exact hqm (0 + t) (l + t) (by omega) (by omega)
                  | succ l₁ =>
                    cases j with
                    | zero => omega
                    | succ l₂ =>
                      simp only [q', cons]
                      apply (add_lt_add_iff_left D).mp
                      rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (l₁ + t) (by omega) (by omega)),
                          Ordinal.add_sub_cancel_of_le (hq_ge_D (l₂ + t) (by omega) (by omega))]
                      exact hqm (l₁ + t) (l₂ + t) (by omega) (by omega))
                (fun j hj => by
                  cases j with
                  | zero =>
                    have hBpos : (0 : O) < B := lt_of_le_of_lt zero_le hy'top
                    simpa [q', cons] using hBpos
                  | succ l =>
                    simp only [q', cons]
                    apply (add_lt_add_iff_left D).mp
                    rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (l + t) (by omega) (by omega))]
                    exact hqB (l + t) (by omega))
                (fun j hj => by
                  cases j with
                  | zero => simp [q', x', cons]
                  | succ l =>
                    simp only [q', x', cons]
                    apply (add_le_add_iff_left D).mp
                    rw [Ordinal.add_sub_cancel_of_le (hq_ge_D (l + t) (by omega) (by omega)),
                        Ordinal.add_sub_cancel_of_le (hDx_ge (l + t) (by omega) (by omega))]
                    exact hqle (l + t) (by omega))
              have hadd_low := (hiso _ _ _).mpr hlow
              have hE_cons : E (n - t + 1)
                  (cons D (fun j => D + replacePrefix (fun l => x (l + t) - D) (r - t) (fun l => q (l + t) - D) j))
                  (cons D (fun j => D + replacePrefix (fun l => y (l + t) - D) (r - t) (fun l => q (l + t) - D) j)) := by
                refine hadd_low.congr (fun j hj => ?_) (fun j hj => ?_)
                · cases j with
                  | zero => simp [replacePrefix, q', cons]
                  | succ l =>
                    by_cases hlt : l < r - t
                    · have hlt' : l + 1 < r - t + 1 := by omega
                      simp [replacePrefix, hlt, hlt', q', cons]
                    · have hlt' : ¬ l + 1 < r - t + 1 := by omega
                      simp [replacePrefix, hlt, hlt', x', cons]
                · cases j with
                  | zero => simp [replacePrefix, q', cons]
                  | succ l =>
                    by_cases hlt : l < r - t
                    · have hlt' : l + 1 < r - t + 1 := by omega
                      simp [replacePrefix, hlt, hlt', q', cons]
                    · have hlt' : ¬ l + 1 < r - t + 1 := by omega
                      simp [replacePrefix, hlt, hlt', y', cons]
              have hpre := E_prepend_drop_head hE_cons t ht_pos q
                (fun i j hij hjt => hqm i j hij (hjt.trans ht_lt_r))
                hq_lt_D
              have hlen : t + (n - t) = n := by omega
              rw [hlen] at hpre
              refine hpre.congr (fun i hi => ?_) (fun i hi => ?_)
              · by_cases hit : i < t
                · simp [prepend, replacePrefix, hit, hit.trans ht_lt_r]
                · by_cases hir : i < r
                  · have h1 : i - t < r - t := by omega
                    have h2 : i - t + t = i := by omega
                    simp only [prepend, replacePrefix, if_neg hit, if_pos hir, if_pos h1, h2]
                    exact Ordinal.add_sub_cancel_of_le (hq_ge_D i (not_lt.mp hit) hir)
                  · have h1 : ¬ i - t < r - t := by omega
                    have h2 : i - t + t = i := by omega
                    simp only [prepend, replacePrefix, if_neg hit, if_neg hir, if_neg h1, h2]
                    exact Ordinal.add_sub_cancel_of_le (hDx_ge i (not_lt.mp hit) hi)
              · by_cases hit : i < t
                · simp [prepend, replacePrefix, hit, hit.trans ht_lt_r]
                · by_cases hir : i < r
                  · have h1 : i - t < r - t := by omega
                    have h2 : i - t + t = i := by omega
                    simp only [prepend, replacePrefix, if_neg hit, if_pos hir, if_pos h1, h2]
                    exact Ordinal.add_sub_cancel_of_le (hq_ge_D i (not_lt.mp hit) hir)
                  · have h1 : ¬ i - t < r - t := by omega
                    have h2 : i - t + t = i := by omega
                    simp only [prepend, replacePrefix, if_neg hit, if_neg hir, if_neg h1, h2]
                    exact Ordinal.add_sub_cancel_of_le
                      ((hDx_ge i (not_lt.mp hit) hi).trans (hE.shape.le i hi))

/-- **Finite-multiple closure of `LowerCut`:**
`LowerCut (H + 1) → ∀ n : ℕ, LowerCut ((H + 1) * n)`. -/
theorem lowerCut_mul_nat_of_succ {H : O} (hH : LowerCut (H + 1)) :
    ∀ n : ℕ, LowerCut ((H + 1) * (n : O))
  | 0 => by simpa using lowerCut_zero
  | n + 1 => by
    have hmul : (H + 1) * ((n + 1 : ℕ) : O) = (H + 1) + (H + 1) * (n : O) := by
      induction n with
      | zero => simp
      | succ m ih =>
        have h1 : (H + 1) * ((m + 2 : ℕ) : O) = (H + 1) * ((m + 1 : ℕ) : O) + (H + 1) := by
          rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        have h2 : (H + 1) * ((m + 1 : ℕ) : O) = (H + 1) * (m : O) + (H + 1) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        calc
          (H + 1) * ((m + 2 : ℕ) : O) = (H + 1) * ((m + 1 : ℕ) : O) + (H + 1) := h1
          _ = ((H + 1) + (H + 1) * (m : O)) + (H + 1) := by rw [ih]
          _ = (H + 1) + ((H + 1) * (m : O) + (H + 1)) := add_assoc _ _ _
          _ = (H + 1) + (H + 1) * ((m + 1 : ℕ) : O) := by rw [← h2]
    rw [hmul]
    exact lowerCut_add_of_succ hH (lowerCut_mul_nat_of_succ hH n)

/-- **`ω`-multiple closure of `LowerCut`:**
`LowerCut (H + 1) → LowerCut ((H + 1) * ω)`. -/
theorem lowerCut_mul_omega_of_succ {H : O} (hH : LowerCut (H + 1)) :
    LowerCut ((H + 1) * ω) := by
  have hsup : (⨆ n : ℕ, (H + 1) * (n : O)) = (H + 1) * ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun n => mul_le_mul_right (natCast_lt_omega0 n).le (H + 1))
    · rw [← Ordinal.iSup_natCast, mul_iSup]
  rw [← hsup]
  exact lowerCut_iSup_nat (fun n => (H + 1) * (n : O))
    (fun m n hmn => mul_le_mul_right (Nat.cast_le.mpr hmn) (H + 1))
    (lowerCut_mul_nat_of_succ hH)

/-- Additive closure of `RelCut` via `LowerCut`. -/
theorem relCut_add_of_lowerCut_succ {H B : O}
    (hH : LowerCut (H + 1)) (hB : LowerCut B) : RelCut ((H + 1) + B) :=
  relCut_of_lowerCut (lowerCut_add_of_succ hH hB)

/-- `ω`-multiple closure of `RelCut` via `LowerCut`. -/
theorem relCut_mul_omega_of_lowerCut_succ {H : O}
    (hH : LowerCut (H + 1)) : RelCut ((H + 1) * ω) :=
  relCut_of_lowerCut (lowerCut_mul_omega_of_succ hH)

end LowerCutAlgebra

/-! ### Section 2: `LowerCut`-Absorption and `ω`-Bootstrapping for `S_E`, `S_min`, and `C_E` -/

section StageAndCoreAbsorption

private theorem lt_stageOne_exists_leastTop (hreg : OmegaRegular O) {b : O}
    (hb : b < (iterCore hreg 1).1) :
    ∃ (k : ℕ) (D : PosDemand (k + 1)) (t : O), LeastTop D t ∧ b ≤ t := by
  have hmem : b ∈ stepCoreSet (iterCore hreg 0).1 := by
    change b ∈ Set.Iio (leastStrictBound hreg (stepCoreSet_countable (iterCore hreg 0).2)) at hb
    rwa [Iio_leastStrictBound_eq hreg _ (fun hx yx => stepCoreSet_downward hx yx)] at hb
  have hbot : (iterCore hreg 0).1 = 0 :=
    le_antisymm (botElem_le hreg 0) zero_le
  rcases hmem with hlt0 | hunion
  · rw [Set.mem_Iio, hbot] at hlt0
    exact absurd hlt0 (not_lt_of_ge zero_le)
  · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hbt⟩ := hunion
    have hnone : ∀ i, q.1 i = none := by
      intro i
      cases hq : q.1 i with
      | none => rfl
      | some p =>
        exfalso
        have hp : p.1 < 0 := hbot ▸ p.2
        exact not_lt_of_ge zero_le hp
    have hreal_iff : ∀ v : Fin (k + 1) → O, RealizesParam q v ↔ Realizes q.2 v := by
      intro v
      constructor
      · exact fun h => h.1
      · intro hv
        refine ⟨hv, fun i p hp => by rw [hnone i] at hp; cases hp⟩
    refine ⟨k, q.2, t, ?_, hbt⟩
    refine ⟨?_, fun w hw => ht.2 w ((hreal_iff w).mpr hw)⟩
    obtain ⟨v, hv, hvtop⟩ := ht.1
    exact ⟨v, (hreal_iff v).mp hv, hvtop⟩

private theorem leastTop_lt_stageOne (hreg : OmegaRegular O) {k : ℕ}
    {D : PosDemand (k + 1)} {t : O} (hlt : LeastTop D t) :
    t < (iterCore hreg 1).1 := by
  let q : ParamDemand (iterCore hreg 0).1 (k + 1) := ⟨fun _ => none, D⟩
  have hltp : LeastTopParam q t := by
    refine ⟨?_, fun w hw => hlt.2 w hw.1⟩
    obtain ⟨v, hv, hvtop⟩ := hlt.1
    exact ⟨v, ⟨hv, fun _ _ hp => by cases hp⟩, hvtop⟩
  have hmem : t ∈ stepCoreSet (iterCore hreg 0).1 :=
    Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q⟩, t, hltp, le_rfl⟩)
  change t ∈ Set.Iio (leastStrictBound hreg (stepCoreSet_countable (iterCore hreg 0).2))
  rwa [Iio_leastStrictBound_eq hreg _ (fun hx yx => stepCoreSet_downward hx yx)]

/-- **General `LowerCut` left-shift closure of `Iio S_E`:**
if `LowerCut (H + 1)` holds and `b < S_E`, then `(H + 1) + b < S_E`. -/
theorem add_lt_stageOne_of_lowerCut_succ (hreg : OmegaRegular O) {H b : O}
    (hH : LowerCut (H + 1)) (hb : b < (iterCore hreg 1).1) :
    (H + 1) + b < (iterCore hreg 1).1 := by
  classical
  set D : O := H + 1
  have hiso : ShiftIsoE D := shiftIsoE_of_lowerCut_succ hH
  obtain ⟨k₂, D₂, t, hlt₂, hbt⟩ := lt_stageOne_exists_leastTop hreg hb
  obtain ⟨k₁, D₁, i₁, hlc₁, v₁, hv₁, hv₁i₁, htop₁⟩ := hH.pinnedDownIn H (lt_add_one H)
  have hv₁_last : v₁ (Fin.last k₁) = H := by
    apply le_antisymm (Order.le_of_lt_add_one htop₁)
    rw [← hv₁i₁]
    exact hv₁.1.monotone (Fin.le_last i₁)
  obtain ⟨v₂, hv₂, hv₂_top⟩ := hlt₂.1
  let k : ℕ := k₁ + 1 + k₂
  let Dcat : PosDemand (k + 1) :=
    D₁.image (liftRowLeft (k₂ := k₂)) ∪ D₂.image (liftRowRight (k₁ := k₁))
  let v : Fin (k + 1) → O := fun j =>
    if hj : j.1 < k₁ + 1 then v₁ ⟨j.1, hj⟩ else D + v₂ ⟨j.1 - (k₁ + 1), by omega⟩
  have hv_left (j : Fin (k₁ + 1)) : v ⟨j.1, by omega⟩ = v₁ j := by
    simp only [v, dif_pos j.2]
  have hv_right (j : Fin (k₂ + 1)) : v ⟨k₁ + 1 + j.1, by omega⟩ = D + v₂ j := by
    have hnot : ¬ k₁ + 1 + j.1 < k₁ + 1 := by omega
    simp only [v, dif_neg hnot]
    congr 2; apply Fin.ext; dsimp; omega
  have hv_mono : StrictMono v := by
    intro j₁ j₂ h12
    change j₁.1 < j₂.1 at h12
    by_cases h1 : j₁.1 < k₁ + 1 <;> by_cases h2 : j₂.1 < k₁ + 1
    · simp only [v, dif_pos h1, dif_pos h2]; exact hv₁.1 h12
    · simp only [v, dif_pos h1, dif_neg h2]
      have hle1 : v₁ ⟨j₁.1, h1⟩ ≤ H := hv₁_last ▸ hv₁.1.monotone (Fin.le_last ⟨j₁.1, h1⟩)
      exact (hle1.trans_lt (lt_add_one H)).trans_le le_self_add
    · omega
    · simp only [v, dif_neg h1, dif_neg h2]
      exact add_lt_add_right (hv₂.1 (by change j₁.1 - (k₁ + 1) < j₂.1 - (k₁ + 1); omega)) D
  have hv_real : Realizes Dcat v := by
    refine ⟨hv_mono, fun r hr => ?_⟩
    rcases Finset.mem_union.mp hr with hr₁ | hr₂
    · obtain ⟨r₁, hr₁', rfl⟩ := Finset.mem_image.mp hr₁
      refine (hv₁.2 r₁ hr₁').congr (fun l hl => ?_) (fun l hl => ?_)
      · simp [liftRowLeft, padIdx, hl, hv_left]
      · simp [liftRowLeft, padIdx, hl, hv_left]
    · obtain ⟨r₂, hr₂', rfl⟩ := Finset.mem_image.mp hr₂
      have hshift := (hiso r₂.1.1
        (padIdx v₂ (v₂ 0) r₂.2.1)
        (padIdx v₂ (v₂ 0) r₂.2.2)).mpr (hv₂.2 r₂ hr₂')
      refine hshift.congr (fun l hl => ?_) (fun l hl => ?_)
      · simp [liftRowRight, padIdx, hl, hv_right]
      · simp [liftRowRight, padIdx, hl, hv_right]
  have hv_last : v (Fin.last k) = D + t := by
    have hlast_eq : Fin.last k = (⟨k₁ + 1 + (Fin.last k₂).1, by omega⟩ : Fin (k + 1)) := by
      ext; simp [k]
    rw [hlast_eq, hv_right (Fin.last k₂), hv₂_top]
  have hleast_cat : LeastTop Dcat (D + t) := by
    refine ⟨⟨v, hv_real, hv_last⟩, fun w hw => ?_⟩
    let w₁ : Fin (k₁ + 1) → O := fun j => w ⟨j.1, by omega⟩
    have hw₁_real : Realizes D₁ w₁ := by
      refine ⟨fun x y hxy => hw.1 (by simp only [Fin.lt_def]; exact hxy), fun r₁ hr₁ => ?_⟩
      have hr' : liftRowLeft (k₂ := k₂) r₁ ∈ Dcat :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr₁)
      refine (hw.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
      · simp [liftRowLeft, padIdx, w₁]
      · simp [liftRowLeft, padIdx, w₁]
    have hH_le : H ≤ w ⟨k₁, by omega⟩ :=
      (hlc₁.2 w₁ hw₁_real).trans (hw₁_real.1.monotone (Fin.le_last i₁))
    have hD_le_right (j : Fin (k₂ + 1)) : D ≤ w ⟨k₁ + 1 + j.1, Nat.add_lt_add_left j.2 (k₁ + 1)⟩ := by
      have hlt_fin : (⟨k₁, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ k₁) (Nat.le_add_right _ _))⟩ : Fin (k + 1)) <
          ⟨k₁ + 1 + j.1, Nat.add_lt_add_left j.2 (k₁ + 1)⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k₁) (Nat.le_add_right _ _))
      exact Order.add_one_le_iff.mpr (hH_le.trans_lt (hw.1 hlt_fin))
    let w₂ : Fin (k₂ + 1) → O := fun j => w ⟨k₁ + 1 + j.1, by omega⟩ - D
    have hDw₂ (j : Fin (k₂ + 1)) : D + w₂ j = w ⟨k₁ + 1 + j.1, by omega⟩ :=
      Ordinal.add_sub_cancel_of_le (hD_le_right j)
    have hw₂_real : Realizes D₂ w₂ := by
      refine ⟨fun x y hxy => ?_, fun r₂ hr₂ => ?_⟩
      · apply (add_lt_add_iff_left D).mp
        rw [hDw₂ x, hDw₂ y]
        exact hw.1 (by simp only [Fin.lt_def]; exact Nat.add_lt_add_left hxy _)
      · have hr' : liftRowRight (k₁ := k₁) r₂ ∈ Dcat :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr₂)
        have hE_add : E r₂.1.1 (fun l => D + padIdx w₂ (w₂ 0) r₂.2.1 l)
            (fun l => D + padIdx w₂ (w₂ 0) r₂.2.2 l) := by
          refine (hw.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
          · have hl' : l < r₂.1.1 + 1 := Nat.lt_succ_of_le hl
            simp [liftRowRight, padIdx, hl', hDw₂]
          · have hl' : l < r₂.1.1 + 1 := Nat.lt_succ_of_le hl
            simp [liftRowRight, padIdx, hl', hDw₂]
        exact (hiso _ _ _).mp hE_add
    have ht_le : t ≤ w₂ (Fin.last k₂) := hlt₂.2 w₂ hw₂_real
    have hlast_eq : Fin.last k = (⟨k₁ + 1 + (Fin.last k₂).1, by omega⟩ : Fin (k + 1)) := by
      ext; simp [k]
    rw [hlast_eq, ← hDw₂ (Fin.last k₂)]
    exact add_le_add_right ht_le D
  exact (add_le_add_right hbt D).trans_lt (leastTop_lt_stageOne hreg hleast_cat)

/-- **General `LowerCut`-absorption of `S_E`:**
`LowerCut (H + 1) → (H + 1) + S_E = S_E`. -/
theorem add_stageOne_eq_of_lowerCut_succ (hreg : OmegaRegular O) {H : O}
    (hH : LowerCut (H + 1)) :
    (H + 1) + (iterCore hreg 1).1 = (iterCore hreg 1).1 := by
  have hD_le : H + 1 ≤ (iterCore hreg 1).1 := lowerCut_le_stageOne hreg hH
  apply le_antisymm _ le_add_self
  by_contra! hlt
  let b : O := (iterCore hreg 1).1 - (H + 1)
  have hDb : (H + 1) + b = (iterCore hreg 1).1 := Ordinal.add_sub_cancel_of_le hD_le
  have hb_lt : b < (iterCore hreg 1).1 := (add_lt_add_iff_left (H + 1)).mp (hDb.symm ▸ hlt)
  exact lt_irrefl _ (hDb ▸ add_lt_stageOne_of_lowerCut_succ hreg hH hb_lt)

/-- **General `ω`-bootstrapping of `S_E` from any successor `LowerCut`:**
`LowerCut (H + 1) → (H + 1) * ω ≤ S_E`. -/
theorem mul_omega_le_stageOne_of_lowerCut_succ (hreg : OmegaRegular O) {H : O}
    (hH : LowerCut (H + 1)) :
    (H + 1) * ω ≤ (iterCore hreg 1).1 :=
  lowerCut_le_stageOne hreg (lowerCut_mul_omega_of_succ hH)

/-- **General `LowerCut` left-shift closure of `Iio S_min`:**
if `LowerCut (H + 1)` holds and `b < S_min`, then `(H + 1) + b < S_min`. -/
theorem add_lt_coordMinBound_of_lowerCut_succ (hreg : OmegaRegular O) {H b : O}
    (hH : LowerCut (H + 1)) (hb : b < coordMinBound hreg) :
    (H + 1) + b < coordMinBound hreg := by
  classical
  set D : O := H + 1
  have hiso : ShiftIsoE D := shiftIsoE_of_lowerCut_succ hH
  have hmem : b ∈ Set.Iio (coordMinBound hreg) := hb
  rw [Iio_coordMinBound_eq hreg] at hmem
  obtain ⟨_, ⟨⟨k₂, D₂⟩, rfl⟩, w₂, hw₂, hbw₂⟩ := hmem
  dsimp only at w₂ hw₂ hbw₂
  obtain ⟨k₁, D₁, i₁, hlc₁, v₁, hv₁, hv₁i₁, htop₁⟩ := hH.pinnedDownIn H (lt_add_one H)
  obtain ⟨w₁, hw₁, hw₁_le⟩ := exists_coordMinimal_le hv₁
  have hw₁_last : w₁ (Fin.last k₁) = H := by
    apply le_antisymm
    · exact (hw₁_le (Fin.last k₁)).trans (Order.le_of_lt_add_one htop₁)
    · exact (hlc₁.2 w₁ hw₁.1).trans (hw₁.1.1.monotone (Fin.le_last i₁))
  let k : ℕ := k₁ + 1 + k₂
  let Dcat : PosDemand (k + 1) :=
    D₁.image (liftRowLeft (k₂ := k₂)) ∪ D₂.image (liftRowRight (k₁ := k₁))
  let w : Fin (k + 1) → O := fun j =>
    if hj : j.1 < k₁ + 1 then w₁ ⟨j.1, hj⟩ else D + w₂ ⟨j.1 - (k₁ + 1), by omega⟩
  have hw_left (j : Fin (k₁ + 1)) : w ⟨j.1, by omega⟩ = w₁ j := by
    simp only [w, dif_pos j.2]
  have hw_right (j : Fin (k₂ + 1)) : w ⟨k₁ + 1 + j.1, by omega⟩ = D + w₂ j := by
    have hnot : ¬ k₁ + 1 + j.1 < k₁ + 1 := by omega
    simp only [w, dif_neg hnot]
    congr 2; apply Fin.ext; dsimp; omega
  have hw_mono : StrictMono w := by
    intro j₁ j₂ h12
    change j₁.1 < j₂.1 at h12
    by_cases h1 : j₁.1 < k₁ + 1 <;> by_cases h2 : j₂.1 < k₁ + 1
    · simp only [w, dif_pos h1, dif_pos h2]; exact hw₁.1.1 h12
    · simp only [w, dif_pos h1, dif_neg h2]
      have hle1 : w₁ ⟨j₁.1, h1⟩ ≤ H := hw₁_last ▸ hw₁.1.1.monotone (Fin.le_last ⟨j₁.1, h1⟩)
      exact (hle1.trans_lt (lt_add_one H)).trans_le le_self_add
    · omega
    · simp only [w, dif_neg h1, dif_neg h2]
      exact add_lt_add_right (hw₂.1.1 (by change j₁.1 - (k₁ + 1) < j₂.1 - (k₁ + 1); omega)) D
  have hw_real : Realizes Dcat w := by
    refine ⟨hw_mono, fun r hr => ?_⟩
    rcases Finset.mem_union.mp hr with hr₁ | hr₂
    · obtain ⟨r₁, hr₁', rfl⟩ := Finset.mem_image.mp hr₁
      refine (hw₁.1.2 r₁ hr₁').congr (fun l hl => ?_) (fun l hl => ?_)
      · simp [liftRowLeft, padIdx, hl, hw_left]
      · simp [liftRowLeft, padIdx, hl, hw_left]
    · obtain ⟨r₂, hr₂', rfl⟩ := Finset.mem_image.mp hr₂
      have hshift := (hiso r₂.1.1
        (padIdx w₂ (w₂ 0) r₂.2.1)
        (padIdx w₂ (w₂ 0) r₂.2.2)).mpr (hw₂.1.2 r₂ hr₂')
      refine hshift.congr (fun l hl => ?_) (fun l hl => ?_)
      · simp [liftRowRight, padIdx, hl, hw_right]
      · simp [liftRowRight, padIdx, hl, hw_right]
  have hw_cmin : CoordMinimal Dcat w := by
    refine ⟨hw_real, fun u hu hule => ?_⟩
    let u₁ : Fin (k₁ + 1) → O := fun j => u ⟨j.1, by omega⟩
    have hu₁_real : Realizes D₁ u₁ := by
      refine ⟨fun x y hxy => hu.1 (by simp only [Fin.lt_def]; exact hxy), fun r₁ hr₁ => ?_⟩
      have hr' : liftRowLeft (k₂ := k₂) r₁ ∈ Dcat :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr₁)
      refine (hu.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
      · simp [liftRowLeft, padIdx, u₁]
      · simp [liftRowLeft, padIdx, u₁]
    have hu₁_le : ∀ j, u₁ j ≤ w₁ j := fun j => by
      simpa only [u₁, hw_left] using hule ⟨j.1, by omega⟩
    have hu₁_eq : u₁ = w₁ := hw₁.2 u₁ hu₁_real hu₁_le
    have hH_eq : u ⟨k₁, by omega⟩ = H := by
      have := congrFun hu₁_eq (Fin.last k₁)
      simpa [u₁, hw₁_last] using this
    have hD_le_right (j : Fin (k₂ + 1)) : D ≤ u ⟨k₁ + 1 + j.1, Nat.add_lt_add_left j.2 (k₁ + 1)⟩ := by
      have hlt_fin : (⟨k₁, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ k₁) (Nat.le_add_right _ _))⟩ : Fin (k + 1)) <
          ⟨k₁ + 1 + j.1, Nat.add_lt_add_left j.2 (k₁ + 1)⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k₁) (Nat.le_add_right _ _))
      exact Order.add_one_le_iff.mpr (hH_eq ▸ hu.1 hlt_fin)
    let u₂ : Fin (k₂ + 1) → O := fun j => u ⟨k₁ + 1 + j.1, by omega⟩ - D
    have hDu₂ (j : Fin (k₂ + 1)) : D + u₂ j = u ⟨k₁ + 1 + j.1, by omega⟩ :=
      Ordinal.add_sub_cancel_of_le (hD_le_right j)
    have hu₂_real : Realizes D₂ u₂ := by
      refine ⟨fun x y hxy => ?_, fun r₂ hr₂ => ?_⟩
      · apply (add_lt_add_iff_left D).mp
        rw [hDu₂ x, hDu₂ y]
        exact hu.1 (by simp only [Fin.lt_def]; exact Nat.add_lt_add_left hxy _)
      · have hr' : liftRowRight (k₁ := k₁) r₂ ∈ Dcat :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr₂)
        have hE_add : E r₂.1.1 (fun l => D + padIdx u₂ (u₂ 0) r₂.2.1 l)
            (fun l => D + padIdx u₂ (u₂ 0) r₂.2.2 l) := by
          refine (hu.2 _ hr').congr (fun l hl => ?_) (fun l hl => ?_)
          · have hl' : l < r₂.1.1 + 1 := Nat.lt_succ_of_le hl
            simp [liftRowRight, padIdx, hl', hDu₂]
          · have hl' : l < r₂.1.1 + 1 := Nat.lt_succ_of_le hl
            simp [liftRowRight, padIdx, hl', hDu₂]
        exact (hiso _ _ _).mp hE_add
    have hu₂_le : ∀ j, u₂ j ≤ w₂ j := fun j => by
      apply (add_le_add_iff_left D).mp
      rw [hDu₂ j, ← hw_right j]
      exact hule ⟨k₁ + 1 + j.1, by omega⟩
    have hu₂_eq : u₂ = w₂ := hw₂.2 u₂ hu₂_real hu₂_le
    funext j
    by_cases hj : j.1 < k₁ + 1
    · have h1 := congrFun hu₁_eq ⟨j.1, hj⟩
      simpa only [u₁, w, dif_pos hj] using h1
    · let j₂ : Fin (k₂ + 1) := ⟨j.1 - (k₁ + 1), by omega⟩
      have hj_eq : j = ⟨k₁ + 1 + j₂.1, by omega⟩ := by ext; simp [j₂]; omega
      rw [hj_eq, ← hDu₂ j₂, hw_right j₂, congrFun hu₂_eq j₂]
  have hw_last : w (Fin.last k) = D + w₂ (Fin.last k₂) := by
    have hlast_eq : Fin.last k = (⟨k₁ + 1 + (Fin.last k₂).1, by omega⟩ : Fin (k + 1)) := by
      ext; simp [k]
    rw [hlast_eq, hw_right (Fin.last k₂)]
  have hin : D + b ∈ coordMinSet := by
    refine Set.mem_iUnion.mpr ⟨⟨k, Dcat⟩, w, hw_cmin, ?_⟩
    rw [hw_last]
    exact add_le_add_right hbw₂ D
  rw [← Iio_coordMinBound_eq hreg] at hin
  exact hin

/-- **General `LowerCut`-absorption of `S_min`:**
`LowerCut (H + 1) → (H + 1) + S_min = S_min`. -/
theorem add_coordMinBound_eq_of_lowerCut_succ (hreg : OmegaRegular O) {H : O}
    (hH : LowerCut (H + 1)) :
    (H + 1) + coordMinBound hreg = coordMinBound hreg := by
  have hD_le : H + 1 ≤ coordMinBound hreg :=
    (lowerCut_le_stageOne hreg hH).trans (stageOne_le_coordMinBound hreg)
  apply le_antisymm _ le_add_self
  by_contra! hlt
  let b : O := coordMinBound hreg - (H + 1)
  have hDb : (H + 1) + b = coordMinBound hreg := Ordinal.add_sub_cancel_of_le hD_le
  have hb_lt : b < coordMinBound hreg := (add_lt_add_iff_left (H + 1)).mp (hDb.symm ▸ hlt)
  exact lt_irrefl _ (hDb ▸ add_lt_coordMinBound_of_lowerCut_succ hreg hH hb_lt)

/-- **General `ω`-bootstrapping of `S_min` from any successor `LowerCut`:**
`LowerCut (H + 1) → (H + 1) * ω ≤ S_min`. -/
theorem mul_omega_le_coordMinBound_of_lowerCut_succ (hreg : OmegaRegular O) {H : O}
    (hH : LowerCut (H + 1)) :
    (H + 1) * ω ≤ coordMinBound hreg :=
  (mul_omega_le_stageOne_of_lowerCut_succ hreg hH).trans (stageOne_le_coordMinBound hreg)

/-- **General `LowerCut`-absorption of the least core point `C_E`:**
`LowerCut (H + 1) → IsLeast Core c → H + 1 ≤ c → (H + 1) + c = c`. -/
theorem add_leastCore_eq_of_lowerCut_succ {H c : O} (hH : LowerCut (H + 1))
    (hc : IsLeast {x : O | Core x} c) (hDc : H + 1 ≤ c) :
    (H + 1) + c = c :=
  add_leastCore_eq_of_shiftIsoE (shiftIsoE_of_lowerCut_succ hH) hc hDc

end StageAndCoreAbsorption

/-! ### Section 3: Unconditional ZFC Proof of `LowerCut (ε₀ · ω + 3)` -/

section LowerCutEps0MulOmegaAddThree

private lemma add_two_eq (x : O) : x + 2 = (x + 1) + 1 := by
  rw [show (2 : O) = 1 + 1 from by norm_num, add_assoc]

private lemma add_three_eq (x : O) : x + 3 = (x + 2) + 1 := by
  rw [show (3 : O) = 2 + 1 from by norm_num, add_assoc]

private lemma E_lower_roof {m : ℕ} {u v : ℕ → O} (hE : E m u v) {c : O}
    (huc : u m ≤ c) (hcv : c ≤ v m) (hvc : ∀ i < m, v i < c) :
    E m u (fun i => if i = m then c else v i) := by
  refine unfold_E.mpr ⟨⟨hE.shape.left, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    rcases hj.eq_or_lt with rfl | hjlt
    · simp only [if_neg hij.ne, ↓reduceIte]; exact hvc i hij
    · simp only [if_neg (hij.trans hjlt).ne, if_neg hjlt.ne]; exact hE.shape.right i j hij hj
  · intro i hi
    rcases hi.eq_or_lt with rfl | hilt
    · simp only [↓reduceIte]; exact huc
    · simp only [if_neg hilt.ne]; exact hE.shape.le i hi
  · have hlow' : ∀ p ∈ F, p < c := by simpa using hlow
    obtain ⟨f, rf⟩ := hE.respond F (fun p hp => (hlow' p hp).trans_le hcv)
    refine ⟨f, rf.mono, rf.fix, ?_, rf.bound, rf.keep⟩
    intro i hi hmem
    have hne : i ≠ m := by
      intro h; subst h; simp only [↓reduceIte] at hmem; exact lt_irrefl c (hlow' c hmem)
    simp only [if_neg hne] at hmem ⊢
    exact rf.pin i hi hmem

private lemma E_widen_top_succ {k : ℕ} {x y : ℕ → O} (hE : E (k + 1) x y) {a : O}
    (hxa : x (k + 1) ≤ a) (hay : a ≤ y (k + 1)) :
    E (k + 1) (fun i => if i = k + 1 then a else x i) y := by
  refine unfold_E.mpr ⟨⟨?_, hE.shape.right, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    rcases hj.eq_or_lt with rfl | hjlt
    · simp only [↓reduceIte, if_neg hij.ne]
      exact (hE.shape.left i (k + 1) hij le_rfl).trans_le hxa
    · simp only [if_neg (hij.trans hjlt).ne, if_neg hjlt.ne]
      exact hE.shape.left i j hij hj
  · intro i hi
    rcases hi.eq_or_lt with rfl | hilt
    · simpa using hay
    · simp only [if_neg hilt.ne]
      exact hE.shape.le i hi
  · obtain ⟨f, rf⟩ := hE.respond F low
    refine ⟨f, rf.mono, ?_, ?_, ?_, rf.keep⟩
    · intro p hp hlt
      simp only [Nat.zero_ne_add_one, ↓reduceIte] at hlt
      exact rf.fix p hp hlt
    · intro i hi hyF
      have hne : i ≠ k + 1 := by
        intro h; subst h; exact lt_irrefl _ (low _ hyF)
      simp only [if_neg hne]
      exact rf.pin i hi hyF
    · intro p hp
      simp only [↓reduceIte]
      exact (rf.bound p hp).trans_le hxa

private lemma not_reach_zero_pos {b : O} (hb : (0 : O) < b) : ¬ Reach 0 b := by
  intro hR
  obtain ⟨f, rf⟩ := hR.respond {0} (fun p hp => by
    rw [Finset.mem_singleton.mp hp]; exact hb)
  exact not_lt_of_ge zero_le (rf.bound 0 (Finset.mem_singleton_self 0))

private lemma pureR1_zero_right_eq' {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

private lemma push_multiples_ge_le_omega
    {F : Finset O} {f : O → O}
    (hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q : ℕ} (hq : 1 ≤ q) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_le : v_target ≤ eps0 * ω)
    (hu_lt_v : u_target < v_target) (hu_ge : eps0 * (q : O) ≤ u_target)
    (hfu : f v_target = u_target)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
  have hu_lt_omega : u_target < eps0 * ω := hu_lt_v.trans_le hv_le
  obtain ⟨qu, ru, hru_lt, hu_eq⟩ := lt_eps0_mul_omega_iff.mp hu_lt_omega
  have hq_le_qu : q ≤ qu := by
    have hle := hu_ge
    rw [hu_eq, ← add_zero (eps0 * (q : O))] at hle
    rcases (eps0_mul_add_le_iff eps0_pos hru_lt).mp hle with hlt | ⟨rfl, _⟩
    · exact hlt.le
    · exact le_rfl
  have hR_mul_v : ∀ j : ℕ, 1 ≤ j → j ≤ q → Reach (eps0 * (j : O)) v_target := by
    intro j hj1 hjq
    rcases hv_le.eq_or_lt with rfl | hv_lt
    · exact reach_eps0_mul_omega hj1
    · obtain ⟨qv, rv, hrv_lt, hv_eq⟩ := lt_eps0_mul_omega_iff.mp hv_lt
      have hqu_le_qv : qu ≤ qv := by
        have hle := hu_lt_v.le
        rw [hu_eq, hv_eq] at hle
        rcases (eps0_mul_add_le_iff hru_lt hrv_lt).mp hle with hlt | ⟨rfl, _⟩
        · exact hlt.le
        · exact le_rfl
      rw [hv_eq]
      exact reach_eps0_mul_of_le hj1 (hjq.trans (hq_le_qu.trans hqu_le_qv)) hrv_lt
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hRf : Reach (f (eps0 * ((1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul 1 le_rfl hq) _ hv_mem (hR_mul_v 1 le_rfl hq)
      have hu_ge_eps0 : eps0 ≤ u_target := by
        have h1 : eps0 * ((1 : ℕ) : O) ≤ eps0 * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr hq) eps0
        simpa using h1.trans hu_ge
      simpa using cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hRf hu_ge_eps0
    · have hprev : eps0 * (j : O) ≤ f (eps0 * (j : O)) := ihj hjpos (by omega)
      have hlt_step : f (eps0 * (j : O)) < f (eps0 * ((j + 1 : ℕ) : O)) := by
        refine hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq) ?_
        exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : eps0 * (j : O) < f (eps0 * ((j + 1 : ℕ) : O)) := hprev.trans_lt hlt_step
      have hsub_lt : f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O) < eps0 := by
        have h1 : eps0 * (j : O) + (f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O)) <
            eps0 * (j : O) + eps0 := by
          rw [Ordinal.add_sub_cancel_of_le hge_j.le]
          have hmul : eps0 * (j : O) + eps0 = eps0 * ((j + 1 : ℕ) : O) := by
            push_cast; rw [mul_add, mul_one]
          rwa [hmul]
        exact (add_lt_add_iff_left _).mp h1
      set s : O := f (eps0 * ((j + 1 : ℕ) : O)) - eps0 * (j : O)
      have hs_eq : f (eps0 * ((j + 1 : ℕ) : O)) = eps0 * (j : O) + s :=
        (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : (0 : O) < s := by
        by_contra! hs0
        have hs_zero : s = 0 := le_antisymm hs0 zero_le
        rw [hs_eq, hs_zero, add_zero] at hge_j
        exact lt_irrefl _ hge_j
      have hRf_next : Reach (f (eps0 * ((j + 1 : ℕ) : O))) u_target := by
        rw [← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem (hR_mul_v (j + 1) (by omega) hjq)
      have hspec : ReachSpec (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) := by
        rw [← hs_eq, ← hu_eq]
        exact (reach_lt_eps0_mul_omega_iff hu_lt_omega).mp hRf_next
      rcases (reachSpec_iff hsub_lt hru_lt).mp hspec with ⟨hj0, _, _⟩ | ⟨_, hjeq, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

/-- **All-roof interior no-move through `≤ ε₀ · ω`:**
for every `E m u v` of arbitrary roof `v m`, if `i < m` and `v i ≤ ε₀ · ω`, then `u i = v i`. -/
private theorem E_eq_of_y_le_eps0_mul_omega {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hvi : v i ≤ eps0 * ω) : u i = v i := by
  classical
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hu_ge_eps0 : eps0 ≤ u i := by
    by_contra! hlt
    exact hne (ordinal_eq_of_x_lt_eps0 hE hi hlt)
  obtain ⟨q₁, r₁, hr₁, hu_eq⟩ := lt_eps0_mul_omega_iff.mp (hlt_uv.trans_le hvi)
  have hq1_pos : 1 ≤ q₁ := by
    by_contra! hq0
    have hq_zero : q₁ = 0 := by omega
    rw [hu_eq, hq_zero] at hu_ge_eps0
    simp only [Nat.cast_zero, mul_zero, zero_add] at hu_ge_eps0
    exact not_lt_of_ge hu_ge_eps0 hr₁
  have hsplit : (∀ x < eps0, eps0 * (q₁ : O) + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = eps0 * (q₁ : O) + r₂ := by
    rcases hvi.eq_or_lt with hvi_eq | hvi_lt
    · left
      intro x hx
      rw [hvi_eq]
      exact eps0_mul_nat_add_lt_eps0_mul_omega q₁ hx
    · obtain ⟨q₂, r₂, hr₂, hv_eq⟩ := lt_eps0_mul_omega_iff.mp hvi_lt
      rw [hu_eq, hv_eq] at hlt_uv
      rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt_uv with hq_lt | ⟨rfl, hr_lt⟩
      · left
        intro x hx
        rw [hv_eq]
        exact (eps0_mul_add_lt_iff hx hr₂).mpr (Or.inl hq_lt)
      · exact Or.inr ⟨r₂, hr_lt, hr₂, hv_eq⟩
  rcases hsplit with hall_lt | ⟨r₂, hr_lt, hr₂, hv_eq⟩
  · have hr1s_lt : r₁ + 1 < eps0 := by
      rw [← omega_opow_eps0]
      exact Ordinal.isPrincipal_add_omega0_opow eps0
        (by simpa [omega_opow_eps0] using hr₁)
        (by
          have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
          simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + 1 < omegaTower n := by
      by_contra! hall
      exact not_le_of_gt hr1s_lt (Ordinal.iSup_le hall)
    let c : O := omegaTower (n + 1)
    have hc_lt : c < eps0 := omegaTower_lt_eps0 (n + 1)
    have hr1s_c : r₁ + 1 < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
    have hend : ∀ s ≤ r₁ + 1, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
      intro s hs rn hrn
      have hs_lt : rn.repr < ω ^ omegaTower n := by
        rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
      change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
      exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
    obtain ⟨U, hUc, hr1sU, hU⟩ := exists_isominimal_below hr1s_c hc_lt hend
    let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
    let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => eps0 * (q₁ : O) + x))
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hvi_lt
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
          have hle : eps0 * (j : O) ≤ u i :=
            (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans (hu_eq ▸ le_self_add)
          exact (hle.trans_lt hlt_uv).trans hvi_lt
        · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact (hall_lt x ((hUc x hx).trans hc_lt)).trans hvi_lt
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hviF : v i ∈ F := Finset.mem_insert_self _ _
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
    have hF_U : ∀ x ∈ U, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge_le_omega rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hvi hlt_uv (hu_eq ▸ le_self_add) hf_vi hF_mul q₁ hq1_pos le_rfl
    have hf_U_range : ∀ x ∈ U, eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) ∧
        f (eps0 * (q₁ : O) + x) < eps0 * (q₁ : O) + r₁ := by
      intro x hx
      have hge : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hpos (eps0 * (q₁ : O)))).le
      have hlt : f (eps0 * (q₁ : O) + x) < eps0 * (q₁ : O) + r₁ := by
        rw [← hu_eq, ← hf_vi]
        exact rf.mono _ (hF_U x hx) _ hviF (hall_lt x ((hUc x hx).trans hc_lt))
      exact ⟨hge, hlt⟩
    let g : O → O := fun x => f (eps0 * (q₁ : O) + x) - eps0 * (q₁ : O)
    have hg_add : ∀ x ∈ U, eps0 * (q₁ : O) + g x = f (eps0 * (q₁ : O) + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
    have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
      have h := (hf_U_range x hx).2
      rw [← hg_add x hx] at h
      exact (add_lt_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq' (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hylt : eps0 * (q₁ : O) + y < eps0 * ω :=
          eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hUc y hy).trans hc_lt)
        have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
          rw [reach_lt_eps0_mul_omega_iff hylt,
            reachSpec_iff ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt)]
          exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hRxy⟩)
        have hRf : Reach (eps0 * (q₁ : O) + g x) (eps0 * (q₁ : O) + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => eps0 * (q₁ : O) + x) (fun _ => eps0 * (q₁ : O) + y)
            hRxy_E (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
        have hgy_lt : eps0 * (q₁ : O) + g y < eps0 * ω :=
          eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hg_lt_r1 y hy).trans hr₁)
        have hgx_pos : (0 : O) < g x := by
          have h1 : eps0 * (q₁ : O) < eps0 * (q₁ : O) + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_U x hx)
              (by simpa using add_lt_add_right hxpos (eps0 * (q₁ : O))))
          exact (add_lt_add_iff_left (eps0 * (q₁ : O))).mp (by simpa using h1)
        have hspec := (reach_lt_eps0_mul_omega_iff hgy_lt).mp hRf
        rcases (reachSpec_iff ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁)).mp hspec with
          ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
        · omega
        · exact absurd hgx0 hgx_pos.ne'
        · exact hR
        · omega
    have hle := hU g hg_mono hg_keep
    have hlt := hg_lt_r1 (r₁ + 1) hr1sU
    exact not_lt_of_ge hle (hlt.trans (lt_add_one r₁))
  · obtain ⟨G, hGle, hr2G, hG⟩ := not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image (fun j : ℕ => eps0 * (j : O))
    let F : Finset O := Mset ∪ G.image (fun x => eps0 * (q₁ : O) + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hjq : j ≤ q₁ := (Finset.mem_Icc.mp hj).2
        have hle : eps0 * (j : O) ≤ v i := by
          rw [hv_eq]
          exact (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans le_self_add
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        have hle : eps0 * (q₁ : O) + x ≤ v i := by
          rw [hv_eq]; exact add_le_add_right (hGle x hx) _
        exact hle.trans_lt hvi_lt
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hF_G : ∀ x ∈ G, eps0 * (q₁ : O) + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O)) :=
      push_multiples_ge_le_omega rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1_pos hviF hvi hlt_uv (hu_eq ▸ le_self_add) hf_vi hF_mul q₁ hq1_pos le_rfl
    have hf_G_range : ∀ x ∈ G, eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) ∧
        f (eps0 * (q₁ : O) + x) ≤ eps0 * (q₁ : O) + r₁ := by
      intro x hx
      have hge : eps0 * (q₁ : O) ≤ f (eps0 * (q₁ : O) + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (eps0 * (q₁ : O)))).le
      have hle : f (eps0 * (q₁ : O) + x) ≤ eps0 * (q₁ : O) + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF
            (hv_eq ▸ add_lt_add_right hlt (eps0 * (q₁ : O)))).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (eps0 * (q₁ : O) + x) - eps0 * (q₁ : O)
    have hg_add : ∀ x ∈ G, eps0 * (q₁ : O) + g x = f (eps0 * (q₁ : O) + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2
      rw [← hg_add x hx] at h
      exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (eps0 * (q₁ : O)), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq' (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hylt : eps0 * (q₁ : O) + y < eps0 * ω :=
          eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hGle y hy).trans_lt hr₂)
        have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
          rw [reach_lt_eps0_mul_omega_iff hylt,
            reachSpec_iff ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂)]
          exact Or.inr (Or.inl ⟨hq1_pos, rfl, Or.inr hRxy⟩)
        have hRf : Reach (eps0 * (q₁ : O) + g x) (eps0 * (q₁ : O) + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => eps0 * (q₁ : O) + x) (fun _ => eps0 * (q₁ : O) + y)
            hRxy_E (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgy_lt : eps0 * (q₁ : O) + g y < eps0 * ω :=
          eps0_mul_nat_add_lt_eps0_mul_omega q₁ ((hg_le_r1 y hy).trans_lt hr₁)
        have hgx_pos : (0 : O) < g x := by
          have h1 : eps0 * (q₁ : O) < eps0 * (q₁ : O) + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1_pos le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (eps0 * (q₁ : O))))
          exact (add_lt_add_iff_left (eps0 * (q₁ : O))).mp (by simpa using h1)
        have hspec := (reach_lt_eps0_mul_omega_iff hgy_lt).mp hRf
        rcases (reachSpec_iff ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁)).mp hspec with
          ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
        · omega
        · exact absurd hgx0 hgx_pos.ne'
        · exact hR
        · omega
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (eps0 * (q₁ : O))).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

private theorem shiftRow_eps0_mul_omega :
    E 1 (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
        (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
  classical
  have hlt01 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have hlt12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [hlt01]
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [hlt12]
  · intro i hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [hlt01.le]
    · simp [hlt12.le]
  have hN : ∃ N : ℕ, 1 ≤ N ∧ ∀ p ∈ F, p < eps0 * ω → p < eps0 * (N : O) := by
    let S : Finset O := F.filter (fun p => p < eps0 * ω)
    by_cases hSne : S.Nonempty
    · have hmax : S.max' hSne < eps0 * ω := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      obtain ⟨q, r, hr, hmax_eq⟩ := lt_eps0_mul_omega_iff.mp hmax
      refine ⟨q + 1, by omega, fun p hp hplt => ?_⟩
      have hp_le : p ≤ S.max' hSne := S.le_max' p (Finset.mem_filter.mpr ⟨hp, hplt⟩)
      have hmax_lt : S.max' hSne < eps0 * ((q + 1 : ℕ) : O) := by
        rw [hmax_eq, ← add_zero (eps0 * ((q + 1 : ℕ) : O))]
        exact (eps0_mul_add_lt_iff hr eps0_pos).mpr (Or.inl (Nat.lt_succ_self q))
      exact hp_le.trans_lt hmax_lt
    · refine ⟨1, le_rfl, fun p hp hplt => ?_⟩
      exact (hSne ⟨p, Finset.mem_filter.mpr ⟨hp, hplt⟩⟩).elim
  obtain ⟨N, hN1, hN_bound⟩ := hN
  have hN_lt_omega : eps0 * (N : O) < eps0 * ω := eps0_mul_nat_lt_eps0_mul_omega N
  let f : O → O := fun p =>
    if p < eps0 * ω then p
    else if p = eps0 * ω then eps0 * (N : O)
    else eps0 * ω
  have hf_le_omega_add1 : ∀ p ∈ F, p ≤ eps0 * ω + 1 := fun p hp => by
    have h := hlow p hp
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h
    rw [add_two_eq] at h
    exact Order.le_of_lt_add_one h
  have hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b := by
    intro a ha b hb hab
    by_cases hb1 : b < eps0 * ω
    · have ha1 : a < eps0 * ω := hab.trans hb1
      simpa [f, ha1, hb1] using hab
    · by_cases hb2 : b = eps0 * ω
      · have ha1 : a < eps0 * ω := hb2 ▸ hab
        simp only [f, if_pos ha1, if_neg hb1, if_pos hb2]
        exact hN_bound a ha ha1
      · have hb_eq : b = eps0 * ω + 1 :=
          le_antisymm (hf_le_omega_add1 b hb)
            (Order.add_one_le_of_lt ((not_lt.mp hb1).lt_of_ne' hb2))
        simp only [f, if_neg hb1, if_neg hb2]
        by_cases ha1 : a < eps0 * ω
        · simp only [if_pos ha1]; exact ha1
        · have ha2 : a = eps0 * ω := by
            have h1 : eps0 * ω ≤ a := not_lt.mp ha1
            have h2 : a < eps0 * ω + 1 := hb_eq ▸ hab
            exact le_antisymm (Order.le_of_lt_add_one h2) h1
          simp only [if_neg ha1, if_pos ha2]; exact hN_lt_omega
  have hf_fix : ∀ p ∈ F, p < eps0 * ω → f p = p := fun p _ hplt => by simp [f, hplt]
  have hf_pin : ∀ i ≤ 1, (if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) ∈ F →
      f (if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) =
        (if i = 0 then eps0 * ω else eps0 * ω + 1) := by
    intro i hi hmem
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [↓reduceIte, f, if_neg (not_lt_of_ge hlt01.le), if_neg hlt01.ne']
    · exact absurd (hlow _ hmem) (lt_irrefl _)
  have hf_bound : ∀ p ∈ F, f p < eps0 * ω + 1 := by
    intro p hp
    by_cases hp1 : p < eps0 * ω
    · simp only [f, if_pos hp1]; exact hp1.trans hlt01
    · by_cases hp2 : p = eps0 * ω
      · simp only [f, if_neg hp1, if_pos hp2]; exact hN_lt_omega.trans hlt01
      · simp only [f, if_neg hp1, if_neg hp2]; exact hlt01
  refine ⟨f, hf_mono, ?_, hf_pin, ?_, ?_⟩
  · intro p hp hplt; exact hf_fix p hp (by simpa using hplt)
  · intro p hp; simpa using hf_bound p hp
  intro m u v hE hin
  have hvm_le : v m ≤ eps0 * ω + 1 := hf_le_omega_add1 (v m) (hin m le_rfl).2
  have hsh_f : Shape m (f ∘ u) (f ∘ v) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      exact hf_mono _ (hin i (hij.le.trans hj)).1 _ (hin j hj).1 (hE.shape.left i j hij hj)
    · intro i j hij hj
      exact hf_mono _ (hin i (hij.le.trans hj)).2 _ (hin j hj).2 (hE.shape.right i j hij hj)
    · intro i hi
      rcases (hE.shape.le i hi).eq_or_lt with heq | hlt
      · simp [Function.comp, heq]
      · exact (hf_mono _ (hin i hi).1 _ (hin i hi).2 hlt).le
  by_cases hvm1 : v m < eps0 * ω
  · refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hvi_le : v i ≤ v m :=
        hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hE.shape.right i m h le_rfl).le)
      have hlt : u i < eps0 * ω := ((hE.shape.le i hi).trans hvi_le).trans_lt hvm1
      simp [Function.comp, f, hlt]
    · have hvi_le : v i ≤ v m :=
        hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hE.shape.right i m h le_rfl).le)
      have hlt : v i < eps0 * ω := hvi_le.trans_lt hvm1
      simp [Function.comp, f, hlt]
  · by_cases hvm2 : v m = eps0 * ω
    · have heq_lt : ∀ i < m, u i = v i := fun i hi =>
        E_eq_below_top_of_le_eps0_mul_omega hE hvm2.le i hi
      have hfu_eq_fv : ∀ i < m, (f ∘ u) i = (f ∘ v) i := fun i hi => by
        simp [Function.comp, heq_lt i hi]
      have hfvm : (f ∘ v) m = eps0 * (N : O) := by simp [Function.comp, f, hvm2]
      cases m with
      | zero =>
        have hR : Reach (u 0) (eps0 * ω) := hE.congr
          (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
          (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hvm2)
        rcases reach_eps0_mul_omega_iff.mp hR with hu0_eq | ⟨q, hq, hu0_eq⟩
        · have heq0 : (f ∘ u) 0 = (f ∘ v) 0 := by simp [Function.comp, hu0_eq, hvm2]
          exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
            obtain rfl : i = 0 := Nat.le_zero.mp hi; exact heq0)
        · have hu0_lt : u 0 < eps0 * ω := hu0_eq ▸ eps0_mul_nat_lt_eps0_mul_omega q
          have hq_lt_N : q < N := by
            have h1 := hN_bound (u 0) (hin 0 le_rfl).1 hu0_lt
            rw [hu0_eq] at h1
            exact Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp h1)
          have hfu0 : (f ∘ u) 0 = eps0 * (q : O) := by
            rw [Function.comp_apply, hu0_eq]; simp [f, eps0_mul_nat_lt_eps0_mul_omega]
          have hR_f : Reach (eps0 * (q : O)) (eps0 * (N : O)) := by
            simpa using reach_eps0_mul_of_le hq hq_lt_N.le eps0_pos
          exact hR_f.congr (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfu0.symm)
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfvm.symm)
      | succ k =>
        obtain ⟨_, _, htop | ⟨q, hq, hvk_lt, hq_le_u⟩⟩ := (E_succ_eps0_mul_omega_iff hvm2).mp hE
        · have heq_all : ∀ i ≤ k + 1, (f ∘ u) i = (f ∘ v) i := fun i hi => by
            rcases hi.eq_or_lt with rfl | hlt
            · simp [Function.comp, htop, hvm2]
            · exact hfu_eq_fv i hlt
          exact (E.refl hsh_f.left).congr (fun _ _ => rfl) heq_all
        · have hvk_lt_omega : v k < eps0 * ω :=
            (hE.shape.right k (k + 1) (Nat.lt_succ_self k) le_rfl).trans_eq hvm2
          have hfvk : (f ∘ v) k = v k := by simp [Function.comp, f, hvk_lt_omega]
          by_cases hu_lt : u (k + 1) < eps0 * ω
          · have hfu_top : (f ∘ u) (k + 1) = u (k + 1) := by simp [Function.comp, f, hu_lt]
            have hq_lt_N : q < N := by
              have h1 := hq_le_u.trans_lt (hN_bound (u (k + 1)) (hin (k + 1) le_rfl).1 hu_lt)
              exact Nat.cast_lt.mp ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp h1)
            have hR_f : Reach (eps0 * (q : O)) (eps0 * (N : O)) := by
              simpa using reach_eps0_mul_of_le hq hq_lt_N.le eps0_pos
            exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
              (hfvk ▸ hvk_lt) (hfu_top ▸ hq_le_u) (hfvm ▸ hR_f)
          · have hu_eq : u (k + 1) = eps0 * ω :=
              le_antisymm (hvm2 ▸ hE.shape.le (k + 1) le_rfl) (not_lt.mp hu_lt)
            have heq_all : ∀ i ≤ k + 1, (f ∘ u) i = (f ∘ v) i := fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt
              · simp [Function.comp, hu_eq, hvm2]
              · exact hfu_eq_fv i hlt
            exact (E.refl hsh_f.left).congr (fun _ _ => rfl) heq_all
    · have hvm_eq : v m = eps0 * ω + 1 :=
        le_antisymm hvm_le (Order.add_one_le_of_lt ((not_lt.mp hvm1).lt_of_ne' hvm2))
      have hvi_le : ∀ i < m, v i ≤ eps0 * ω := fun i hi =>
        Order.le_of_lt_add_one (hvm_eq ▸ hE.shape.right i m hi le_rfl)
      have heq_lt : ∀ i < m, u i = v i := fun i hi =>
        E_eq_of_y_le_eps0_mul_omega hE hi (hvi_le i hi)
      have hfu_eq_fv : ∀ i < m, (f ∘ u) i = (f ∘ v) i := fun i hi => by
        simp [Function.comp, heq_lt i hi]
      have hfvm : (f ∘ v) m = eps0 * ω := by
        simp [Function.comp, f, hvm_eq, if_neg (not_lt_of_ge hlt01.le)]
      cases m with
      | zero =>
        by_cases hu1 : u 0 < eps0 * ω
        · have hR_orig : Reach (u 0) (eps0 * ω + 1) := hE.congr
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hvm_eq)
          have hR0 : Reach (u 0) (eps0 * ω) := reach_down hR_orig hu1.le hlt01.le
          rcases reach_eps0_mul_omega_iff.mp hR0 with heq | ⟨q, hq, hu0_eq⟩
          · exact absurd heq hu1.ne
          · have hfu0 : (f ∘ u) 0 = eps0 * (q : O) := by
              rw [Function.comp_apply, hu0_eq]; simp [f, eps0_mul_nat_lt_eps0_mul_omega]
            exact (reach_eps0_mul_omega hq).congr
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfu0.symm)
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfvm.symm)
        · by_cases hu2 : u 0 = eps0 * ω
          · have hfu0 : (f ∘ u) 0 = eps0 * (N : O) := by simp [Function.comp, f, hu2]
            exact (reach_eps0_mul_omega hN1).congr
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfu0.symm)
              (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hfvm.symm)
          · have hu_eq : u 0 = eps0 * ω + 1 :=
              le_antisymm (hvm_eq ▸ hE.shape.le 0 le_rfl)
                (Order.add_one_le_of_lt ((not_lt.mp hu1).lt_of_ne' hu2))
            have heq0 : (f ∘ u) 0 = (f ∘ v) 0 := by simp [Function.comp, hu_eq, hvm_eq]
            exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => by
              obtain rfl : i = 0 := Nat.le_zero.mp hi; exact heq0)
      | succ k =>
        by_cases hu1 : u (k + 1) < eps0 * ω
        · have hvk_lt : v k < eps0 * ω := by
            rw [← heq_lt k (Nat.lt_succ_self k)]
            exact (hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl).trans hu1
          have hvc : ∀ i < k + 1, v i < eps0 * ω := fun i hi => by
            rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
            · exact hvk_lt
            · exact (hE.shape.right i k hlt (Nat.le_succ k)).trans hvk_lt
          have hE_low : E (k + 1) u (fun i => if i = k + 1 then eps0 * ω else v i) :=
            E_lower_roof hE hu1.le (hvm_eq ▸ hlt01.le) hvc
          obtain ⟨_, _, htop | ⟨q, hq, hvk_q, hq_u⟩⟩ :=
            (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
          · exact absurd htop hu1.ne
          · have hvk_q' : v k < eps0 * (q : O) := by simpa [show k ≠ k + 1 by omega] using hvk_q
            have hfvk : (f ∘ v) k = v k := by simp [Function.comp, f, hvk_lt]
            have hfu_top : (f ∘ u) (k + 1) = u (k + 1) := by simp [Function.comp, f, hu1]
            exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
              (hfvk ▸ hvk_q') (hfu_top ▸ hq_u) (hfvm ▸ reach_eps0_mul_omega hq)
        · by_cases hu2 : u (k + 1) = eps0 * ω
          · have hvk_lt : v k < eps0 * ω := by
              rw [← heq_lt k (Nat.lt_succ_self k), ← hu2]
              exact hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
            have hfvk : (f ∘ v) k = v k := by simp [Function.comp, f, hvk_lt]
            have hfu_top : (f ∘ u) (k + 1) = eps0 * (N : O) := by simp [Function.comp, f, hu2]
            have hvk_N : (f ∘ v) k < eps0 * (N : O) := by
              rw [hfvk]; exact hN_bound (v k) (hin k (Nat.le_succ k)).2 hvk_lt
            exact E_of_reach_between hsh_f (fun i hi => hfu_eq_fv i (Nat.lt_succ_of_le hi))
              hvk_N hfu_top.ge (hfvm ▸ reach_eps0_mul_omega hN1)
          · have hu_eq : u (k + 1) = eps0 * ω + 1 :=
              le_antisymm (hvm_eq ▸ hE.shape.le (k + 1) le_rfl)
                (Order.add_one_le_of_lt ((not_lt.mp hu1).lt_of_ne' hu2))
            have heq_all : ∀ i ≤ k + 1, (f ∘ u) i = (f ∘ v) i := fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt
              · simp [Function.comp, hu_eq, hvm_eq]
              · exact hfu_eq_fv i hlt
            exact (E.refl hsh_f.left).congr (fun _ _ => rfl) heq_all

private theorem reach_eps0_mul_omega_add_two : Reach (eps0 * ω) (eps0 * ω + 2) := by
  have hS : Shift 1 (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
      (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  simpa using shiftRow_eps0_mul_omega.floor hS 1 le_rfl

private theorem reach_eps0_mul_omega_add_one : Reach (eps0 * ω) (eps0 * ω + 1) :=
  reach_down reach_eps0_mul_omega_add_two (lt_add_one _).le
    (by rw [add_two_eq]; exact (lt_add_one _).le)

private lemma nat_lt_of_cast_lt {a b : ℕ} (h : (a : O) < (b : O)) : a < b := by
  by_contra! hle
  exact not_lt_of_ge (Nat.cast_le.mpr hle) h

private lemma nat_le_of_cast_le {a b : ℕ} (h : (a : O) ≤ (b : O)) : a ≤ b := by
  by_contra! hlt
  exact not_le_of_gt (Nat.cast_lt.mpr hlt) h

private lemma reach_iff_pureR1_of_lt_eps0 {a b : O} (ha : a < eps0) (hb : b < eps0) :
    Reach a b ↔ R1Calculator.PureR1.R1 a b := by
  have h := reach_eps0_mul_add_iff (q₁ := 0) (q₂ := 0) ha hb
  simp at h
  exact h

private theorem eps0_mul_omega_le_first_of_realizes_shift {w : Fin 3 → O}
    (hw : JointPinsCoreLocation.Realizes shiftDemand w) : eps0 * ω ≤ w 0 := by
  classical
  have h01 : w 0 < w 1 := hw.1 (show (0 : Fin 3) < 1 by decide)
  have h12 : w 1 < w 2 := hw.1 (show (1 : Fin 3) < 2 by decide)
  have h02 : w 0 < w 2 := h01.trans h12
  have hE := row_of_realizes_shift hw
  by_contra! hw0_lt
  have hw2_gt : eps0 * ω < w 2 :=
    eps0_mul_omega_lt_top_of_proper_move hE (i := 0) (by omega) (by simpa using h01)
  have hS : Shift 1 (fun i => if i = 0 then w 0 else w 1)
      (fun i => if i = 0 then w 1 else w 2) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  have hR02 : Reach (w 0) (w 2) := by simpa using hE.floor hS 1 le_rfl
  have hR0_omega : Reach (w 0) (eps0 * ω) := reach_down hR02 hw0_lt.le hw2_gt.le
  rcases reach_eps0_mul_omega_iff.mp hR0_omega with heq | ⟨q, hq, hw0_eq⟩
  · exact hw0_lt.ne heq
  let Mset : Finset O := (Finset.Icc 1 q).image (fun j : ℕ => eps0 * (j : O))
  let F : Finset O := insert (w 1) Mset
  have hlowF : ∀ p ∈ F, p < w 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact h12
    · rcases Finset.mem_image.mp hp' with ⟨j, hj, rfl⟩
      have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
      have hle : eps0 * (j : O) ≤ w 0 :=
        hw0_eq ▸ mul_le_mul_right (Nat.cast_le.mpr hjq) eps0
      exact hle.trans_lt h02
  obtain ⟨f, rf⟩ := hE.respond F hlowF
  have hw1F : w 1 ∈ F := Finset.mem_insert_self _ _
  have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
  have hfw1 : f (w 1) = eps0 * (q : O) := by
    have hpin := rf.pin 0 (by omega) hw1F
    simpa [hw0_eq] using hpin
  have hR01 : Reach (eps0 * (q : O)) (w 1) :=
    hw0_eq ▸ reach_down hR02 h01.le h12.le
  have hf_mul_form : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      ∃ m : ℕ, 1 ≤ m ∧ m < q ∧ f (eps0 * (j : O)) = eps0 * (m : O) := by
    intro j hj1 hjq
    have hj_lt_w1 : eps0 * (j : O) < w 1 :=
      (mul_le_mul_right (Nat.cast_le.mpr hjq) eps0).trans_lt (hw0_eq ▸ h01)
    have hfj_lt : f (eps0 * (j : O)) < eps0 * (q : O) := by
      rw [← hfw1]
      exact rf.mono _ (hF_mul j hj1 hjq) _ hw1F hj_lt_w1
    have hRj_w1 : Reach (eps0 * (j : O)) (w 1) := by
      have hRjq : Reach (eps0 * (j : O)) (eps0 * (q : O)) := by
        simpa using reach_eps0_mul_of_le hj1 hjq eps0_pos
      exact reach_trans hRjq hR01
    have hRfj : Reach (f (eps0 * (j : O))) (eps0 * (q : O)) := by
      have hkeep := rf.keep 0 (fun _ => eps0 * (j : O)) (fun _ => w 1) hRj_w1
        (fun _ _ => ⟨hF_mul j hj1 hjq, hw1F⟩)
      exact hkeep.congr (fun _ _ => rfl) (fun _ _ => hfw1)
    have hq_lt_omega : eps0 * (q : O) < eps0 * ω := eps0_mul_nat_lt_eps0_mul_omega q
    obtain ⟨m, r, hr, hfj_eq⟩ := lt_eps0_mul_omega_iff.mp (hfj_lt.trans hq_lt_omega)
    have hspec : ReachSpec (eps0 * (m : O) + r) (eps0 * (q : O) + 0) := by
      rw [add_zero, ← hfj_eq]
      exact (reach_lt_eps0_mul_omega_iff hq_lt_omega).mp hRfj
    have hm_lt_q : m < q := by
      rw [hfj_eq, ← add_zero (eps0 * (q : O))] at hfj_lt
      rcases (eps0_mul_add_lt_iff hr eps0_pos).mp hfj_lt with hlt | ⟨_, hlt⟩
      · exact hlt
      · exact absurd hlt not_lt_zero
    rcases (reachSpec_iff hr eps0_pos).mp hspec with ⟨hm0, _, _⟩ | ⟨_, hmq, _⟩ | ⟨hm1, _, hr0⟩
    · have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hRfj
        (by simpa using mul_le_mul_right (Nat.cast_le.mpr hq) eps0)
      rw [hfj_eq, hm0, Nat.cast_zero, mul_zero, zero_add] at hge
      exact absurd hr (not_lt_of_ge hge)
    · omega
    · exact ⟨m, hm1, hm_lt_q, by simpa [hr0] using hfj_eq⟩
  have hge_all : ∀ j : ℕ, 1 ≤ j → j ≤ q → eps0 * (j : O) ≤ f (eps0 * (j : O)) := by
    intro j hj1 hjq
    induction j with
    | zero => omega
    | succ j ihj =>
      obtain ⟨m, hm1, _, hfm⟩ := hf_mul_form (j + 1) (by omega) hjq
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hfm]; exact mul_le_mul_right (Nat.cast_le.mpr hm1) eps0
      · have hprev : eps0 * (j : O) ≤ f (eps0 * (j : O)) := ihj hjpos (by omega)
        have hlt_step : f (eps0 * (j : O)) < f (eps0 * ((j + 1 : ℕ) : O)) :=
          rf.mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
            ((Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
        have hlt_jm : eps0 * (j : O) < eps0 * (m : O) := hfm ▸ hprev.trans_lt hlt_step
        have hjm : j < m :=
          nat_lt_of_cast_lt ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hlt_jm)
        rw [hfm]; exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
  obtain ⟨mq, _, hmq_lt, hfq_eq⟩ := hf_mul_form q hq le_rfl
  have hq_le : eps0 * (q : O) ≤ eps0 * (mq : O) := hfq_eq ▸ hge_all q hq le_rfl
  have hq_le_mq : q ≤ mq :=
    nat_le_of_cast_le ((Ordinal.isNormal_mul_right eps0_pos).strictMono.le_iff_le.mp hq_le)
  omega

private noncomputable def shiftWitness : Fin 3 → O := ![eps0 * ω, eps0 * ω + 1, eps0 * ω + 2]

private theorem shiftWitness_realizes : JointPinsCoreLocation.Realizes shiftDemand shiftWitness := by
  have h01 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    · exact h01
    · exact h01.trans h12
    · exact h12
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    refine shiftRow_eps0_mul_omega.congr (fun i hi => ?_) (fun i hi => ?_)
    · change i ≤ 1 at hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRow, shiftWitness]
      · simp [padIdx, shiftRow, shiftWitness]
    · change i ≤ 1 at hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [padIdx, shiftRow, shiftWitness]
      · simp [padIdx, shiftRow, shiftWitness]

private theorem shiftDemand_pointwiseLeast : PointwiseLeast shiftDemand shiftWitness := by
  refine ⟨shiftWitness_realizes, fun w hw i => ?_⟩
  have h0 : eps0 * ω ≤ w 0 := eps0_mul_omega_le_first_of_realizes_shift hw
  have h1 : eps0 * ω + 1 ≤ w 1 :=
    Order.add_one_le_of_lt (h0.trans_lt (hw.1 (show (0 : Fin 3) < 1 by decide)))
  have h2 : eps0 * ω + 2 ≤ w 2 := by
    rw [add_two_eq]
    exact Order.add_one_le_of_lt (h1.trans_lt (hw.1 (show (1 : Fin 3) < 2 by decide)))
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def eps0MulPinDemand (q : ℕ) : PosDemand (q + 3) :=
  let reachRows : Finset (RowReq (q + 3)) :=
    (Finset.range q).image (fun j =>
      if h : j < q then
        ⟨⟨0, by omega⟩,
          (fun _ => (⟨j, by omega⟩ : Fin (q + 3)),
           fun _ => (⟨j + 1, by omega⟩ : Fin (q + 3)))⟩
      else
        ⟨⟨0, by omega⟩, (fun _ => (0 : Fin (q + 3)), fun _ => (1 : Fin (q + 3)))⟩)
  let shiftRowQ : RowReq (q + 3) :=
    ⟨⟨1, by omega⟩,
      (fun i : Fin 2 => (⟨q + i.1, by omega⟩ : Fin (q + 3)),
       fun i : Fin 2 => (⟨q + i.1 + 1, by omega⟩ : Fin (q + 3)))⟩
  insert shiftRowQ reachRows

private noncomputable def eps0MulPinWitness (q : ℕ) : Fin (q + 3) → O := fun i =>
  if i.1 < q then eps0 * ((i.1 + 1 : ℕ) : O)
  else if i.1 = q then eps0 * ω
  else if i.1 = q + 1 then eps0 * ω + 1
  else eps0 * ω + 2

private theorem eps0MulPinWitness_realizes (q : ℕ) :
    JointPinsCoreLocation.Realizes (eps0MulPinDemand q) (eps0MulPinWitness q) := by
  have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [eps0MulPinWitness]
    split_ifs with hi1 hj1 hj2 hj3 hi2 hj4 hj5 hi3 hj6
    · exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega))
    · exact eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)
    · exact (eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)).trans h12
    · exact ((eps0_mul_nat_lt_eps0_mul_omega (i.1 + 1)).trans h12).trans h23
    · omega
    · omega
    · exact h12
    · exact h12.trans h23
    · omega
    · omega
    · omega
    · exact h23
    · omega
    · omega
    · omega
    · omega
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · refine shiftRow_eps0_mul_omega.congr (fun i hi => ?_) (fun i hi => ?_)
      · change i ≤ 1 at hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [padIdx, eps0MulPinWitness]
        · simp [padIdx, eps0MulPinWitness]
      · change i ≤ 1 at hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [padIdx, eps0MulPinWitness]
        · simp [padIdx, eps0MulPinWitness, show ¬ q + 1 + 1 < q by omega,
            show q + 1 + 1 ≠ q by omega]
    · rcases Finset.mem_image.mp hr' with ⟨j, hj, rfl⟩
      have hjq : j < q := Finset.mem_range.mp hj
      rw [dif_pos hjq]
      by_cases hj1 : j + 1 < q
      · have hR : Reach (eps0 * ((j + 1 : ℕ) : O)) (eps0 * ((j + 2 : ℕ) : O)) := by
          simpa using reach_eps0_mul_of_le (q₁ := j + 1) (q₂ := j + 2) (by omega) (by omega) eps0_pos
        exact hR.congr
          (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, eps0MulPinWitness, hjq])
          (fun i hi => by
            change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
            simp only [padIdx, eps0MulPinWitness, hj1, ↓reduceIte]; congr 1)
      · have hjeq : j + 1 = q := by omega
        exact (reach_eps0_mul_omega (q := j + 1) (by omega)).congr
          (fun i hi => by change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx, eps0MulPinWitness, hjq])
          (fun i hi => by
            change i ≤ 0 at hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
            simp [padIdx, eps0MulPinWitness, hjeq])

private theorem eps0MulPinDemand_pointwiseLeast (q : ℕ) :
    PointwiseLeast (eps0MulPinDemand q) (eps0MulPinWitness q) := by
  refine ⟨eps0MulPinWitness_realizes q, fun w hw => ?_⟩
  let w' : Fin 3 → O := fun j => w ⟨q + j.1, by omega⟩
  have hw' : JointPinsCoreLocation.Realizes shiftDemand w' := by
    refine ⟨fun a b hab => hw.1 (Fin.mk_lt_mk.mpr (by omega)), fun r hr => ?_⟩
    rw [Finset.mem_singleton.mp hr]
    have hshift := hw.2
      ⟨⟨1, by omega⟩,
        (fun i : Fin 2 => (⟨q + i.1, by omega⟩ : Fin (q + 3)),
         fun i : Fin 2 => (⟨q + i.1 + 1, by omega⟩ : Fin (q + 3)))⟩
      (Finset.mem_insert_self _ _)
    refine hshift.congr (fun j hj => ?_) (fun j hj => ?_)
    · change j ≤ 1 at hj; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [padIdx, shiftRow, w']
      · simp [padIdx, shiftRow, w']
    · change j ≤ 1 at hj; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [padIdx, shiftRow, w']
      · simp [padIdx, shiftRow, w']
  have hq0 : eps0 * ω ≤ w ⟨q, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 0
  have hq1 : eps0 * ω + 1 ≤ w ⟨q + 1, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 1
  have hq2 : eps0 * ω + 2 ≤ w ⟨q + 2, by omega⟩ := shiftDemand_pointwiseLeast.2 w' hw' 2
  have hR_to_q : ∀ j : ℕ, (hj : j ≤ q) → Reach (w ⟨j, by omega⟩) (w ⟨q, by omega⟩) := by
    intro j hj
    induction hdiff : q - j generalizing j with
    | zero =>
      have hjq : j = q := by omega
      subst hjq
      exact reach_refl _
    | succ d ih =>
      have hjq : j < q := by omega
      have hstep_mem :
          (⟨⟨0, by omega⟩,
            (fun _ => (⟨j, by omega⟩ : Fin (q + 3)),
             fun _ => (⟨j + 1, by omega⟩ : Fin (q + 3)))⟩ : RowReq (q + 3)) ∈
          eps0MulPinDemand q := by
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjq, ?_⟩)
        simp [dif_pos hjq]
      have hstep : Reach (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) :=
        (hw.2 _ hstep_mem).congr
          (fun k hk => by change k ≤ 0 at hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [padIdx])
          (fun k hk => by change k ≤ 0 at hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [padIdx])
      exact reach_trans hstep (ih (j + 1) (by omega) (by omega))
  have hlt_q_bound : ∀ j : ℕ, (hj : j < q) → eps0 * ((j + 1 : ℕ) : O) ≤ w ⟨j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hR := hR_to_q 0 (by omega)
      have hge := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR
        ((by simpa using (eps0_mul_nat_lt_eps0_mul_omega 1).le : eps0 ≤ eps0 * ω).trans hq0)
      simpa using hge
    | succ j ih =>
      intro hj
      have hprev : eps0 * ((j + 1 : ℕ) : O) ≤ w ⟨j, by omega⟩ := ih (by omega)
      have hgt : eps0 * ((j + 1 : ℕ) : O) < w ⟨j + 1, by omega⟩ :=
        hprev.trans_lt (hw.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
      by_contra! hlt_next
      have hw_lt_omega : w ⟨j + 1, by omega⟩ < eps0 * ω :=
        hlt_next.trans (eps0_mul_nat_lt_eps0_mul_omega (j + 2))
      have hR_omega : Reach (w ⟨j + 1, by omega⟩) (eps0 * ω) :=
        reach_down (hR_to_q (j + 1) (by omega)) hw_lt_omega.le hq0
      rcases reach_eps0_mul_omega_iff.mp hR_omega with heq | ⟨m, _, hwm⟩
      · exact hw_lt_omega.ne heq
      · rw [hwm] at hgt hlt_next
        have h1 : j + 1 < m :=
          nat_lt_of_cast_lt ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hgt)
        have h2 : m < j + 2 :=
          nat_lt_of_cast_lt ((Ordinal.isNormal_mul_right eps0_pos).strictMono.lt_iff_lt.mp hlt_next)
        omega
  intro i
  simp only [eps0MulPinWitness]
  split_ifs with hi1 hi2 hi3
  · exact hlt_q_bound i.1 hi1
  · have : i = ⟨q, by omega⟩ := Fin.ext hi2; rwa [this]
  · have : i = ⟨q + 1, by omega⟩ := Fin.ext hi3; rwa [this]
  · have hi_lt : i.1 < q + 3 := i.2
    have : i = ⟨q + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [this]

private theorem pinnedBelowIn_eps0_mul_nat_of_gt {q : ℕ} (hq : 1 ≤ q) {B : O}
    (hB : eps0 * ω + 2 < B) : PinnedBelowIn B (eps0 * (q : O)) := by
  let idx : Fin (q + 3) := ⟨q - 1, by omega⟩
  have hval : eps0MulPinWitness q idx = eps0 * (q : O) := by
    simp [eps0MulPinWitness, idx, show q - 1 < q by omega, show q - 1 + 1 = q by omega]
  have htop : eps0MulPinWitness q (Fin.last (q + 2)) = eps0 * ω + 2 := by
    simp [eps0MulPinWitness, Fin.last]
  refine ⟨q + 2, eps0MulPinDemand q, idx,
    ⟨⟨eps0MulPinWitness q, eps0MulPinWitness_realizes q, hval⟩,
      fun w hw => hval ▸ (eps0MulPinDemand_pointwiseLeast q).2 w hw idx⟩,
    eps0MulPinWitness q, eps0MulPinWitness_realizes q, hval, htop.symm ▸ hB⟩

private def mapRowReq {a b : ℕ} (emb : Fin (a + 1) → Fin (b + 1)) (hab : a ≤ b)
    (r : RowReq (a + 1)) : RowReq (b + 1) :=
  ⟨⟨r.1.1, by omega⟩, (fun i => emb (r.2.1 i), fun i => emb (r.2.2 i))⟩

/-- **Pinning of every intermediate ordinal `ε₀ · q + r` (`q ≥ 1, 0 < r < ε₀`) below any `B > ε₀ · ω + 2`:**
unconditional in ZFC. -/
theorem pinnedBelowIn_eps0_mul_add_of_gt {q : ℕ} (hq : 1 ≤ q) {r : O}
    (_hr_pos : (0 : O) < r) (hr_lt : r < eps0) {B : O} (hB : eps0 * ω + 2 < B) :
    PinnedBelowIn B (eps0 * (q : O) + r) := by
  classical
  obtain ⟨k₀, D₀, v₀, i₀, hD₀0, hv₀, hv₀i, htop₀⟩ :=
    exists_pointwiseLeast_coord_of_lt_eps0 hr_lt
  have hv₀_lt : ∀ j : Fin (k₀ + 1), v₀ j < eps0 := fun j =>
    (hv₀.1.1.monotone (Fin.le_last j)).trans_lt htop₀
  -- Unified builder for both `v₀ 0 = 0` and `0 < v₀ 0`.
  have build : ∀ (N : ℕ) (embL : Fin (q + 3) → Fin (N + 1)) (embM : Fin (k₀ + 1) → Fin (N + 1))
      (v : Fin (N + 1) → O),
      q + 2 ≤ N → k₀ ≤ N →
      StrictMono embL → StrictMono embM →
      embL ⟨q - 1, by omega⟩ ≤ embM 0 →
      (∀ j : Fin (k₀ + 1), (0 : O) < v₀ j → embL ⟨q - 1, by omega⟩ < embM j) →
      StrictMono v →
      (∀ j, v (embL j) = eps0MulPinWitness q j) →
      (∀ j, v (embM j) = eps0 * (q : O) + v₀ j) →
      v (Fin.last N) = eps0 * ω + 2 →
      PinnedBelowIn B (eps0 * (q : O) + r) := by
    intro N embL embM v hqN hkN hLmono hMmono hLM0 hLMpos hv_mono hvL hvM hvLast
    let Dcomb : PosDemand (N + 1) :=
      (eps0MulPinDemand q).image (mapRowReq embL hqN) ∪
      D₀.image (mapRowReq embM hkN)
    have hv_real : Realizes Dcomb v := by
      refine ⟨hv_mono, fun req hreq => ?_⟩
      rcases Finset.mem_union.mp hreq with h1 | h2
      · obtain ⟨rL, hrL, rfl⟩ := Finset.mem_image.mp h1
        refine ((eps0MulPinWitness_realizes q).2 rL hrL).congr (fun l hl => ?_) (fun l hl => ?_)
        · simp [mapRowReq, padIdx, hl, hvL]
        · simp [mapRowReq, padIdx, hl, hvL]
      · obtain ⟨rM, hrM, rfl⟩ := Finset.mem_image.mp h2
        have hw0 : rM.1.1 = 0 := hD₀0 rM hrM
        rcases rM with ⟨⟨wm, hwm⟩, ⟨uM, vM⟩⟩
        dsimp only at hw0
        subst hw0
        set a₁ := uM ⟨0, by omega⟩
        set a₂ := vM ⟨0, by omega⟩
        have hR0 : Reach (v₀ a₁) (v₀ a₂) :=
          (hv₀.1.2 ⟨⟨0, hwm⟩, (uM, vM)⟩ hrM).congr
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₁])
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₂])
        have hRsh : Reach (eps0 * (q : O) + v₀ a₁) (eps0 * (q : O) + v₀ a₂) := by
          rw [reach_eps0_mul_add_iff (hv₀_lt a₁) (hv₀_lt a₂)]
          exact Or.inr (Or.inl ⟨hq, rfl, Or.inr ((reach_iff_pureR1_of_lt_eps0 (hv₀_lt a₁) (hv₀_lt a₂)).mp hR0)⟩)
        exact hRsh.congr
          (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [mapRowReq, padIdx, hvM, a₁])
          (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [mapRowReq, padIdx, hvM, a₂])
    have hv_idx : v (embM i₀) = eps0 * (q : O) + r := by rw [hvM i₀, hv₀i]
    refine ⟨N, Dcomb, embM i₀, ⟨⟨v, hv_real, hv_idx⟩, fun w hw => ?_⟩,
      v, hv_real, hv_idx, hvLast.symm ▸ hB⟩
    -- Lower bound: `w ∘ embL` realizes `eps0MulPinDemand q`.
    have hwL_real : Realizes (eps0MulPinDemand q) (w ∘ embL) := by
      refine ⟨hw.1.comp hLmono, fun rL hrL => ?_⟩
      have hmem : mapRowReq embL hqN rL ∈ Dcomb :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hrL)
      refine (hw.2 _ hmem).congr (fun l hl => ?_) (fun l hl => ?_)
      · have hl' : l < rL.1.1 + 1 := Nat.lt_succ_of_le hl
        simp only [mapRowReq, padIdx, dif_pos hl', Function.comp_apply]
      · have hl' : l < rL.1.1 + 1 := Nat.lt_succ_of_le hl
        simp only [mapRowReq, padIdx, dif_pos hl', Function.comp_apply]
    have hq_le_L : eps0 * (q : O) ≤ w (embL ⟨q - 1, by omega⟩) := by
      have h := (eps0MulPinDemand_pointwiseLeast q).2 (w ∘ embL) hwL_real ⟨q - 1, by omega⟩
      simpa [eps0MulPinWitness, show q - 1 < q by omega, show q - 1 + 1 = q by omega] using h
    have hq_le_M : ∀ j : Fin (k₀ + 1), eps0 * (q : O) ≤ w (embM j) := fun j =>
      hq_le_L.trans (hw.1.monotone (hLM0.trans (hMmono.monotone (Fin.zero_le j))))
    -- Case split on `w (embM i₀) < ε₀ · (q + 1)` vs `≥`.
    rcases lt_or_ge (w (embM i₀)) (eps0 * ((q + 1 : ℕ) : O)) with hi₀_lt | hi₀_ge
    · let s : Fin (k₀ + 1) → O := fun j =>
        if w (embM j) < eps0 * ((q + 1 : ℕ) : O) then w (embM j) - eps0 * (q : O)
        else eps0 * ((j.1 + 1 : ℕ) : O)
      have hs_lt_eps0 : ∀ j, w (embM j) < eps0 * ((q + 1 : ℕ) : O) →
          w (embM j) - eps0 * (q : O) < eps0 := by
        intro j hlt
        apply (add_lt_add_iff_left (eps0 * (q : O))).mp
        rw [Ordinal.add_sub_cancel_of_le (hq_le_M j)]
        have hmul : eps0 * (q : O) + eps0 = eps0 * ((q + 1 : ℕ) : O) := by
          push_cast; rw [mul_add, mul_one]
        rwa [hmul]
      have hs_mono : StrictMono s := by
        intro j₁ j₂ h12
        dsimp only [s]
        have hlt_w : w (embM j₁) < w (embM j₂) := hw.1 (hMmono h12)
        split_ifs with h1 h2 h2
        · apply (add_lt_add_iff_left (eps0 * (q : O))).mp
          rw [Ordinal.add_sub_cancel_of_le (hq_le_M j₁), Ordinal.add_sub_cancel_of_le (hq_le_M j₂)]
          exact hlt_w
        · have hle : eps0 ≤ eps0 * ((j₂.1 + 1 : ℕ) : O) := by
            have h1' : eps0 * ((1 : ℕ) : O) ≤ eps0 * ((j₂.1 + 1 : ℕ) : O) :=
              mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
            simpa using h1'
          exact (hs_lt_eps0 j₁ h1).trans_le hle
        · exact absurd (hlt_w.trans h2) h1
        · exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega))
      have hs_real : Realizes D₀ s := by
        refine ⟨hs_mono, fun rM hrM => ?_⟩
        have hw0 : rM.1.1 = 0 := hD₀0 rM hrM
        rcases rM with ⟨⟨wm, hwm⟩, ⟨uM, vM⟩⟩
        dsimp only at hw0
        subst hw0
        set a₁ := uM ⟨0, by omega⟩
        set a₂ := vM ⟨0, by omega⟩
        have hR0 : Reach (v₀ a₁) (v₀ a₂) :=
          (hv₀.1.2 ⟨⟨0, hwm⟩, (uM, vM)⟩ hrM).congr
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₁])
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₂])
        have hmem : mapRowReq embM hkN ⟨⟨0, hwm⟩, (uM, vM)⟩ ∈ Dcomb :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrM)
        have hRw : Reach (w (embM a₁)) (w (embM a₂)) :=
          (hw.2 _ hmem).congr
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [mapRowReq, padIdx, a₁])
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [mapRowReq, padIdx, a₂])
        have hRs : Reach (s a₁) (s a₂) := by
          rcases (hv₀.1.1.le_iff_le.mp (reach_le hR0)).eq_or_lt with h12_eq | h12_lt
          · rw [h12_eq]; exact reach_refl _
          · have hpos_a₁ : (0 : O) < v₀ a₁ := by
              by_contra! h0
              have h0' : v₀ a₁ = 0 := le_antisymm h0 zero_le
              rw [h0'] at hR0
              exact not_reach_zero_pos (h0' ▸ hv₀.1.1 h12_lt) hR0
            have hlt_q_a₁ : eps0 * (q : O) < w (embM a₁) :=
              hq_le_L.trans_lt (hw.1 (hLMpos a₁ hpos_a₁))
            dsimp only [s]
            split_ifs with h1 h2 h2
            · have hs₁_lt : w (embM a₁) - eps0 * (q : O) < eps0 := hs_lt_eps0 a₁ h1
              have hs₂_lt : w (embM a₂) - eps0 * (q : O) < eps0 := hs_lt_eps0 a₂ h2
              have hs₁_pos : (0 : O) < w (embM a₁) - eps0 * (q : O) := by
                apply (add_lt_add_iff_left (eps0 * (q : O))).mp
                rw [add_zero, Ordinal.add_sub_cancel_of_le (hq_le_M a₁)]
                exact hlt_q_a₁
              rw [← Ordinal.add_sub_cancel_of_le (hq_le_M a₁),
                  ← Ordinal.add_sub_cancel_of_le (hq_le_M a₂),
                  reach_eps0_mul_add_iff hs₁_lt hs₂_lt] at hRw
              rcases hRw with ⟨_, hq0, _⟩ | ⟨_, _, h0 | hR1⟩ | ⟨_, hltq, _⟩
              · omega
              · exact absurd h0 hs₁_pos.ne'
              · exact (reach_iff_pureR1_of_lt_eps0 hs₁_lt hs₂_lt).mpr hR1
              · omega
            · exfalso
              have hle2 : eps0 * ((q + 1 : ℕ) : O) ≤ w (embM a₂) := not_lt.mp h2
              have hR_step : Reach (w (embM a₁)) (eps0 * ((q + 1 : ℕ) : O)) :=
                reach_down hRw h1.le hle2
              have hs₁_lt : w (embM a₁) - eps0 * (q : O) < eps0 := hs_lt_eps0 a₁ h1
              have hs₁_pos : (0 : O) < w (embM a₁) - eps0 * (q : O) := by
                apply (add_lt_add_iff_left (eps0 * (q : O))).mp
                rw [add_zero, Ordinal.add_sub_cancel_of_le (hq_le_M a₁)]
                exact hlt_q_a₁
              rw [← Ordinal.add_sub_cancel_of_le (hq_le_M a₁),
                  ← add_zero (eps0 * ((q + 1 : ℕ) : O)),
                  reach_eps0_mul_add_iff hs₁_lt eps0_pos] at hR_step
              rcases hR_step with ⟨_, hq0, _⟩ | ⟨_, heqq, _⟩ | ⟨_, _, h0⟩
              · omega
              · omega
              · exact hs₁_pos.ne' h0
            · exact absurd ((hw.1 (hMmono h12_lt)).trans h2) h1
            · simpa using reach_eps0_mul_of_le (q₁ := a₁.1 + 1) (q₂ := a₂.1 + 1)
                (by omega) (by omega) eps0_pos
        exact hRs.congr
          (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₁])
          (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₂])
      have hr_le : r ≤ s i₀ := hv₀i ▸ hv₀.2 s hs_real i₀
      simp only [s, if_pos hi₀_lt] at hr_le
      calc
        eps0 * (q : O) + r ≤ eps0 * (q : O) + (w (embM i₀) - eps0 * (q : O)) :=
          add_le_add_right hr_le _
        _ = w (embM i₀) := Ordinal.add_sub_cancel_of_le (hq_le_M i₀)
    · have hlt_next : eps0 * (q : O) + r < eps0 * ((q + 1 : ℕ) : O) := by
        rw [← add_zero (eps0 * ((q + 1 : ℕ) : O)), eps0_mul_add_lt_iff hr_lt eps0_pos]
        exact Or.inl (Nat.lt_succ_self q)
      exact hlt_next.le.trans hi₀_ge
  -- Instantiate `build` by splitting on `v₀ 0 = 0` vs `0 < v₀ 0`.
  rcases (zero_le : (0 : O) ≤ v₀ 0).eq_or_lt with h0 | hpos
  · have hv0_zero : v₀ 0 = 0 := h0.symm
    let N : ℕ := q + k₀ + 2
    let embL : Fin (q + 3) → Fin (N + 1) := fun j =>
      if hj : j.1 < q then ⟨j.1, by omega⟩ else ⟨j.1 + k₀, by omega⟩
    let embM : Fin (k₀ + 1) → Fin (N + 1) := fun j => ⟨q - 1 + j.1, by omega⟩
    let v : Fin (N + 1) → O := fun j =>
      if hj : j.1 < q then eps0 * ((j.1 + 1 : ℕ) : O)
      else if hj2 : j.1 < q + k₀ then eps0 * (q : O) + v₀ ⟨j.1 - (q - 1), by omega⟩
      else if j.1 = q + k₀ then eps0 * ω
      else if j.1 = q + k₀ + 1 then eps0 * ω + 1
      else eps0 * ω + 2
    have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
    have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
    refine build N embL embM v (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a b hab; change a.1 < b.1 at hab
      simp only [embL]; split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
    · intro a b hab; change a.1 < b.1 at hab
      simp only [embM, Fin.mk_lt_mk]; omega
    · simp only [embL, embM, show q - 1 < q by omega, ↓reduceDIte, Fin.le_def]; omega
    · intro j hjpos
      have hj_ne0 : j.1 ≠ 0 := by
        intro h; have : j = 0 := Fin.ext h; subst this; exact hjpos.ne' hv0_zero
      simp only [embL, embM, show q - 1 < q by omega, ↓reduceDIte, Fin.mk_lt_mk]; omega
    · intro a b hab; change a.1 < b.1 at hab
      simp only [v]
      split_ifs with ha1 hb1 hb2 hb3 hb4 ha2 hb5 hb6 hb7 ha3 hb8 hb9 ha4 hb10
      all_goals try omega
      · exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega))
      · have hle : eps0 * ((a.1 + 1 : ℕ) : O) ≤ eps0 * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
        have hpos_b : (0 : O) < v₀ ⟨b.1 - (q - 1), by omega⟩ := by
          rw [← hv0_zero]; exact hv₀.1.1 (by simp only [Fin.lt_def]; dsimp; omega)
        exact hle.trans_lt (by simpa using add_lt_add_right hpos_b (eps0 * (q : O)))
      · exact eps0_mul_nat_lt_eps0_mul_omega (a.1 + 1)
      · exact (eps0_mul_nat_lt_eps0_mul_omega (a.1 + 1)).trans h12
      · exact ((eps0_mul_nat_lt_eps0_mul_omega (a.1 + 1)).trans h12).trans h23
      · exact add_lt_add_right (hv₀.1.1 (by simp only [Fin.lt_def]; omega)) _
      · exact eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt _)
      · exact (eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt _)).trans h12
      · exact ((eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt _)).trans h12).trans h23
      all_goals first | exact h12 | exact h12.trans h23
    · intro j
      by_cases hj : j.1 < q
      · simp only [v, embL, eps0MulPinWitness, dif_pos hj, if_pos hj]
      · simp only [v, embL, eps0MulPinWitness, dif_neg hj,
          show ¬ j.1 + k₀ < q by omega, show ¬ j.1 + k₀ < q + k₀ by omega, ↓reduceDIte]
        split_ifs <;> first | omega | rfl
    · intro j
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
        simp only [v, embM, Fin.val_zero, add_zero, show q - 1 < q by omega, ↓reduceDIte,
          show q - 1 + 1 = q by omega, hv0_zero]
      · simp only [v, embM, show ¬ q - 1 + j.1 < q by omega,
          show q - 1 + j.1 < q + k₀ by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
    · simp [v, Fin.last, N, show ¬ q + k₀ + 2 < q by omega,
        show ¬ q + k₀ + 2 < q + k₀ by omega]
  · -- Case `0 < v₀ 0`
    let N : ℕ := q + k₀ + 3
    let embL : Fin (q + 3) → Fin (N + 1) := fun j =>
      if hj : j.1 < q then ⟨j.1, by omega⟩ else ⟨j.1 + (k₀ + 1), by omega⟩
    let embM : Fin (k₀ + 1) → Fin (N + 1) := fun j => ⟨q + j.1, by omega⟩
    let v : Fin (N + 1) → O := fun j =>
      if hj : j.1 < q then eps0 * ((j.1 + 1 : ℕ) : O)
      else if hj2 : j.1 < q + (k₀ + 1) then eps0 * (q : O) + v₀ ⟨j.1 - q, by omega⟩
      else if j.1 = q + (k₀ + 1) then eps0 * ω
      else if j.1 = q + (k₀ + 1) + 1 then eps0 * ω + 1
      else eps0 * ω + 2
    have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
    have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
    refine build N embL embM v (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a b hab; change a.1 < b.1 at hab
      simp only [embL]; split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
    · intro a b hab; change a.1 < b.1 at hab
      simp only [embM, Fin.mk_lt_mk]; omega
    · simp only [embL, embM, show q - 1 < q by omega, ↓reduceDIte, Fin.le_def]; omega
    · intro j _
      simp only [embL, embM, show q - 1 < q by omega, ↓reduceDIte, Fin.mk_lt_mk]; omega
    · intro a b hab; change a.1 < b.1 at hab
      simp only [v]
      split_ifs with ha1 hb1 hb2 hb3 hb4 ha2 hb5 hb6 hb7 ha3 hb8 hb9 ha4 hb10
      all_goals try omega
      · exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega))
      · have hle : eps0 * ((a.1 + 1 : ℕ) : O) ≤ eps0 * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (by omega)) eps0
        have hpos_b : (0 : O) < v₀ ⟨b.1 - q, by omega⟩ :=
          hpos.trans_le (hv₀.1.1.monotone (Fin.zero_le _))
        exact hle.trans_lt (by simpa using add_lt_add_right hpos_b (eps0 * (q : O)))
      · exact eps0_mul_nat_lt_eps0_mul_omega (a.1 + 1)
      · exact (eps0_mul_nat_lt_eps0_mul_omega (a.1 + 1)).trans h12
      · exact ((eps0_mul_nat_lt_eps0_mul_omega (a.1 + 1)).trans h12).trans h23
      · exact add_lt_add_right (hv₀.1.1 (by simp only [Fin.lt_def]; omega)) _
      · exact eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt _)
      · exact (eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt _)).trans h12
      · exact ((eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt _)).trans h12).trans h23
      all_goals first | exact h12 | exact h12.trans h23
    · intro j
      by_cases hj : j.1 < q
      · simp only [v, embL, eps0MulPinWitness, dif_pos hj, if_pos hj]
      · simp only [v, embL, eps0MulPinWitness, dif_neg hj,
          show ¬ j.1 + (k₀ + 1) < q by omega, show ¬ j.1 + (k₀ + 1) < q + (k₀ + 1) by omega,
          ↓reduceDIte]
        split_ifs <;> first | omega | rfl
    · intro j
      simp only [v, embM, show ¬ q + j.1 < q by omega,
        show q + j.1 < q + (k₀ + 1) by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · simp [v, Fin.last, N, show ¬ q + k₀ + 3 < q by omega,
        show ¬ q + k₀ + 3 < q + (k₀ + 1) by omega,
        show q + k₀ + 3 ≠ q + (k₀ + 1) by omega,
        show q + k₀ + 3 ≠ q + (k₀ + 1) + 1 by omega]

/-- **Complete unconditional ZFC `PinnedDownIn (ε₀ · ω + 3)`:**
every ordinal `< ε₀ · ω + 3` is pinned by a finite positive demand with witness `< ε₀ · ω + 3`. -/
theorem pinnedDownIn_eps0_mul_omega_add_three : PinnedDownIn (eps0 * ω + 3) := by
  have h12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  have h23 : eps0 * ω + 2 < eps0 * ω + 3 := by rw [add_three_eq]; exact lt_add_one _
  have hlt_eps0_3 : eps0 < eps0 * ω + 3 :=
    (by simpa using eps0_mul_nat_lt_eps0_mul_omega 1 : eps0 < eps0 * ω).trans
      ((lt_add_one _).trans (h12.trans h23))
  intro α hα
  rcases lt_or_ge α (eps0 * ω) with hlt | hge
  · obtain ⟨q, r, hr, rfl⟩ := lt_eps0_mul_omega_iff.mp hlt
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      exact (pinnedDownIn_eps0 r hr).mono hlt_eps0_3.le
    · rcases (zero_le : (0 : O) ≤ r).eq_or_lt with h0 | hr_pos
      · rw [← h0, add_zero]
        exact pinnedBelowIn_eps0_mul_nat_of_gt hq h23
      · exact pinnedBelowIn_eps0_mul_add_of_gt hq hr_pos hr h23
  · rcases hge.eq_or_lt with rfl | hgt
    · exact ⟨2, shiftDemand, 0,
        ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩,
          fun w hw => shiftDemand_pointwiseLeast.2 w hw 0⟩,
        shiftWitness, shiftWitness_realizes, rfl, h23⟩
    · have h1le : eps0 * ω + 1 ≤ α := Order.add_one_le_of_lt hgt
      rcases h1le.eq_or_lt with rfl | hgt1
      · exact ⟨2, shiftDemand, 1,
          ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩,
            fun w hw => shiftDemand_pointwiseLeast.2 w hw 1⟩,
          shiftWitness, shiftWitness_realizes, rfl, h23⟩
      · have h2le : eps0 * ω + 2 ≤ α := (add_two_eq (eps0 * ω)).symm ▸ Order.add_one_le_of_lt hgt1
        have hα2 : α = eps0 * ω + 2 :=
          le_antisymm (Order.le_of_lt_add_one (add_three_eq (eps0 * ω) ▸ hα)) h2le
        rw [hα2]
        exact ⟨2, shiftDemand, 2,
          ⟨⟨shiftWitness, shiftWitness_realizes, rfl⟩,
            fun w hw => shiftDemand_pointwiseLeast.2 w hw 2⟩,
          shiftWitness, shiftWitness_realizes, rfl, h23⟩

/-- **Exact moving-pin rigidity at roof `ε₀ · ω + 2`:**
no row `E (k + 1) x y` with `y k = ε₀ · ω + 1` and `y (k + 1) = ε₀ · ω + 2` can have `x k < ε₀ · ω`. -/
theorem not_E_moving_below_eps0_mul_omega {k : ℕ} {x y : ℕ → O}
    (hE : E (k + 1) x y) (hyk : y k = eps0 * ω + 1) (hytop : y (k + 1) = eps0 * ω + 2)
    (hxk : x k < eps0 * ω) : False := by
  classical
  have h12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  rcases lt_or_ge (x k) eps0 with hxk_eps0 | heps0_xk
  · obtain ⟨k₀, D₀, i₀, hlc₀, v₀, hv₀, hv₀i, htop₀⟩ := pinnedDownIn_eps0 (x k) hxk_eps0
    let F : Finset O := Finset.univ.image v₀ ∪ {y k}
    have hlow : ∀ p ∈ F, p < y (k + 1) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp1
        have hlt1 : v₀ j < eps0 := (hv₀.1.monotone (Fin.le_last j)).trans_lt htop₀
        have hlt2 : eps0 < eps0 * ω := by simpa using eps0_mul_nat_lt_eps0_mul_omega 1
        exact (hlt1.trans hlt2).trans ((lt_add_one _).trans (hytop.symm ▸ h12))
      · rw [Finset.mem_singleton.mp hp2, hyk, hytop]; exact h12
    obtain ⟨f, rf⟩ := hE.respond F hlow
    have hsub : ∀ j, v₀ j ∈ F := fun j =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem v₀ (Finset.mem_univ j))
    have hykF : y k ∈ F := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hle : x k ≤ f (x k) := by
      have := hlc₀.2 (f ∘ v₀) (hv₀.map hsub rf.mono rf.keep)
      simpa [Function.comp_apply, hv₀i] using this
    have hlt : f (x k) < x k :=
      calc
        f (x k) < f (y k) :=
          rf.mono _ (hv₀i ▸ hsub i₀) _ hykF (hxk.trans (hyk.symm ▸ lt_add_one _))
        _ = x k := rf.pin k (Nat.le_succ k) hykF
    exact not_lt_of_ge hle hlt
  · obtain ⟨q, r, hr, hxk_eq⟩ := lt_eps0_mul_omega_iff.mp hxk
    have hq_pos : 1 ≤ q := by
      by_contra! hq0
      have hqz : q = 0 := by omega
      rw [hxk_eq, hqz, Nat.cast_zero, mul_zero, zero_add] at heps0_xk
      exact not_lt_of_ge heps0_xk hr
    -- Helper: if `g` maps `ε₀ · 1, …, ε₀ · q` strictly below `ε₀ · q` and preserves `Reach` into `ε₀ · q + r`, contradiction.
    have pigeon : ∀ (F : Finset O) (g : O → O),
        (∀ a ∈ F, ∀ b ∈ F, a < b → g a < g b) →
        (∀ j, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F) →
        (∀ j, 1 ≤ j → j ≤ q → Reach (g (eps0 * (j : O))) (eps0 * (q : O) + r)) →
        g (eps0 * (q : O)) < eps0 * (q : O) → False := by
      intro F g hg_mono hF_mul hR_g hgq_lt
      have hex_mul (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q) :
          ∃ m : ℕ, 1 ≤ m ∧ m < q ∧ g (eps0 * (j : O)) = eps0 * (m : O) := by
        have hgj_lt : g (eps0 * (j : O)) < eps0 * (q : O) := by
          rcases hjq.eq_or_lt with rfl | hjlt
          · exact hgq_lt
          · exact (hg_mono _ (hF_mul j hj1 hjq) _ (hF_mul q hq_pos le_rfl)
              ((Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr hjlt))).trans hgq_lt
        obtain ⟨m, rm, hrm, hgj_eq⟩ := lt_eps0_mul_omega_iff.mp
          (hgj_lt.trans (eps0_mul_nat_lt_eps0_mul_omega q))
        have hRg := hR_g j hj1 hjq
        rw [hgj_eq, reach_eps0_mul_add_iff hrm hr] at hRg
        rcases hRg with ⟨_, hq0, _⟩ | ⟨_, rfl, _⟩ | ⟨hm1, hmq, rfl⟩
        · omega
        · rw [hgj_eq] at hgj_lt; exact absurd hgj_lt (not_lt.mpr le_self_add)
        · exact ⟨m, hm1, hmq, by rw [hgj_eq, add_zero]⟩
      choose mj hmj1 hmjq hmj_eq using fun (j : Fin q) => hex_mul (j.1 + 1) (by omega) (by omega)
      have hinj : Function.Injective (fun j : Fin q =>
          (⟨mj j - 1, by have := hmj1 j; have := hmjq j; omega⟩ : Fin (q - 1))) := by
        intro j₁ j₂ heq
        have hmeq : mj j₁ = mj j₂ := by
          have h1 := hmj1 j₁; have h2 := hmj1 j₂
          have := congrArg Fin.val heq; dsimp at this; omega
        have hgeq : g (eps0 * ((j₁.1 + 1 : ℕ) : O)) = g (eps0 * ((j₂.1 + 1 : ℕ) : O)) := by
          rw [hmj_eq j₁, hmj_eq j₂, hmeq]
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
        · exact (hg_mono _ (hF_mul (j₁.1 + 1) (by omega) (by omega))
            _ (hF_mul (j₂.1 + 1) (by omega) (by omega))
            ((Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega)))).ne hgeq
        · exact (hg_mono _ (hF_mul (j₂.1 + 1) (by omega) (by omega))
            _ (hF_mul (j₁.1 + 1) (by omega) (by omega))
            ((Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr (by omega)))).ne hgeq.symm
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    rcases (zero_le : (0 : O) ≤ r).eq_or_lt with hr0 | hr_pos
    · -- `r = 0`: `x k = ε₀ · q`.
      let F : Finset O := (Finset.Icc 1 q).image (fun j : ℕ => eps0 * (j : O)) ∪ {y k}
      have hlow : ∀ p ∈ F, p < y (k + 1) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp1
          exact (eps0_mul_nat_lt_eps0_mul_omega j).trans ((lt_add_one _).trans (hytop.symm ▸ h12))
        · rw [Finset.mem_singleton.mp hp2, hyk, hytop]; exact h12
      obtain ⟨f, rf⟩ := hE.respond F hlow
      have hF_mul : ∀ j, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
      have hykF : y k ∈ F := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hpin : f (y k) = eps0 * (q : O) + r := hxk_eq ▸ rf.pin k (Nat.le_succ k) hykF
      refine pigeon F f rf.mono hF_mul (fun j hj1 hjq => ?_) ?_
      · have hR : Reach (eps0 * (j : O)) (y k) :=
          hyk.symm ▸ reach_trans (reach_eps0_mul_omega hj1) reach_eps0_mul_omega_add_one
        have hRf := rf.keep 0 (fun _ => eps0 * (j : O)) (fun _ => y k) hR
          (fun _ _ => ⟨hF_mul j hj1 hjq, hykF⟩)
        exact hRf.congr (fun _ _ => rfl) (fun _ _ => by simp [Function.comp_apply, hpin])
      · have hlt : f (eps0 * (q : O)) < f (y k) :=
          rf.mono _ (hF_mul q hq_pos le_rfl) _ hykF
            ((eps0_mul_nat_lt_eps0_mul_omega q).trans (hyk.symm ▸ lt_add_one _))
        rwa [hpin, ← hr0, add_zero] at hlt
    · -- `0 < r < ε₀`: `x k = ε₀ · q + r`.
      obtain ⟨k₀, D₀, v₀, i₀, hD₀0, hv₀, hv₀i, htop₀⟩ :=
        exists_pointwiseLeast_coord_of_lt_eps0 hr
      have hv₀_lt : ∀ j : Fin (k₀ + 1), v₀ j < eps0 := fun j =>
        (hv₀.1.1.monotone (Fin.le_last j)).trans_lt htop₀
      let F : Finset O :=
        (Finset.Icc 1 q).image (fun j : ℕ => eps0 * (j : O)) ∪
        Finset.univ.image (fun j => eps0 * (q : O) + v₀ j) ∪ {y k}
      have hlow : ∀ p ∈ F, p < y (k + 1) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp12 | hp3
        · rcases Finset.mem_union.mp hp12 with hp1 | hp2
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp1
            exact (eps0_mul_nat_lt_eps0_mul_omega j).trans ((lt_add_one _).trans (hytop.symm ▸ h12))
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp2
            exact (eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt j)).trans
              ((lt_add_one _).trans (hytop.symm ▸ h12))
        · rw [Finset.mem_singleton.mp hp3, hyk, hytop]; exact h12
      obtain ⟨f, rf⟩ := hE.respond F hlow
      have hF_mul : ∀ j, 1 ≤ j → j ≤ q → eps0 * (j : O) ∈ F := fun j hj1 hjq =>
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
      have hF_sh : ∀ j : Fin (k₀ + 1), eps0 * (q : O) + v₀ j ∈ F := fun j =>
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hykF : y k ∈ F := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hpin : f (y k) = eps0 * (q : O) + r := hxk_eq ▸ rf.pin k (Nat.le_succ k) hykF
      rcases lt_or_ge (f (eps0 * (q : O))) (eps0 * (q : O)) with hfq_lt | hfq_ge
      · refine pigeon F f rf.mono hF_mul (fun j hj1 hjq => ?_) hfq_lt
        have hR : Reach (eps0 * (j : O)) (y k) :=
          hyk.symm ▸ reach_trans (reach_eps0_mul_omega hj1) reach_eps0_mul_omega_add_one
        have hRf := rf.keep 0 (fun _ => eps0 * (j : O)) (fun _ => y k) hR
          (fun _ _ => ⟨hF_mul j hj1 hjq, hykF⟩)
        exact hRf.congr (fun _ _ => rfl) (fun _ _ => by simp [Function.comp_apply, hpin])
      · -- `ε₀ · q ≤ f (ε₀ · q)`: `s j = f (ε₀ · q + v₀ j) - ε₀ · q` realizes `D₀` with `s i₀ < r`!
        have hge_all (j : Fin (k₀ + 1)) : eps0 * (q : O) ≤ f (eps0 * (q : O) + v₀ j) := by
          rcases (zero_le : (0 : O) ≤ v₀ j).eq_or_lt with h0 | hpos
          · simpa [← h0] using hfq_ge
          · exact hfq_ge.trans (rf.mono _ (hF_mul q hq_pos le_rfl) _ (hF_sh j)
              (by simpa using add_lt_add_right hpos (eps0 * (q : O)))).le
        have hlt_all (j : Fin (k₀ + 1)) : f (eps0 * (q : O) + v₀ j) < eps0 * (q : O) + r := by
          rw [← hpin]
          exact rf.mono _ (hF_sh j) _ hykF
            ((eps0_mul_nat_add_lt_eps0_mul_omega q (hv₀_lt j)).trans (hyk.symm ▸ lt_add_one _))
        let s : Fin (k₀ + 1) → O := fun j => f (eps0 * (q : O) + v₀ j) - eps0 * (q : O)
        have hs_add (j : Fin (k₀ + 1)) : eps0 * (q : O) + s j = f (eps0 * (q : O) + v₀ j) :=
          Ordinal.add_sub_cancel_of_le (hge_all j)
        have hs_lt_r (j : Fin (k₀ + 1)) : s j < r := by
          apply (add_lt_add_iff_left (eps0 * (q : O))).mp
          rw [hs_add j]; exact hlt_all j
        have hs_mono : StrictMono s := fun j₁ j₂ h12 => by
          apply (add_lt_add_iff_left (eps0 * (q : O))).mp
          rw [hs_add j₁, hs_add j₂]
          exact rf.mono _ (hF_sh j₁) _ (hF_sh j₂) (add_lt_add_right (hv₀.1.1 h12) _)
        have hs_real : Realizes D₀ s := by
          refine ⟨hs_mono, fun req hreq => ?_⟩
          have hw0 : req.1.1 = 0 := hD₀0 req hreq
          rcases req with ⟨⟨wm, hwm⟩, ⟨uM, vM⟩⟩
          dsimp only at hw0
          subst hw0
          set a₁ := uM ⟨0, by omega⟩
          set a₂ := vM ⟨0, by omega⟩
          have hR0 : Reach (v₀ a₁) (v₀ a₂) :=
            (hv₀.1.2 ⟨⟨0, hwm⟩, (uM, vM)⟩ hreq).congr
              (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₁])
              (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₂])
          have hRs : Reach (s a₁) (s a₂) := by
            rcases (hv₀.1.1.le_iff_le.mp (reach_le hR0)).eq_or_lt with h12_eq | h12_lt
            · rw [h12_eq]; exact reach_refl _
            · have hpos_a₁ : (0 : O) < v₀ a₁ := by
                by_contra! h0
                have h0' : v₀ a₁ = 0 := le_antisymm h0 zero_le
                rw [h0'] at hR0
                exact not_reach_zero_pos (h0' ▸ hv₀.1.1 h12_lt) hR0
              have hs₁_pos : (0 : O) < s a₁ := by
                apply (add_lt_add_iff_left (eps0 * (q : O))).mp
                rw [add_zero, hs_add a₁]
                exact hfq_ge.trans_lt (rf.mono _ (hF_mul q hq_pos le_rfl) _ (hF_sh a₁)
                  (by simpa using add_lt_add_right hpos_a₁ (eps0 * (q : O))))
              have hRsh : Reach (eps0 * (q : O) + v₀ a₁) (eps0 * (q : O) + v₀ a₂) := by
                rw [reach_eps0_mul_add_iff (hv₀_lt a₁) (hv₀_lt a₂)]
                exact Or.inr (Or.inl ⟨hq_pos, rfl,
                  Or.inr ((reach_iff_pureR1_of_lt_eps0 (hv₀_lt a₁) (hv₀_lt a₂)).mp hR0)⟩)
              have hRf : Reach (eps0 * (q : O) + s a₁) (eps0 * (q : O) + s a₂) := by
                rw [hs_add a₁, hs_add a₂]
                exact rf.keep 0 (fun _ => eps0 * (q : O) + v₀ a₁) (fun _ => eps0 * (q : O) + v₀ a₂)
                  hRsh (fun _ _ => ⟨hF_sh a₁, hF_sh a₂⟩)
              rw [reach_eps0_mul_add_iff ((hs_lt_r a₁).trans hr) ((hs_lt_r a₂).trans hr)] at hRf
              rcases hRf with ⟨_, hq0, _⟩ | ⟨_, _, h0 | hR1⟩ | ⟨_, hltq, _⟩
              · omega
              · exact absurd h0 hs₁_pos.ne'
              · exact (reach_iff_pureR1_of_lt_eps0 ((hs_lt_r a₁).trans hr) ((hs_lt_r a₂).trans hr)).mpr hR1
              · omega
          exact hRs.congr
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₁])
            (fun l hl => by obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl; simp [padIdx, a₂])
        have hr_le : r ≤ s i₀ := hv₀i ▸ hv₀.2 s hs_real i₀
        exact not_lt_of_ge hr_le (hs_lt_r i₀)

/-- **Unconditional ZFC `LowerBelow (ε₀ · ω + 3)`:**
fixed prefixes of every row with roof `< ε₀ · ω + 3` (including rows with roof `ε₀ · ω + 2`
that move the interior pin `ε₀ · ω + 1 ↦ ε₀ · ω`) can be arbitrarily lowered. -/
theorem lowerBelow_eps0_mul_omega_add_three : LowerBelow (eps0 * ω + 3) := by
  intro n x y hE hy r hr hfix q hqm _ hqle
  have h12 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  have hyn_le : y n ≤ eps0 * ω + 2 := Order.le_of_lt_add_one (add_three_eq (eps0 * ω) ▸ hy)
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact hE.congr (fun _ _ => by simp [replacePrefix]) (fun _ _ => by simp [replacePrefix])
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let x' : ℕ → O := replacePrefix x r q
  let y' : ℕ → O := replacePrefix y r q
  have hsh' : Shape (k + 1) x' y' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      dsimp only [x', replacePrefix]
      split_ifs with hi hj' hj'
      · exact hqm i j hij hj'
      · exact (hqle i hi).trans_lt (hE.shape.left i j hij hj)
      · omega
      · exact hE.shape.left i j hij hj
    · intro i j hij hj
      dsimp only [y', replacePrefix]
      split_ifs with hi hj' hj'
      · exact hqm i j hij hj'
      · exact ((hqle i hi).trans_eq (hfix i hi)).trans_lt (hE.shape.right i j hij hj)
      · omega
      · exact hE.shape.right i j hij hj
    · intro i hi
      dsimp only [x', y', replacePrefix]
      split_ifs with hir
      · exact le_rfl
      · exact hE.shape.le i hi
  have hx'top : x' (k + 1) = x (k + 1) := by simp [x', replacePrefix, not_lt.mpr hr]
  have hy'top : y' (k + 1) = y (k + 1) := by simp [y', replacePrefix, not_lt.mpr hr]
  have hy'k_le : y' k ≤ y k := by
    dsimp only [y', replacePrefix]
    split_ifs with hkr
    · exact (hqle k hkr).trans_eq (hfix k hkr)
    · exact le_rfl
  change E (k + 1) x' y'
  -- Split on `y (k + 1) ≤ ε₀ · ω`, `y (k + 1) = ε₀ · ω + 1`, `y (k + 1) = ε₀ · ω + 2`.
  rcases le_or_gt (y (k + 1)) (eps0 * ω) with hle_omega | hgt_omega
  · have hfix_all : ∀ i ≤ k, x' i = y' i := fun i hi => by
      dsimp only [x', y', replacePrefix]
      split_ifs with hir
      · rfl
      · exact E_eq_below_top_of_le_eps0_mul_omega hE hle_omega i (Nat.lt_succ_of_le hi)
    rcases hle_omega.eq_or_lt with htop_eq | htop_lt
    · obtain ⟨_, _, hxtop | ⟨m, hm1, hyk_m, hm_x⟩⟩ := (E_succ_eps0_mul_omega_iff htop_eq).mp hE
      · exact (E_succ_eps0_mul_omega_iff (hy'top.trans htop_eq)).mpr
          ⟨hsh', hfix_all, Or.inl (hx'top.trans hxtop)⟩
      · exact (E_succ_eps0_mul_omega_iff (hy'top.trans htop_eq)).mpr
          ⟨hsh', hfix_all, Or.inr ⟨m, hm1, hy'k_le.trans_lt hyk_m, hx'top.symm ▸ hm_x⟩⟩
    · obtain ⟨_, _, hxtop | ⟨root, hyk_r, hr_x, hR⟩⟩ := (E_succ_lt_eps0_mul_omega_iff htop_lt).mp hE
      · exact (E_succ_lt_eps0_mul_omega_iff (hy'top.symm ▸ htop_lt)).mpr
          ⟨hsh', hfix_all, Or.inl (by rw [hx'top, hy'top, hxtop])⟩
      · exact (E_succ_lt_eps0_mul_omega_iff (hy'top.symm ▸ htop_lt)).mpr
          ⟨hsh', hfix_all, Or.inr ⟨root, hy'k_le.trans_lt hyk_r, hx'top.symm ▸ hr_x, hy'top.symm ▸ hR⟩⟩
  · have h1le : eps0 * ω + 1 ≤ y (k + 1) := Order.add_one_le_of_lt hgt_omega
    rcases h1le.eq_or_lt with hy1 | hgt1
    · -- `y (k + 1) = ε₀ · ω + 1`.
      have hhy1 : y (k + 1) = eps0 * ω + 1 := hy1.symm
      have heq_orig : ∀ i ≤ k, x i = y i := fun i hi =>
        E_eq_of_y_le_eps0_mul_omega hE (Nat.lt_succ_of_le hi)
          (Order.le_of_lt_add_one (hhy1 ▸ hE.shape.right i (k + 1) (Nat.lt_succ_of_le hi) le_rfl))
      have hfix_all : ∀ i ≤ k, x' i = y' i := fun i hi => by
        dsimp only [x', y', replacePrefix]; split_ifs; rfl; exact heq_orig i hi
      rcases (hE.shape.le (k + 1) le_rfl).eq_or_lt with htop_eq | htop_lt
      · refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
        rcases hi.eq_or_lt with rfl | hilt
        · rw [hx'top, hy'top, htop_eq]
        · exact hfix_all i (Nat.lt_succ_iff.mp hilt)
      · have hx_le : x (k + 1) ≤ eps0 * ω := Order.le_of_lt_add_one (hhy1 ▸ htop_lt)
        rcases hx_le.eq_or_lt with hx_eq | hx_lt
        · have hyk_lt : y k < eps0 * ω := by
            rw [← heq_orig k le_rfl, ← hx_eq]
            exact hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
          exact E_of_reach_between hsh' hfix_all
            (hy'k_le.trans_lt hyk_lt) (by rw [hx'top, hx_eq])
            (by rw [hy'top, hhy1]; exact reach_eps0_mul_omega_add_one)
        · have hyk_lt : y k < eps0 * ω := by
            rw [← heq_orig k le_rfl]
            exact (hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl).trans hx_lt
          have hvc : ∀ i < k + 1, y i < eps0 * ω := fun i hi => by
            rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
            · exact hyk_lt
            · exact (hE.shape.right i k hlt (Nat.le_succ k)).trans hyk_lt
          have hE_low := E_lower_roof hE hx_lt.le (hhy1 ▸ (lt_add_one _).le) hvc
          obtain ⟨_, _, htop_bad | ⟨m, hm1, hyk_m, hm_x⟩⟩ :=
            (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
          · exact absurd htop_bad hx_lt.ne
          · have hyk_m' : y k < eps0 * (m : O) := by simpa [show k ≠ k + 1 by omega] using hyk_m
            exact E_of_reach_between hsh' hfix_all
              (hy'k_le.trans_lt hyk_m') (hx'top.symm ▸ hm_x)
              (by rw [hy'top, hhy1]; exact reach_trans (reach_eps0_mul_omega hm1) reach_eps0_mul_omega_add_one)
    · -- `y (k + 1) = ε₀ · ω + 2`.
      have hhy2 : y (k + 1) = eps0 * ω + 2 :=
        le_antisymm hyn_le ((add_two_eq (eps0 * ω)).symm ▸ Order.add_one_le_of_lt hgt1)
      have heq_lt_k : ∀ i < k, x i = y i := fun i hi => by
        have hyk_le : y k ≤ eps0 * ω + 1 :=
          Order.le_of_lt_add_one (by rw [← add_two_eq, ← hhy2]; exact hE.shape.right k (k + 1) (Nat.lt_succ_self k) le_rfl)
        have hyi_le : y i ≤ eps0 * ω :=
          Order.le_of_lt_add_one ((hE.shape.right i k hi (Nat.le_succ k)).trans_le hyk_le)
        exact E_eq_of_y_le_eps0_mul_omega hE (hi.trans (Nat.lt_succ_self k)) hyi_le
      rcases (hE.shape.le k (Nat.le_succ k)).eq_or_lt with hxk_eq_yk | hxk_lt_yk
      · -- Subcase 1: no moving pin (`x k = y k`).
        have heq_orig : ∀ i ≤ k, x i = y i := fun i hi =>
          hi.eq_or_lt.elim (fun h => h ▸ hxk_eq_yk) (heq_lt_k i)
        have hfix_all : ∀ i ≤ k, x' i = y' i := fun i hi => by
          dsimp only [x', y', replacePrefix]; split_ifs; rfl; exact heq_orig i hi
        rcases (hE.shape.le (k + 1) le_rfl).eq_or_lt with htop_eq | htop_lt
        · refine (E.refl hsh'.left).congr (fun _ _ => rfl) (fun i hi => ?_)
          rcases hi.eq_or_lt with rfl | hilt
          · rw [hx'top, hy'top, htop_eq]
          · exact hfix_all i (Nat.lt_succ_iff.mp hilt)
        · have hx_le1 : x (k + 1) ≤ eps0 * ω + 1 :=
            Order.le_of_lt_add_one (by rw [← add_two_eq, ← hhy2]; exact htop_lt)
          rcases lt_or_ge (x (k + 1)) (eps0 * ω) with hx_lt_omega | hx_ge_omega
          · have hyk_lt : y k < eps0 * ω := by
              rw [← hxk_eq_yk]
              exact (hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl).trans hx_lt_omega
            have hvc : ∀ i < k + 1, y i < eps0 * ω := fun i hi => by
              rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
              · exact hyk_lt
              · exact (hE.shape.right i k hlt (Nat.le_succ k)).trans hyk_lt
            have hE_low := E_lower_roof hE hx_lt_omega.le
              (hhy2 ▸ (lt_add_one _).le.trans h12.le) hvc
            obtain ⟨_, _, htop_bad | ⟨m, hm1, hyk_m, hm_x⟩⟩ :=
              (E_succ_eps0_mul_omega_iff (by simp)).mp hE_low
            · exact absurd htop_bad hx_lt_omega.ne
            · have hyk_m' : y k < eps0 * (m : O) := by simpa [show k ≠ k + 1 by omega] using hyk_m
              exact E_of_reach_between hsh' hfix_all
                (hy'k_le.trans_lt hyk_m') (hx'top.symm ▸ hm_x)
                (by rw [hy'top, hhy2]; exact reach_trans (reach_eps0_mul_omega hm1) reach_eps0_mul_omega_add_two)
          · -- `ε₀ · ω ≤ x (k + 1) ≤ ε₀ · ω + 1`.
            rcases lt_or_ge (y k) (eps0 * ω) with hyk_lt | hyk_ge
            · exact E_of_reach_between hsh' hfix_all
                (hy'k_le.trans_lt hyk_lt) (hx'top.symm ▸ hx_ge_omega)
                (by rw [hy'top, hhy2]; exact reach_eps0_mul_omega_add_two)
            · exfalso
              -- `ε₀ · ω ≤ y k = x k < x (k + 1) ≤ ε₀ · ω + 1`, so `y k = x k = ε₀ · ω` and `x (k + 1) = ε₀ · ω + 1`: impossible!
              have hlt_yk_x : y k < x (k + 1) :=
                hxk_eq_yk ▸ hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
              have hyk_eq : y k = eps0 * ω :=
                le_antisymm (Order.le_of_lt_add_one (hlt_yk_x.trans_le hx_le1)) hyk_ge
              have hxtop_eq : x (k + 1) = eps0 * ω + 1 :=
                le_antisymm hx_le1 (Order.add_one_le_of_lt (hyk_eq ▸ hlt_yk_x))
              let F : Finset O := {eps0 * ω, eps0 * ω + 1}
              have hlow : ∀ p ∈ F, p < y (k + 1) := by
                intro p hp
                rw [hhy2]
                rcases Finset.mem_insert.mp hp with rfl | hp'
                · exact (lt_add_one _).trans h12
                · rw [Finset.mem_singleton.mp hp']; exact h12
              obtain ⟨f, rf⟩ := hE.respond F hlow
              have h0F : eps0 * ω ∈ F := Finset.mem_insert_self _ _
              have h1F : eps0 * ω + 1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hf0 : f (eps0 * ω) = eps0 * ω := by
                have := rf.pin k (Nat.le_succ k) (hyk_eq.symm ▸ h0F)
                rwa [hyk_eq, hxk_eq_yk, hyk_eq] at this
              have hf1_lt : f (eps0 * ω + 1) < eps0 * ω + 1 := by
                simpa [hxtop_eq] using rf.bound _ h1F
              have hf0_lt : eps0 * ω < f (eps0 * ω + 1) := by
                simpa [hf0] using rf.mono _ h0F _ h1F (lt_add_one _)
              exact not_lt_of_ge (Order.le_of_lt_add_one hf1_lt) hf0_lt
      · -- Subcase 2: moving pin at `k` (`x k < y k`), so `y k = ε₀ · ω + 1` and `x k = ε₀ · ω`!
        have hyk_gt : eps0 * ω < y k := by
          by_contra! hle
          exact hxk_lt_yk.ne (E_eq_of_y_le_eps0_mul_omega hE (Nat.lt_succ_self k) hle)
        have hyk_le : y k ≤ eps0 * ω + 1 :=
          Order.le_of_lt_add_one (by rw [← add_two_eq, ← hhy2]; exact hE.shape.right k (k + 1) (Nat.lt_succ_self k) le_rfl)
        have hyk_eq : y k = eps0 * ω + 1 := le_antisymm hyk_le (Order.add_one_le_of_lt hyk_gt)
        have hxk_le : x k ≤ eps0 * ω := Order.le_of_lt_add_one (hyk_eq ▸ hxk_lt_yk)
        have hxk_eq : x k = eps0 * ω := by
          rcases hxk_le.eq_or_lt with heq | hlt
          · exact heq
          · exact (not_E_moving_below_eps0_mul_omega hE hyk_eq hhy2 hlt).elim
        have hr_le_k : r ≤ k := by
          by_contra! hkr
          exact hxk_lt_yk.ne (hfix k hkr)
        have hxtop_ge : eps0 * ω + 1 ≤ x (k + 1) :=
          Order.add_one_le_of_lt (hxk_eq ▸ hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl)
        have hshift_wid :
            E 1 (fun i => if i = 0 then eps0 * ω else x (k + 1))
                (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2) := by
          have hw := E_widen_top_succ shiftRow_eps0_mul_omega
            (by simpa using hxtop_ge) (by simpa [← hhy2] using hE.shape.le (k + 1) le_rfl)
          refine hw.congr (fun i hi => ?_) (fun _ _ => rfl)
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simp
          · simp
        have hpre := E_prepend_prefix hshift_wid k x'
          (fun i j hij hjk => hsh'.left i j hij (hjk.le.trans (Nat.le_succ k)))
          (fun i hi => by
            have hlt_k : x' i < x' k := hsh'.left i k hi (Nat.le_succ k)
            have hx'k : x' k = eps0 * ω := by simp [x', replacePrefix, not_lt.mpr hr_le_k, hxk_eq]
            simpa [hx'k] using hlt_k)
        refine hpre.congr (fun i hi => ?_) (fun i hi => ?_)
        · by_cases hik : i < k
          · simp only [prepend, if_pos hik]
          · simp only [prepend, if_neg hik]
            have hik_ge : k ≤ i := not_lt.mp hik
            rcases hik_ge.eq_or_lt with rfl | hilt
            · simp [x', replacePrefix, not_lt.mpr hr_le_k, hxk_eq]
            · have hi_eq : i = k + 1 := by omega
              subst hi_eq
              simp only [Nat.add_sub_cancel_left, one_ne_zero, ↓reduceIte, hx'top]
        · by_cases hik : i < k
          · simp only [prepend, if_pos hik]
            dsimp only [x', y', replacePrefix]
            split_ifs with hir
            · rfl
            · exact heq_lt_k i hik
          · simp only [prepend, if_neg hik]
            have hik_ge : k ≤ i := not_lt.mp hik
            rcases hik_ge.eq_or_lt with rfl | hilt
            · simp [y', replacePrefix, not_lt.mpr hr_le_k, hyk_eq]
            · have hi_eq : i = k + 1 := by omega
              subst hi_eq
              simp only [Nat.add_sub_cancel_left, one_ne_zero, ↓reduceIte, hy'top, hhy2]

/-- **Main Threshold Theorem (unconditional in ZFC):**
`LowerCut (ε₀ · ω + 3)` holds in `Ordinal.{0}`. -/
theorem lowerCut_eps0_mul_omega_add_three : LowerCut (eps0 * ω + 3) :=
  LowerCut.mk' pinnedDownIn_eps0_mul_omega_add_three lowerBelow_eps0_mul_omega_add_three

end LowerCutEps0MulOmegaAddThree

/-! ### Section 4: Unconditional ZFC Consequences Above `ε₀` -/

section ConsequencesAboveEps0

private lemma eps0_mul_omega_add_three_eq_succ :
    eps0 * ω + 3 = (eps0 * ω + 2) + 1 := by
  rw [show (3 : O) = 2 + 1 from by norm_num, add_assoc]

/-- `LowerCut ((ε₀ · ω + 2) + 1)` in successor form. -/
theorem lowerCut_eps0_mul_omega_add_two_succ : LowerCut ((eps0 * ω + 2) + 1) :=
  eps0_mul_omega_add_three_eq_succ ▸ lowerCut_eps0_mul_omega_add_three

/-- **Unconditional ZFC `RelCut` strictly above `ε₀`:** `RelCut (ε₀ · ω + 3)`. -/
theorem relCut_eps0_mul_omega_add_three : RelCut (eps0 * ω + 3) :=
  relCut_of_lowerCut lowerCut_eps0_mul_omega_add_three

/-- **Unconditional ZFC `ShiftIsoE` strictly above `ε₀`:** `ShiftIsoE (ε₀ · ω + 3)`. -/
theorem shiftIsoE_eps0_mul_omega_add_three : ShiftIsoE (eps0 * ω + 3) :=
  eps0_mul_omega_add_three_eq_succ.symm ▸
    shiftIsoE_of_lowerCut_succ lowerCut_eps0_mul_omega_add_two_succ

/-- **Unconditional ZFC `ω`-bootstrapped `LowerCut`:** `LowerCut ((ε₀ · ω + 3) * ω)`. -/
theorem lowerCut_eps0_mul_omega_add_three_mul_omega : LowerCut ((eps0 * ω + 3) * ω) :=
  eps0_mul_omega_add_three_eq_succ.symm ▸
    lowerCut_mul_omega_of_succ lowerCut_eps0_mul_omega_add_two_succ

/-- **Unconditional ZFC `ω`-bootstrapped `RelCut`:** `RelCut ((ε₀ · ω + 3) * ω)`. -/
theorem relCut_eps0_mul_omega_add_three_mul_omega : RelCut ((eps0 * ω + 3) * ω) :=
  relCut_of_lowerCut lowerCut_eps0_mul_omega_add_three_mul_omega

/-- **Strict ZFC separation of `LowerCut` from `CutLowerData`:**
at `B = ε₀ · ω + 3`, `LowerCut B` holds while `CutLowerData B` fails unconditionally in ZFC. -/
theorem lowerCut_strictly_stronger_than_cutLowerData :
    LowerCut (eps0 * ω + 3) ∧ ¬ CutLowerData (eps0 * ω + 3) := by
  refine ⟨lowerCut_eps0_mul_omega_add_three, fun hcut => ?_⟩
  have h23 : eps0 * ω + 2 < eps0 * ω + 3 := by
    rw [eps0_mul_omega_add_three_eq_succ]; exact lt_add_one _
  have heq := hcut.eqBelowTop 1
    (fun i => if i = 0 then eps0 * ω else eps0 * ω + 1)
    (fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2)
    shiftRow_eps0_mul_omega (by simpa using h23) 0 (by omega)
  simp only [↓reduceIte] at heq
  exact (lt_add_one (eps0 * ω)).ne heq

/-- **New unconditional ZFC lower bound on `S_E`:** `(ε₀ · ω + 3) * ω ≤ S_E`. -/
theorem eps0_mul_omega_add_three_mul_omega_le_stageOne :
    (eps0 * ω + 3) * ω ≤ (iterCore ordinal_omegaRegular 1).1 :=
  lowerCut_le_stageOne ordinal_omegaRegular lowerCut_eps0_mul_omega_add_three_mul_omega

/-- **Unconditional ZFC absorption of `S_E`:** `(ε₀ · ω + 3) + S_E = S_E`. -/
theorem add_stageOne_eq_eps0_mul_omega_add_three :
    (eps0 * ω + 3) + (iterCore ordinal_omegaRegular 1).1 = (iterCore ordinal_omegaRegular 1).1 :=
  eps0_mul_omega_add_three_eq_succ.symm ▸
    add_stageOne_eq_of_lowerCut_succ ordinal_omegaRegular lowerCut_eps0_mul_omega_add_two_succ

/-- **Unconditional ZFC absorption of `S_min`:** `(ε₀ · ω + 3) + S_min = S_min`. -/
theorem add_coordMinBound_eq_eps0_mul_omega_add_three :
    (eps0 * ω + 3) + coordMinBound ordinal_omegaRegular = coordMinBound ordinal_omegaRegular :=
  eps0_mul_omega_add_three_eq_succ.symm ▸
    add_coordMinBound_eq_of_lowerCut_succ ordinal_omegaRegular lowerCut_eps0_mul_omega_add_two_succ

/-- **Unconditional ZFC absorption of the least core point `C_E`:**
if `IsLeast Core c`, then `(ε₀ · ω + 3) + c = c`. -/
theorem add_leastCore_eq_eps0_mul_omega_add_three {c : O} (hc : IsLeast {x : O | Core x} c) :
    (eps0 * ω + 3) + c = c := by
  have hle : eps0 * ω + 2 + 1 ≤ c := by
    rw [← eps0_mul_omega_add_three_eq_succ]
    exact (lowerCut_le_stageOne ordinal_omegaRegular lowerCut_eps0_mul_omega_add_three).trans
      ((stageOne_le_coordMinBound ordinal_omegaRegular).trans
        ((coordMinBound_le_coreLimit ordinal_omegaRegular).trans
          (coreLimit_least ordinal_omegaRegular hc.1)))
  exact eps0_mul_omega_add_three_eq_succ.symm ▸
    add_leastCore_eq_of_lowerCut_succ lowerCut_eps0_mul_omega_add_two_succ hc hle

/-- **Parameter closure below `(ε₀ · ω + 3) * ω` (unconditional in ZFC):**
every parameterized positive demand with parameters strictly below `(ε₀ · ω + 3) * ω` has
its least top strictly below `S_E`. -/
theorem leastTopParam_lt_stageOne_of_lt_mul_omega {k : ℕ}
    (q : ParamDemand ((eps0 * ω + 3) * ω) (k + 1)) {t : O} (hlt : LeastTopParam q t) :
    t < (iterCore ordinal_omegaRegular 1).1 :=
  leastTopParam_lt_stageOne_of_lowerCut ordinal_omegaRegular
    lowerCut_eps0_mul_omega_add_three_mul_omega q hlt

end ConsequencesAboveEps0

end LogicUnity.CrossRepo.JointPinsLowerCutAlgebra

#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.hardWallE_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_zero
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_mono_of_pinnedDownIn
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_iSup
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_iSup_nat
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.E_raise_prefix_eq_of_lowerCut
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.E_raise_prefix_lt_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.shiftIsoE_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_add_of_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_mul_nat_of_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_mul_omega_of_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.relCut_add_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.relCut_mul_omega_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_lt_stageOne_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_stageOne_eq_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.mul_omega_le_stageOne_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_lt_coordMinBound_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_coordMinBound_eq_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.mul_omega_le_coordMinBound_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_leastCore_eq_of_lowerCut_succ
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.pinnedBelowIn_eps0_mul_add_of_gt
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.pinnedDownIn_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerBelow_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.relCut_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.shiftIsoE_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_eps0_mul_omega_add_three_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.relCut_eps0_mul_omega_add_three_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.lowerCut_strictly_stronger_than_cutLowerData
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.eps0_mul_omega_add_three_mul_omega_le_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_stageOne_eq_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_coordMinBound_eq_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.add_leastCore_eq_eps0_mul_omega_add_three
#print axioms LogicUnity.CrossRepo.JointPinsLowerCutAlgebra.leastTopParam_lt_stageOne_of_lt_mul_omega
