import LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
import LogicUnity.CrossRepo.JointPinsEps0MulOmega
import LogicUnity.CrossRepo.JointPinsCoordMinClosure
import R1Calculator.Correctness

/-!
# JOINTPINS (`E`-Side): General `CutLowerData` Closure Algebra, Unconditional Prefix-Prepending, Exact `< ε₀` `HardWallE` Characterization, and `CutLowerData`-Bootstrapping for `S_E`, `S_min`, and `C_E`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side):
*"Does the closure stop at stage one (`S_E = C_E`)?"*

All theorems compile directly against the unmodified repository (`8442f8a`) with standard axioms
only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and zero `native_decide`.

## Main results

1. **General `CutLowerData` necessity, monotonicity, directed suprema, prefix-prepending, and `ShiftIsoE` (`Section 1`):**
   - `hardWallE_of_cutLowerData_succ`: `CutLowerData (H + 1) → HardWallE H` (exact necessity).
   - `cutLowerData_zero` and `cutLowerData_mono_of_pinnedDownIn`.
   - `cutLowerData_iSup` and `cutLowerData_iSup_nat`: closure of `CutLowerData` under directed suprema
     and monotone `ℕ`-sequences.
   - `cutLowerData_succ`, `E_raise_prefix_eq_of_cut`, `E_raise_prefix_lt_of_cutSucc`.
   - `E_prepend_prefix` and `E_prepend_drop_head`: unconditional prefix-prepending and head-dropping.
   - `shiftIsoE_of_cutLowerData_succ`: `CutLowerData (H + 1) → ShiftIsoE (H + 1)`.

2. **Additive and multiplicative closure of `CutLowerData` (`Section 2`):**
   - `cutLowerData_add_of_succ`: `CutLowerData (H + 1) → CutLowerData B → CutLowerData ((H + 1) + B)`.
   - `cutLowerData_mul_nat_of_succ` and `cutLowerData_mul_omega_of_succ`:
     `CutLowerData (H + 1) → CutLowerData ((H + 1) * n)` and `CutLowerData ((H + 1) * ω)`.

3. **Exact `< ε₀` characterization `CutLowerData (H + 1) ↔ HardWallE H` (`Section 3`):**
   - `pinnedDownIn_succ_of_hardWallE_lt_eps0`: for every `H < ε₀` with `HardWallE H`,
     `PinnedDownIn (H + 1)`.
   - `cutLowerData_succ_iff_hardWallE_of_lt_eps0`: for every `H < ε₀`,
     `CutLowerData (H + 1) ↔ HardWallE H`.
   - `shiftIsoE_succ_of_hardWallE_lt_eps0`, `cutLowerData_succ_of_leastTop_lt_eps0`, and
     `exists_cutLowerData_succ_between_lt_eps0`: cofinal `CutLowerData (H + 1)` and
     `ShiftIsoE (H + 1)` cuts below `ε₀`, unconditional in ZFC.

4. **General `CutLowerData`-absorption and `ω`-bootstrapping for `S_E`, `S_min`, and `C_E` (`Section 4`):**
   - `add_lt_stageOne_of_cutLowerData_succ`, `add_stageOne_eq_of_cutLowerData_succ`, and
     `mul_omega_le_stageOne_of_cutLowerData_succ`:
     `CutLowerData (H + 1)` implies `(H + 1) + b < S_E` for all `b < S_E`,
     `(H + 1) + S_E = S_E`, and `(H + 1) * ω ≤ S_E`.
   - `add_lt_coordMinBound_of_cutLowerData_succ`, `add_coordMinBound_eq_of_cutLowerData_succ`, and
     `mul_omega_le_coordMinBound_of_cutLowerData_succ`:
     same for `S_min`.
   - `add_leastCore_eq_of_shiftIsoE`: `ShiftIsoE D → IsLeast Core c → D ≤ c → D + c = c`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5`).**
-/

namespace LogicUnity.CrossRepo.JointPinsCutClosureAlgebra

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
  (not_pinnedBelowIn_of_reach eps0_pos eps0_ne_zero)
open LogicUnity.CrossRepo.JointPinsCoordMinClosure
open scoped Ordinal

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### Section 1: General `CutLowerData` Necessity, Monotonicity, Directed Suprema, and `ShiftIsoE` -/

section GeneralCutAlgebra

private theorem reach_down {a b c : O} (h : Reach a c) (hab : a ≤ b) (hbc : b ≤ c) :
    Reach a b := by
  refine unfold_E.mpr ⟨⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => hab⟩,
    fun F low => ?_⟩
  obtain ⟨f, r⟩ := h.respond F (fun p hp => (low p hp).trans_le hbc)
  exact ⟨f, r.mono, r.fix, fun _ _ hb => absurd (low b hb) (lt_irrefl b), r.bound, r.keep⟩

/-- **Exact necessity at successor cuts:** `CutLowerData (H + 1)` forces `HardWallE H`. -/
theorem hardWallE_of_cutLowerData_succ {H : O} (hH : CutLowerData (H + 1)) : HardWallE H := by
  intro a ha c hc hreach
  have hlt : a < H + 1 := Order.lt_add_one_iff.mpr ha
  have hle : H + 1 ≤ c := Order.add_one_le_iff.mpr hc
  have hreach' : Reach a (H + 1) := reach_down hreach hlt.le hle
  exact not_pinnedBelowIn_of_reach hreach' hlt (hH.pinnedDownIn a hlt)

/-- `CutLowerData 0` holds vacuously. -/
theorem cutLowerData_zero : CutLowerData (0 : O) where
  pinnedDownIn _ ha := absurd ha (not_lt_of_ge zero_le)
  eqBelowTop _ _ _ _ hy := absurd hy (not_lt_of_ge zero_le)
  lowerBelow _ _ _ _ hy := absurd hy (not_lt_of_ge zero_le)

/-- Any cut `B₁ ≤ B₂` inheriting `eqBelowTop` and `lowerBelow` from `CutLowerData B₂`
needs only `PinnedDownIn B₁` to satisfy `CutLowerData B₁`. -/
theorem cutLowerData_mono_of_pinnedDownIn {B₁ B₂ : O} (h12 : B₁ ≤ B₂)
    (hB₂ : CutLowerData B₂) (hpin : PinnedDownIn B₁) : CutLowerData B₁ where
  pinnedDownIn := hpin
  eqBelowTop n x y hE hy := hB₂.eqBelowTop n x y hE (hy.trans_le h12)
  lowerBelow n x y hE hy r hr hfix q hqm hqB₁ hqle :=
    hB₂.lowerBelow n x y hE (hy.trans_le h12) r hr hfix q hqm
      (fun i hi => (hqB₁ i hi).trans_le h12) hqle

/-- **Directed-supremum closure of `CutLowerData`:** if `f : ι → O` is a nonempty directed
family of `CutLowerData` cuts, then `⨆ i, f i` satisfies `CutLowerData`. -/
theorem cutLowerData_iSup {ι : Type*} [Nonempty ι] [Small.{0} ι]
    (f : ι → O) (hdir : Directed (· ≤ ·) f) (hf : ∀ i, CutLowerData (f i)) :
    CutLowerData (⨆ i, f i) := by
  have hbdd : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := (lt_ciSup_iff hbdd).mp ha
    exact ((hf i).pinnedDownIn a hi).mono (le_ciSup hbdd i)
  · intro n x y hE hy i hi
    obtain ⟨j, hj⟩ := (lt_ciSup_iff hbdd).mp hy
    exact (hf j).eqBelowTop n x y hE hj i hi
  · intro n x y hE hy r hr hfix q hqm hqB hqle
    -- Find one index `j` with `y n < f j` and `q i < f j` for all `i < r`.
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

/-- Monotone `ℕ`-sequence specialization of `cutLowerData_iSup`. -/
theorem cutLowerData_iSup_nat (f : ℕ → O) (hmono : Monotone f) (hf : ∀ n, CutLowerData (f n)) :
    CutLowerData (⨆ n, f n) :=
  cutLowerData_iSup f (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩) hf

/-- Lift a `RowReq (k + 1)` into `RowReq (k + 2)` leaving the last slot unconstrained. -/
private def liftRowReqOne {k : ℕ} (r : RowReq (k + 1)) : RowReq (k + 2) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨(r.2.1 i).1, by omega⟩, fun i => ⟨(r.2.2 i).1, by omega⟩)⟩

/-- **Successor lifting of `CutLowerData`:** `CutLowerData (H + 1) → CutLowerData (H + 1 + 1)`. -/
theorem cutLowerData_succ {H : O} (hH : CutLowerData (H + 1)) : CutLowerData (H + 1 + 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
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
  · intro n x y hE hy i hi
    rcases (Order.lt_add_one_iff.mp hy).lt_or_eq with hlt | heq
    · exact hH.eqBelowTop n x y hE hlt i hi
    · exact eq_of_lt_cut hH hE hi (heq ▸ hE.shape.right i n hi le_rfl)
  · intro n x y hE hy r hr hfix q hqm hqB hqle
    rcases (Order.lt_add_one_iff.mp hy).lt_or_eq with hlt | heq
    · refine hH.lowerBelow n x y hE hlt r hr hfix q hqm (fun i hi => ?_) hqle
      have hxi : x i < H + 1 := (hfix i hi ▸ hE.shape.right i n (hi.trans_le hr) le_rfl).trans hlt
      exact (hqle i hi).trans_lt hxi
    · refine E_lower_prefix_of_cut hH (y n) n x y rfl hE r hr hfix q hqm (fun i hi => ?_) hqle
      have hxi : x i < H + 1 := heq ▸ (hfix i hi ▸ hE.shape.right i n (hi.trans_le hr) le_rfl)
      exact (hqle i hi).trans_lt hxi

/-- **Prefix raising when `x s = B`:** under `CutLowerData B`, dropping a fixed prefix
`x i = y i < B` (`i < s ≤ n`) when `x s = B` preserves `E`. -/
theorem E_raise_prefix_eq_of_cut {B : O} (hB : CutLowerData B) :
    ∀ (top : O) (n : ℕ) (x y : ℕ → O), y n = top → E n x y →
      ∀ (s : ℕ), s ≤ n → (∀ i < s, x i = y i ∧ x i < B) → x s = B →
      E (n - s) (fun i => x (i + s)) (fun i => y (i + s)) := by
  intro top
  induction top using WellFoundedLT.induction with
  | ind top ih =>
  intro n x y htop hE s hs hpref hxs
  classical
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    exact hE.shape.left (i + s) (j + s) (by omega) (by omega)
  · intro i j hij hj
    exact hE.shape.right (i + s) (j + s) (by omega) (by omega)
  · intro i hi
    exact hE.shape.le (i + s) (by omega)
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
        have hstep := E_lower_prefix_of_cut hB _ m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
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

/-- **Prefix raising when `H + 1 < x s`:** under `CutLowerData (H + 1)`, replacing a fixed
prefix `< H + 1` by the single fixed pin `H + 1` preserves `E`. -/
theorem E_raise_prefix_lt_of_cutSucc {H : O} (hH : CutLowerData (H + 1)) :
    ∀ (n : ℕ) (x y : ℕ → O), E n x y →
      ∀ (s : ℕ), s ≤ n → (∀ i < s, x i = y i ∧ x i < H + 1) → H + 1 < x s →
      E (n - s + 1) (cons (H + 1) (fun i => x (i + s))) (cons (H + 1) (fun i => y (i + s))) := by
  intro n x y hE s hs hpref hxs
  classical
  have hH2 : CutLowerData (H + 1 + 1) := cutLowerData_succ hH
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
      have haB : a < H + 1 + 1 := (by simpa [cons] using ha0 : a < H + 1).trans (lt_add_one (H + 1))
      simp only [f', if_pos haB]
    · intro i hi hyF
      cases i with
      | zero =>
        simp only [cons, f', if_pos (lt_add_one (H + 1))]
      | succ i' =>
        simp only [cons] at hyF ⊢
        have hge : H + 1 + 1 ≤ y (i' + s) := by
          have h1 : H + 1 + 1 ≤ x s := Order.add_one_le_iff.mpr hxs
          have h2 : x s ≤ x (i' + s) := by
            rcases Nat.eq_zero_or_pos i' with rfl | hipos
            · simp
            · exact (hE.shape.left s (i' + s) (by omega) (by omega)).le
          exact h1.trans (h2.trans (hE.shape.le (i' + s) (by omega)))
        simp only [f', if_neg (not_lt.mpr hge)]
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
      · have hBum : H + 1 + 1 ≤ u m := cut_le_left_top_of_pinnedDownIn hH2.pinnedDownIn hEuv hBvm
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
        have hstep := E_lower_prefix_of_cut hH2 _ m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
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

/-- Prepend a prefix `q 0, …, q (s - 1)` in front of a tuple `u`. -/
def prepend (s : ℕ) (q u : ℕ → O) : ℕ → O :=
  fun i => if i < s then q i else u (i - s)

/-- **Unconditional prefix-prepending:** any strictly increasing prefix strictly below `u 0`
can be prepended to any `E m u v` row without changing the rest of the row. -/
theorem E_prepend_prefix {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    (s : ℕ) (q : ℕ → O)
    (hq_mono : ∀ i j, i < j → j < s → q i < q j)
    (hq_lt : ∀ i < s, q i < u 0) :
    E (s + m) (prepend s q u) (prepend s q v) := by
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    dsimp only [prepend]
    split_ifs with hi hj' hj'
    · exact hq_mono i j hij hj'
    · have h0 : u 0 ≤ u (j - s) := by
        rcases Nat.eq_zero_or_pos (j - s) with h | h
        · rw [h]
        · exact (hE.shape.left 0 (j - s) h (by omega)).le
      exact (hq_lt i hi).trans_le h0
    · omega
    · exact hE.shape.left (i - s) (j - s) (by omega) (by omega)
  · intro i j hij hj
    dsimp only [prepend]
    split_ifs with hi hj' hj'
    · exact hq_mono i j hij hj'
    · have h0 : u 0 ≤ v (j - s) := by
        have h1 : u 0 ≤ v 0 := hE.shape.le 0 (Nat.zero_le m)
        have h2 : v 0 ≤ v (j - s) := by
          rcases Nat.eq_zero_or_pos (j - s) with h | h
          · rw [h]
          · exact (hE.shape.right 0 (j - s) h (by omega)).le
        exact h1.trans h2
      exact (hq_lt i hi).trans_le h0
    · omega
    · exact hE.shape.right (i - s) (j - s) (by omega) (by omega)
  · intro i hi
    dsimp only [prepend]
    split_ifs with hlt
    · exact le_rfl
    · exact hE.shape.le (i - s) (by omega)
  · have hlow' : ∀ p ∈ F, p < v m := by
      intro p hp
      have := low p hp
      simpa [prepend] using this
    obtain ⟨f, rf⟩ := hE.respond F hlow'
    refine ⟨f, rf.mono, ?_, ?_, ?_, rf.keep⟩
    · intro a ha ha0
      have hau0 : a < u 0 := by
        dsimp only [prepend] at ha0
        split_ifs at ha0 with hs
        · exact ha0.trans (hq_lt 0 hs)
        · simpa using ha0
      exact rf.fix a ha hau0
    · intro i hi hvF
      dsimp only [prepend] at hvF ⊢
      split_ifs with his
      · rw [if_pos his] at hvF
        exact rf.fix (q i) hvF (hq_lt i his)
      · rw [if_neg his] at hvF
        exact rf.pin (i - s) (by omega) hvF
    · intro a ha
      simpa [prepend] using rf.bound a ha

/-- **Unconditional head-dropping prepend:** given `E (m + 1) (cons d u) (cons d v)` and a
nonempty strictly increasing prefix `q 0 < … < q (s - 1) < d` (`0 < s`), prepend `q` and drop
the auxiliary head `d` to obtain `E (s + m) (prepend s q u) (prepend s q v)`. -/
theorem E_prepend_drop_head {m : ℕ} {d : O} {u v : ℕ → O}
    (hE : E (m + 1) (cons d u) (cons d v))
    (s : ℕ) (hs : 0 < s) (q : ℕ → O)
    (hq_mono : ∀ i j, i < j → j < s → q i < q j)
    (hq_lt : ∀ i < s, q i < d) :
    E (s + m) (prepend s q u) (prepend s q v) := by
  have hpre : E (s + (m + 1)) (prepend s q (cons d u)) (prepend s q (cons d v)) :=
    E_prepend_prefix hE s q hq_mono (fun i hi => by simpa [cons] using hq_lt i hi)
  let φ : ℕ → ℕ := fun i => if i < s then i else i + 1
  have hres := hpre.restrict (m := s + m) (φ := φ)
    (by
      intro i j hij hj
      dsimp only [φ]
      split_ifs <;> omega)
    (by simp [φ, hs])
    (by
      dsimp only [φ]
      split_ifs <;> omega)
  refine hres.congr (fun i hi => ?_) (fun i hi => ?_)
  · by_cases his : i < s
    · simp [Function.comp_apply, φ, prepend, his]
    · have hnot : ¬ i + 1 < s := by omega
      have hsub : i + 1 - s = (i - s) + 1 := by omega
      simp only [Function.comp_apply, φ, prepend, if_neg his, if_neg hnot, hsub, cons]
  · by_cases his : i < s
    · simp [Function.comp_apply, φ, prepend, his]
    · have hnot : ¬ i + 1 < s := by omega
      have hsub : i + 1 - s = (i - s) + 1 := by omega
      simp only [Function.comp_apply, φ, prepend, if_neg his, if_neg hnot, hsub, cons]

/-- Left-addition by `D` is a full isomorphism of `E` at every width. -/
def ShiftIsoE (D : O) : Prop :=
  ∀ (m : ℕ) (u v : ℕ → O), E m (fun i => D + u i) (fun i => D + v i) ↔ E m u v

theorem shiftIsoE_add {D₁ D₂ : O} (h1 : ShiftIsoE D₁) (h2 : ShiftIsoE D₂) :
    ShiftIsoE (D₁ + D₂) := by
  intro m u v
  have heq1 : (fun i => D₁ + D₂ + u i) = (fun i => D₁ + (D₂ + u i)) := by
    funext i; exact add_assoc D₁ D₂ (u i)
  have heq2 : (fun i => D₁ + D₂ + v i) = (fun i => D₁ + (D₂ + v i)) := by
    funext i; exact add_assoc D₁ D₂ (v i)
  rw [heq1, heq2, h1, h2]

theorem shiftIsoE_mul_nat {D : O} (hD : ShiftIsoE D) : ∀ n : ℕ, ShiftIsoE (D * (n : O))
  | 0 => by
    intro m u v; simp
  | n + 1 => by
    have hmul : D * ((n + 1 : ℕ) : O) = D * (n : O) + D := by
      push_cast; rw [mul_add, mul_one]
    rw [hmul]
    exact shiftIsoE_add (shiftIsoE_mul_nat hD n) hD

/-- **Universal `CutLowerData`-shift isomorphism:** `CutLowerData (H + 1) → ShiftIsoE (H + 1)`. -/
theorem shiftIsoE_of_cutLowerData_succ {H : O} (hH : CutLowerData (H + 1)) :
    ShiftIsoE (H + 1) := by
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
      · intro i j hij hj
        exact (add_lt_add_iff_left D).mp (hE.shape.left i j hij hj)
      · intro i j hij hj
        exact (add_lt_add_iff_left D).mp (hE.shape.right i j hij hj)
      · intro i hi
        exact (add_le_add_iff_left D).mp (hE.shape.le i hi)
      · let F' : Finset O := insert H (F.image (D + ·))
        have hH_mem : H ∈ F' := Finset.mem_insert_self H _
        have him_mem {a : O} (ha : a ∈ F) : D + a ∈ F' :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem (D + ·) ha)
        have hlow' : ∀ p ∈ F', p < D + v m := by
          intro p hp
          rcases Finset.mem_insert.mp hp with hpH | hp'
          · rw [hpH]; exact (lt_add_one H).trans_le le_self_add
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp'
            exact add_lt_add_right (low a ha) D
        obtain ⟨f, rf⟩ := hE.respond F' hlow'
        have hfH : f H = H := rf.fix H hH_mem ((lt_add_one H).trans_le le_self_add)
        have hD_le : ∀ a ∈ F, D ≤ f (D + a) := by
          intro a ha
          have hlt : H < D + a := (lt_add_one H).trans_le le_self_add
          have hltf : f H < f (D + a) := rf.mono H hH_mem (D + a) (him_mem ha) hlt
          rw [hfH] at hltf
          exact Order.add_one_le_iff.mpr hltf
        let g : O → O := fun a => f (D + a) - D
        have hadd_g : ∀ a ∈ F, D + g a = f (D + a) := fun a ha =>
          Ordinal.add_sub_cancel_of_le (hD_le a ha)
        refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          apply (add_lt_add_iff_left D).mp
          rw [hadd_g a ha, hadd_g b hb]
          exact rf.mono (D + a) (him_mem ha) (D + b) (him_mem hb) (add_lt_add_right hab D)
        · intro a ha hau0
          apply (add_left_cancel (a := D))
          rw [hadd_g a ha]
          exact rf.fix (D + a) (him_mem ha) (add_lt_add_right hau0 D)
        · intro i hi hvF
          apply (add_left_cancel (a := D))
          rw [hadd_g (v i) hvF]
          exact rf.pin i hi (him_mem hvF)
        · intro a ha
          apply (add_lt_add_iff_left D).mp
          rw [hadd_g a ha]
          exact rf.bound (D + a) (him_mem ha)
        · intro r a b hEab inF
          have hbr_lt : b r < top := htop ▸ low (b r) (inF r le_rfl).2
          have hEab' : E r (fun i => D + a i) (fun i => D + b i) :=
            (ih (b r) hbr_lt r a b rfl).mpr hEab
          have hEfab := rf.keep r (fun i => D + a i) (fun i => D + b i) hEab'
            (fun i hi => ⟨him_mem (inF i hi).1, him_mem (inF i hi).2⟩)
          have hEgb' : E r (fun i => D + g (a i)) (fun i => D + g (b i)) :=
            hEfab.congr
              (fun i hi => (hadd_g (a i) (inF i hi).1).symm)
              (fun i hi => (hadd_g (b i) (inF i hi).2).symm)
          have hgbr_lt : g (b r) < top := by
            have h1 : D + g (b r) < D + u m := by
              rw [hadd_g (b r) (inF r le_rfl).2]
              exact rf.bound (D + b r) (him_mem (inF r le_rfl).2)
            have h2 : g (b r) < u m := (add_lt_add_iff_left D).mp h1
            have h3 : u m ≤ v m := (add_le_add_iff_left D).mp (hE.shape.le m le_rfl)
            exact htop ▸ h2.trans_le h3
          exact (ih (g (b r)) hgbr_lt r (g ∘ a) (g ∘ b) rfl).mp hEgb'
    · -- Backward: `E m u v → E m (D + u) (D + v)`
      intro hE
      refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
      · intro i j hij hj
        exact add_lt_add_right (hE.shape.left i j hij hj) D
      · intro i j hij hj
        exact add_lt_add_right (hE.shape.right i j hij hj) D
      · intro i hi
        exact add_le_add_right (hE.shape.le i hi) D
      · rcases eq_zero_or_pos (v m) with hvm0 | hvm_pos
        · -- Degenerate case `v m = 0`: every `p ∈ F` satisfies `p < D`, so `id` works.
          have hF_lt : ∀ p ∈ F, p < D := by
            intro p hp
            have := low p hp
            rwa [hvm0, add_zero] at this
          refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, ?_,
            fun _ _ _ hEab _ => hEab⟩
          · intro i hi hvF
            exact absurd (hF_lt _ hvF) (not_lt.mpr le_self_add)
          · intro a ha
            exact (hF_lt a ha).trans_le le_self_add
        · -- Main case `0 < v m`.
          let F_high : Finset O :=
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
              · -- Subcase `s = 0`: every `a i, b i ≥ D`.
                let a' : ℕ → O := fun i => a i - D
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
              · -- Subcase `0 < s`: mixed row. Split on `a s = D` vs `D < a s`.
                rcases (Nat.find_spec hex).eq_or_lt with has_eq | has_gt
                · -- `a s = D`: raise prefix via `E_raise_prefix_eq_of_cut`, shift, keep, shift back, prepend.
                  have hE_tail : E (r - s) (fun i => a (i + s)) (fun i => b (i + s)) :=
                    E_raise_prefix_eq_of_cut hH (b r) r a b rfl hEab s hs_le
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
                · -- `D < a s`: raise prefix via `E_raise_prefix_lt_of_cutSucc`, shift, keep, shift back, prepend+drop.
                  have hE_tail : E (r - s + 1) (cons D (fun i => a (i + s))) (cons D (fun i => b (i + s))) :=
                    E_raise_prefix_lt_of_cutSucc hH r a b hEab s hs_le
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

end GeneralCutAlgebra

/-! ### Section 2: Additive and Multiplicative Closure of `CutLowerData` -/

section AdditiveCutClosure

/-- Embed a `RowReq (k₁ + 1)` into the left block of `Fin ((k₁ + 1 + k₂) + 1)`. -/
private def liftRowLeft {k₁ k₂ : ℕ} (r : RowReq (k₁ + 1)) : RowReq ((k₁ + 1 + k₂) + 1) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨(r.2.1 i).1, by omega⟩, fun i => ⟨(r.2.2 i).1, by omega⟩)⟩

/-- Embed a `RowReq (k₂ + 1)` into the right block (shifted by `k₁ + 1`) of `Fin ((k₁ + 1 + k₂) + 1)`. -/
private def liftRowRight {k₁ k₂ : ℕ} (r : RowReq (k₂ + 1)) : RowReq ((k₁ + 1 + k₂) + 1) :=
  ⟨⟨r.1.1, by omega⟩,
    (fun i => ⟨k₁ + 1 + (r.2.1 i).1, by omega⟩,
     fun i => ⟨k₁ + 1 + (r.2.2 i).1, by omega⟩)⟩

/-- **Additive closure of `CutLowerData`:** if `CutLowerData (H + 1)` and `CutLowerData B`,
then `CutLowerData ((H + 1) + B)`. -/
theorem cutLowerData_add_of_succ {H B : O}
    (hH : CutLowerData (H + 1)) (hB : CutLowerData B) :
    CutLowerData ((H + 1) + B) := by
  classical
  set D : O := H + 1
  have hiso : ShiftIsoE D := shiftIsoE_of_cutLowerData_succ hH
  have hsub_add (x : O) : D + x - D = x := by
    apply add_left_cancel (a := D)
    exact Ordinal.add_sub_cancel_of_le le_self_add
  refine ⟨?_, ?_, ?_⟩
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
  · -- Field 2: `eqBelowTop`
    intro n x y hE hy i hi
    rcases lt_or_ge (y n) D with hynD | hDyn
    · exact hH.eqBelowTop n x y hE hynD i hi
    · have hDxn : D ≤ x n := cut_le_left_top_of_pinnedDownIn hH.pinnedDownIn hE hDyn
      have hex : ∃ j, D ≤ x j := ⟨n, hDxn⟩
      let s : ℕ := Nat.find hex
      have hs_le : s ≤ n := Nat.find_min' hex hDxn
      have hx_lt : ∀ j < s, x j < D := fun j hj => not_le.mp (Nat.find_min hex hj)
      have hx_ge : ∀ j, s ≤ j → j ≤ n → D ≤ x j := by
        intro j hsj hjn
        rcases hsj.eq_or_lt with rfl | hlt
        · exact Nat.find_spec hex
        · exact (Nat.find_spec hex).trans (hE.shape.left s j hlt hjn).le
      have hxy_eq : ∀ j < s, x j = y j := by
        intro j hj
        have hjlt : j < n := hj.trans_le hs_le
        rcases lt_or_ge (y j) D with hyjD | hDyj
        · exact eq_of_pinnedBelowIn hE hjlt ((hH.pinnedDownIn (y j) hyjD).mono hDyn)
        · exact absurd
            (lt_of_pinnedBelowIn hE hjlt ((hx_lt j hj).trans_le hDyj)
              ((hH.pinnedDownIn (x j) (hx_lt j hj)).mono hDyn))
            (lt_irrefl (x j))
      rcases lt_or_ge i s with his | hsi
      · exact hxy_eq i his
      · have hyn_sub : y n - D < B := by
          apply (add_lt_add_iff_left D).mp
          rwa [Ordinal.add_sub_cancel_of_le hDyn]
        have hDxi : D ≤ x i := hx_ge i hsi hi.le
        have hDyi : D ≤ y i := hDxi.trans (hE.shape.le i hi.le)
        have hsub_eq : x i - D = y i - D := by
          rcases (Nat.find_spec hex).eq_or_lt with hxs_eq | hxs_gt
          · have hE_tail : E (n - s) (fun j => x (j + s)) (fun j => y (j + s)) :=
              E_raise_prefix_eq_of_cut hH (y n) n x y rfl hE s hs_le
                (fun j hj => ⟨hxy_eq j hj, hx_lt j hj⟩) hxs_eq.symm
            let x' : ℕ → O := fun j => x (j + s) - D
            let y' : ℕ → O := fun j => y (j + s) - D
            have hE_sub : E (n - s) x' y' := by
              have hadd : E (n - s) (fun j => D + x' j) (fun j => D + y' j) :=
                hE_tail.congr
                  (fun j hj => (Ordinal.add_sub_cancel_of_le (hx_ge (j + s) (by omega) (by omega))).symm)
                  (fun j hj => (Ordinal.add_sub_cancel_of_le
                    ((hx_ge (j + s) (by omega) (by omega)).trans (hE.shape.le (j + s) (by omega)))).symm)
              exact (hiso _ _ _).mp hadd
            have hy'top : y' (n - s) < B := by simpa [y', Nat.sub_add_cancel hs_le] using hyn_sub
            have heq' := hB.eqBelowTop (n - s) x' y' hE_sub hy'top (i - s) (by omega)
            simpa [x', y', Nat.sub_add_cancel hsi] using heq'
          · have hE_tail : E (n - s + 1) (cons D (fun j => x (j + s))) (cons D (fun j => y (j + s))) :=
              E_raise_prefix_lt_of_cutSucc hH n x y hE s hs_le
                (fun j hj => ⟨hxy_eq j hj, hx_lt j hj⟩) hxs_gt
            let x' : ℕ → O := cons 0 (fun j => x (j + s) - D)
            let y' : ℕ → O := cons 0 (fun j => y (j + s) - D)
            have hE_sub : E (n - s + 1) x' y' := by
              have hadd : E (n - s + 1) (fun j => D + x' j) (fun j => D + y' j) :=
                hE_tail.congr
                  (fun j hj => by
                    cases j with
                    | zero => simp [cons, x']
                    | succ l =>
                      simp only [cons, x']
                      exact (Ordinal.add_sub_cancel_of_le (hx_ge (l + s) (by omega) (by omega))).symm)
                  (fun j hj => by
                    cases j with
                    | zero => simp [cons, y']
                    | succ l =>
                      simp only [cons, y']
                      exact (Ordinal.add_sub_cancel_of_le
                        ((hx_ge (l + s) (by omega) (by omega)).trans (hE.shape.le (l + s) (by omega)))).symm)
              exact (hiso _ _ _).mp hadd
            have hy'top : y' (n - s + 1) < B := by
              simpa [y', cons, Nat.sub_add_cancel hs_le] using hyn_sub
            have heq' := hB.eqBelowTop (n - s + 1) x' y' hE_sub hy'top (i - s + 1) (by omega)
            simpa [x', y', cons, Nat.sub_add_cancel hsi] using heq'
        rw [← Ordinal.add_sub_cancel_of_le hDxi, ← Ordinal.add_sub_cancel_of_le hDyi, hsub_eq]
  · -- Field 3: `lowerBelow`
    intro n x y hE hy r hr hfix q hqm hqB hqle
    rcases lt_or_ge (y n) D with hynD | hDyn
    · refine hH.lowerBelow n x y hE hynD r hr hfix q hqm (fun i hi => ?_) hqle
      have hxi : x i < D := (hfix i hi ▸ hE.shape.right i n (hi.trans_le hr) le_rfl).trans hynD
      exact (hqle i hi).trans_lt hxi
    · -- Check whether any `i < r` has `D ≤ q i`.
      by_cases hall_lt : ∀ i < r, q i < D
      · exact E_lower_prefix_of_cut hH (y n) n x y rfl hE r hr hfix q hqm hall_lt hqle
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
        -- Pass 1: lower indices `< t` to `q 0, …, q (t - 1) < D`.
        let x₁ : ℕ → O := replacePrefix x t q
        let y₁ : ℕ → O := replacePrefix y t q
        have hE₁ : E n x₁ y₁ :=
          E_lower_prefix_of_cut hH (y n) n x y rfl hE t (ht_lt_r.le.trans hr)
            (fun i hi => hfix i (hi.trans ht_lt_r))
            q (fun i j hij hjt => hqm i j hij (hjt.trans ht_lt_r))
            hq_lt_D (fun i hi => hqle i (hi.trans ht_lt_r))
        have hx₁_ge : ∀ i, t ≤ i → i ≤ n → D ≤ x₁ i := by
          intro i hti hin
          simp only [x₁, replacePrefix, if_neg (not_lt.mpr hti)]
          exact hDx_ge i hti hin
        have hy₁_eq : ∀ i, t ≤ i → y₁ i = y i := fun i hti => by
          simp [y₁, replacePrefix, if_neg (not_lt.mpr hti)]
        have hx₁_eq : ∀ i, t ≤ i → x₁ i = x i := fun i hti => by
          simp [x₁, replacePrefix, if_neg (not_lt.mpr hti)]
        have hpref₁ : ∀ i < t, x₁ i = y₁ i ∧ x₁ i < D := fun i hi => by
          simp [x₁, y₁, replacePrefix, hi, hq_lt_D i hi]
        -- Helper to conclude once we have the shifted lowered tail `E (n - t) u_hi v_hi`.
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
        -- Split on `t = 0` vs `0 < t`.
        rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
        · -- `t = 0`: every `x i, y i, q i ≥ D`.
          let x' : ℕ → O := fun j => x j - D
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
        · -- `0 < t`: split on `x t = D` vs `D < x t`.
          rcases (hDx_ge t le_rfl (ht_lt_r.le.trans hr)).eq_or_lt with hxt_eq | hxt_gt
          · -- `x t = D`: raise via `E_raise_prefix_eq_of_cut`.
            have hE_tail : E (n - t) (fun j => x₁ (j + t)) (fun j => y₁ (j + t)) :=
              E_raise_prefix_eq_of_cut hH (y₁ n) n x₁ y₁ rfl hE₁ t (ht_lt_r.le.trans hr)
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
          · -- `D < x t`: raise via `E_raise_prefix_lt_of_cutSucc`.
            have hE_tail : E (n - t + 1) (cons D (fun j => x₁ (j + t))) (cons D (fun j => y₁ (j + t))) :=
              E_raise_prefix_lt_of_cutSucc hH n x₁ y₁ hE₁ t (ht_lt_r.le.trans hr)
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
            -- Split on `q t = D` vs `D < q t`.
            rcases hDqt.eq_or_lt with hqt_eq | hqt_gt
            · -- `q t = D`: drop slot 1 (`x t - D`) via `E.restrict`, keeping slot 0 (`0 = q t - D`)!
              let φ : ℕ → ℕ := fun j => if j = 0 then 0 else j + 1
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
            · -- `D < q t`: lower `x'` on `< r - t + 1` to `cons 0 (q (· + t) - D)`, shift up, prepend+drop.
              let q' : ℕ → O := cons 0 (fun j => q (j + t) - D)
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

/-- **Finite-multiple closure of `CutLowerData`:**
`CutLowerData (H + 1) → ∀ n : ℕ, CutLowerData ((H + 1) * n)`. -/
theorem cutLowerData_mul_nat_of_succ {H : O} (hH : CutLowerData (H + 1)) :
    ∀ n : ℕ, CutLowerData ((H + 1) * (n : O))
  | 0 => by simpa using cutLowerData_zero
  | n + 1 => by
    have hmul : (H + 1) * ((n + 1 : ℕ) : O) = (H + 1) + (H + 1) * (n : O) := by
      have hcomm : (H + 1) * ((n + 1 : ℕ) : O) = (H + 1) * (n : O) + (H + 1) := by
        push_cast; rw [mul_add, mul_one]
      -- Use left-addition induction: `(H + 1) * (n + 1) = (H + 1) + (H + 1) * n` holds because
      -- `(H + 1) * n = (H + 1) + … + (H + 1)` (`n` times).
      clear hcomm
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
    exact cutLowerData_add_of_succ hH (cutLowerData_mul_nat_of_succ hH n)

/-- **`ω`-multiple closure of `CutLowerData`:**
`CutLowerData (H + 1) → CutLowerData ((H + 1) * ω)`. -/
theorem cutLowerData_mul_omega_of_succ {H : O} (hH : CutLowerData (H + 1)) :
    CutLowerData ((H + 1) * ω) := by
  have hsup : (⨆ n : ℕ, (H + 1) * (n : O)) = (H + 1) * ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun n => mul_le_mul_right (natCast_lt_omega0 n).le (H + 1))
    · rw [← Ordinal.iSup_natCast, mul_iSup]
  rw [← hsup]
  exact cutLowerData_iSup_nat (fun n => (H + 1) * (n : O))
    (fun m n hmn => mul_le_mul_right (Nat.cast_le.mpr hmn) (H + 1))
    (cutLowerData_mul_nat_of_succ hH)

end AdditiveCutClosure

/-! ### Section 3: Exact `< ε₀` Characterization `CutLowerData (H + 1) ↔ HardWallE H` -/

section BelowEps0Characterization

/-- `ε₀` is a limit ordinal (`Order.IsSuccLimit eps0`). -/
theorem isSuccLimit_eps0 : Order.IsSuccLimit eps0 := by
  rw [← omega_opow_eps0]
  exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    JointPinsZfcEps0Calibration.eps0_pos.ne'

/-- **Exact `< ε₀` sufficiency for `PinnedDownIn (H + 1)`:**
for every `H < ε₀`, `HardWallE H → PinnedDownIn (H + 1)`. -/
theorem pinnedDownIn_succ_of_hardWallE_lt_eps0 {H : O} (hH_lt : H < eps0)
    (hwall : HardWallE H) : PinnedDownIn (H + 1) := by
  classical
  have hH1_lt : H + 1 < eps0 := isSuccLimit_eps0.add_one_lt hH_lt
  intro α hα
  have hαH : α ≤ H := Order.le_of_lt_add_one hα
  have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < H + 1 := by
    intro s hs rn hrn
    by_contra! hge
    have hR1 : R1Calculator.PureR1.R1 s (H + 1) := by
      rw [← hrn]
      exact (R1Calculator.PureR1.endpoint_semantic rn (H + 1)).mpr
        ⟨hrn.symm ▸ (hs.trans hαH).trans le_self_add, hge⟩
    have hreach : Reach s (H + 1) := (reach_iff_pureR1_of_lt_eps0 hH1_lt).mpr hR1
    exact hwall s (hs.trans hαH) (H + 1) (lt_add_one H) hreach
  obtain ⟨U, hUc, hαU, hU⟩ := exists_isominimal_below hα hH1_lt hend
  have hUne : U.Nonempty := ⟨α, hαU⟩
  have hcard : 0 < U.card := Finset.card_pos.mpr hUne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, U.card = k + 1 := ⟨U.card - 1, by omega⟩
  let e : Fin (k + 1) ≃o U := U.orderIsoOfFin hk
  let vU : Fin (k + 1) → O := fun j => (e j).1
  have hvU_mono : StrictMono vU := fun i j hij => e.strictMono hij
  have hvU_mem : ∀ j, vU j ∈ U := fun j => (e j).2
  have hvU_lt : ∀ j, vU j < H + 1 := fun j => hUc _ (hvU_mem j)
  let iα : Fin (k + 1) := e.symm ⟨α, hαU⟩
  have hvU_iα : vU iα = α := by simp [vU, iα]
  let D : PosDemand (k + 1) := reachDemandOfTuple vU
  have hD0 : IsWidthZero D := reachDemandOfTuple_isWidthZero vU
  have hself : Realizes D vU := realizes_reachDemandOfTuple_self hvU_mono
  obtain ⟨v, hv⟩ := exists_pointwiseLeast_widthZero hD0 ⟨vU, hself⟩
  have hv_le_vU : ∀ j, v j ≤ vU j := hv.2 vU hself
  have hv_lt : ∀ j, v j < H + 1 := fun j => (hv_le_vU j).trans_lt (hvU_lt j)
  let h : O → O := fun x => if hx : x ∈ U then v (e.symm ⟨x, hx⟩) else 0
  have hh_eq : ∀ j, h (vU j) = v j := by
    intro j
    simp only [h, dif_pos (hvU_mem j)]
    congr 1
    exact e.symm_apply_apply j
  have hh_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y := by
    intro x hx y hy hxy
    have h1 : x = vU (e.symm ⟨x, hx⟩) := by simp [vU]
    have h2 : y = vU (e.symm ⟨y, hy⟩) := by simp [vU]
    rw [h1, h2, hh_eq, hh_eq]
    exact hv.1.1 (by simpa using hxy)
  have hh_keep : ∀ x ∈ U, ∀ y ∈ U,
      R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y) := by
    intro x hx y hy hxy
    let ix := e.symm ⟨x, hx⟩
    let iy := e.symm ⟨y, hy⟩
    have hx_eq : vU ix = x := by simp [vU, ix]
    have hy_eq : vU iy = y := by simp [vU, iy]
    have hR : Reach (vU ix) (vU iy) := by
      rw [hx_eq, hy_eq]
      exact (reach_iff_pureR1_of_lt_eps0 ((hUc y hy).trans hH1_lt)).mpr hxy
    have hRh : Reach (v ix) (v iy) :=
      ((realizes_reachDemandOfTuple_iff hvU_mono v).mp hv.1).2 ix iy hR
    rw [show h x = v ix from by rw [← hx_eq, hh_eq],
        show h y = v iy from by rw [← hy_eq, hh_eq]]
    exact (reach_iff_pureR1_of_lt_eps0 ((hv_lt iy).trans hH1_lt)).mp hRh
  have hα_le : α ≤ v iα := by
    have := hU h hh_mono hh_keep
    rw [← hvU_iα, hh_eq] at this
    exact hvU_iα ▸ this
  have hviα_eq : v iα = α := le_antisymm (hvU_iα ▸ hv_le_vU iα) hα_le
  refine ⟨k, D, iα, ⟨⟨v, hv.1, hviα_eq⟩, fun w hw => ?_⟩, v, hv.1, hviα_eq, hv_lt (Fin.last k)⟩
  rw [← hviα_eq]
  exact hv.2 w hw iα

/-- **Exact `< ε₀` characterization of `CutLowerData` at successor cuts (unconditional in ZFC):**
for every `H < ε₀`, `CutLowerData (H + 1) ↔ HardWallE H`. -/
theorem cutLowerData_succ_iff_hardWallE_of_lt_eps0 {H : O} (hH : H < eps0) :
    CutLowerData (H + 1) ↔ HardWallE H := by
  constructor
  · exact hardWallE_of_cutLowerData_succ
  · intro hwall
    exact cutLowerData_mono_of_pinnedDownIn (isSuccLimit_eps0.add_one_lt hH).le
      cutLowerData_eps0 (pinnedDownIn_succ_of_hardWallE_lt_eps0 hH hwall)

/-- **Every `HardWallE H < ε₀` induces a full `E`-shift isomorphism at `H + 1`:**
`H < ε₀ → HardWallE H → ShiftIsoE (H + 1)`. -/
theorem shiftIsoE_succ_of_hardWallE_lt_eps0 {H : O} (hH : H < eps0) (hwall : HardWallE H) :
    ShiftIsoE (H + 1) :=
  shiftIsoE_of_cutLowerData_succ ((cutLowerData_succ_iff_hardWallE_of_lt_eps0 hH).mpr hwall)

/-- **Every `LeastTop` below `ε₀` induces both `CutLowerData (t + 1)` and `ShiftIsoE (t + 1)`.** -/
theorem cutLowerData_succ_of_leastTop_lt_eps0 {k : ℕ} {D : PosDemand (k + 1)} {t : O}
    (ht_lt : t < eps0) (hlt : LeastTop D t) :
    CutLowerData (t + 1) ∧ ShiftIsoE (t + 1) := by
  classical
  have hwall : HardWallE t := by
    intro a ha c hc hreach
    obtain ⟨v, hv, hvtop⟩ := hlt.1
    let F : Finset O := Finset.univ.image v
    have hlow : ∀ p ∈ F, p < c := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact ((hv.1.monotone (Fin.le_last j)).trans_eq hvtop).trans_lt hc
    obtain ⟨f, rf⟩ := hreach.respond F hlow
    have hsub : ∀ j, v j ∈ F := fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)
    have hreal : Realizes D (f ∘ v) := hv.map hsub rf.mono rf.keep
    have hle : t ≤ f (v (Fin.last k)) := hlt.2 (f ∘ v) hreal
    have hlt_a : f (v (Fin.last k)) < a := rf.bound (v (Fin.last k)) (hsub (Fin.last k))
    exact not_lt_of_ge (ha.trans hle) hlt_a
  have hcut : CutLowerData (t + 1) :=
    (cutLowerData_succ_iff_hardWallE_of_lt_eps0 ht_lt).mpr hwall
  exact ⟨hcut, shiftIsoE_of_cutLowerData_succ hcut⟩

/-- **Cofinality of `CutLowerData (H + 1)` and `ShiftIsoE (H + 1)` below `ε₀` (unconditional in ZFC):**
for every `α < ε₀`, there exists `H` with `α ≤ H < ε₀` satisfying both `CutLowerData (H + 1)`
and `ShiftIsoE (H + 1)`. -/
theorem exists_cutLowerData_succ_between_lt_eps0 {α : O} (hα : α < eps0) :
    ∃ H : O, α ≤ H ∧ H < eps0 ∧ CutLowerData (H + 1) ∧ ShiftIsoE (H + 1) := by
  obtain ⟨k, D, v, i, _, hv, hvi, htop⟩ := exists_pointwiseLeast_coord_of_lt_eps0 hα
  have hlt : LeastTop D (v (Fin.last k)) :=
    ⟨⟨v, hv.1, rfl⟩, fun w hw => hv.2 w hw (Fin.last k)⟩
  obtain ⟨hcut, hiso⟩ := cutLowerData_succ_of_leastTop_lt_eps0 htop hlt
  exact ⟨v (Fin.last k), hvi ▸ hv.1.1.monotone (Fin.le_last i), htop, hcut, hiso⟩

end BelowEps0Characterization

/-! ### Section 4: General `CutLowerData`-Absorption and `ω`-Bootstrapping for `S_E`, `S_min`, and `C_E` -/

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

/-- **General `CutLowerData` left-shift closure of `Iio S_E`:**
if `CutLowerData (H + 1)` holds and `b < S_E`, then `(H + 1) + b < S_E`. -/
theorem add_lt_stageOne_of_cutLowerData_succ (hreg : OmegaRegular O) {H b : O}
    (hH : CutLowerData (H + 1)) (hb : b < (iterCore hreg 1).1) :
    (H + 1) + b < (iterCore hreg 1).1 := by
  classical
  set D : O := H + 1
  have hiso : ShiftIsoE D := shiftIsoE_of_cutLowerData_succ hH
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

/-- **General `CutLowerData`-absorption of `S_E` (`(iterCore hreg 1).1`):**
if `CutLowerData (H + 1)` holds, then `(H + 1) + S_E = S_E`. -/
theorem add_stageOne_eq_of_cutLowerData_succ (hreg : OmegaRegular O) {H : O}
    (hH : CutLowerData (H + 1)) :
    (H + 1) + (iterCore hreg 1).1 = (iterCore hreg 1).1 := by
  have hD_le : H + 1 ≤ (iterCore hreg 1).1 := cut_le_stageOne_of_pinnedDownIn hreg hH.pinnedDownIn
  apply le_antisymm _ le_add_self
  by_contra! hlt
  let b : O := (iterCore hreg 1).1 - (H + 1)
  have hDb : (H + 1) + b = (iterCore hreg 1).1 := Ordinal.add_sub_cancel_of_le hD_le
  have hb_lt : b < (iterCore hreg 1).1 := (add_lt_add_iff_left (H + 1)).mp (hDb.symm ▸ hlt)
  exact lt_irrefl _ (hDb ▸ add_lt_stageOne_of_cutLowerData_succ hreg hH hb_lt)

/-- **General `ω`-bootstrapping of `S_E` from any successor `CutLowerData`:**
`CutLowerData (H + 1) → (H + 1) * ω ≤ S_E`. -/
theorem mul_omega_le_stageOne_of_cutLowerData_succ (hreg : OmegaRegular O) {H : O}
    (hH : CutLowerData (H + 1)) :
    (H + 1) * ω ≤ (iterCore hreg 1).1 :=
  cut_le_stageOne_of_pinnedDownIn hreg (cutLowerData_mul_omega_of_succ hH).pinnedDownIn

/-- **General `CutLowerData` left-shift closure of `Iio S_min`:**
if `CutLowerData (H + 1)` holds and `b < S_min`, then `(H + 1) + b < S_min`. -/
theorem add_lt_coordMinBound_of_cutLowerData_succ (hreg : OmegaRegular O) {H b : O}
    (hH : CutLowerData (H + 1)) (hb : b < coordMinBound hreg) :
    (H + 1) + b < coordMinBound hreg := by
  classical
  set D : O := H + 1
  have hiso : ShiftIsoE D := shiftIsoE_of_cutLowerData_succ hH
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

/-- **General `CutLowerData`-absorption of `S_min` (`coordMinBound hreg`):**
if `CutLowerData (H + 1)` holds, then `(H + 1) + S_min = S_min`. -/
theorem add_coordMinBound_eq_of_cutLowerData_succ (hreg : OmegaRegular O) {H : O}
    (hH : CutLowerData (H + 1)) :
    (H + 1) + coordMinBound hreg = coordMinBound hreg := by
  have hD_le : H + 1 ≤ coordMinBound hreg :=
    (cut_le_stageOne_of_pinnedDownIn hreg hH.pinnedDownIn).trans (stageOne_le_coordMinBound hreg)
  apply le_antisymm _ le_add_self
  by_contra! hlt
  let b : O := coordMinBound hreg - (H + 1)
  have hDb : (H + 1) + b = coordMinBound hreg := Ordinal.add_sub_cancel_of_le hD_le
  have hb_lt : b < coordMinBound hreg := (add_lt_add_iff_left (H + 1)).mp (hDb.symm ▸ hlt)
  exact lt_irrefl _ (hDb ▸ add_lt_coordMinBound_of_cutLowerData_succ hreg hH hb_lt)

/-- **General `ω`-bootstrapping of `S_min` from any successor `CutLowerData`:**
`CutLowerData (H + 1) → (H + 1) * ω ≤ S_min`. -/
theorem mul_omega_le_coordMinBound_of_cutLowerData_succ (hreg : OmegaRegular O) {H : O}
    (hH : CutLowerData (H + 1)) :
    (H + 1) * ω ≤ coordMinBound hreg :=
  (mul_omega_le_stageOne_of_cutLowerData_succ hreg hH).trans (stageOne_le_coordMinBound hreg)

/-- **General `ShiftIsoE`-absorption of the least core point `C_E`:**
if `ShiftIsoE D` holds and `D ≤ c` where `c` is the least core point, then `D + c = c`. -/
theorem add_leastCore_eq_of_shiftIsoE {D c : O} (hiso : ShiftIsoE D)
    (hc : IsLeast {x : O | Core x} c) (hDc : D ≤ c) : D + c = c := by
  apply le_antisymm _ le_add_self
  have hcore_sub : Core (c - D) := by
    intro y hy
    have hlt : c < D + y := by
      rw [← Ordinal.add_sub_cancel_of_le hDc]
      exact add_lt_add_right hy D
    have h1 : Reach c (D + y) := hc.1 (D + y) hlt
    have h2 : Reach (D + (c - D)) (D + y) := by
      rwa [Ordinal.add_sub_cancel_of_le hDc]
    exact (hiso 0 (fun _ => c - D) (fun _ => y)).mp h2
  have hc_le : c ≤ c - D := hc.2 hcore_sub
  calc
    D + c ≤ D + (c - D) := add_le_add_right hc_le D
    _ = c := Ordinal.add_sub_cancel_of_le hDc

end StageAndCoreAbsorption

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1Checks

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks below `ε₀`:
- `endpoint ω = ω + 1`, `endpoint (ω²) = ω² + 2`, `endpoint (ω^ω) = ω^ω + ω + 1`,
  `endpoint (ω^(ω²)) = ω^(ω²) + ω² + 2`;
- non-wall counterexample at `ω^ω + 1`: `endpoint (ω^ω + 1) = ω^ω + 1`, yet
  `intervalCheck (ω^ω) (ω^ω + 2) = true` (confirming `ω^ω + 1` is NOT a `HardWallE`, hence
  `CutLowerData (ω^ω + 2)` fails by `hardWallE_of_cutLowerData_succ`). -/
theorem r1check_cut_walls_and_nonwall_below_eps0 :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    let oOmegaOmega := ONote.oadd oOmega 1 0
    let oOmegaOmegaPlus1 := ONote.oadd oOmega 1 oOne
    let oOmegaOmegaPlus2 := ONote.oadd oOmega 1 oTwo
    let oOmegaOmegaSq := ONote.oadd oOmegaSq 1 0
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaOmega = .oadd oOmega 1 (.oadd oOne 1 oOne) ∧
    endpoint oOmegaOmegaSq = .oadd oOmegaSq 1 (.oadd oTwo 1 oTwo) ∧
    endpoint oOmegaOmegaPlus1 = oOmegaOmegaPlus1 ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩ ⟨oOmegaOmegaPlus2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩
      ⟨.oadd oOmega 1 (.oadd oOne 1 oTwo), by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsCutClosureAlgebra

#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.hardWallE_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_zero
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_mono_of_pinnedDownIn
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_iSup
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_iSup_nat
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.E_raise_prefix_eq_of_cut
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.E_raise_prefix_lt_of_cutSucc
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.E_prepend_prefix
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.E_prepend_drop_head
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.shiftIsoE_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_add_of_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_mul_nat_of_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_mul_omega_of_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.pinnedDownIn_succ_of_hardWallE_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_succ_iff_hardWallE_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.shiftIsoE_succ_of_hardWallE_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.cutLowerData_succ_of_leastTop_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.exists_cutLowerData_succ_between_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.add_lt_stageOne_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.add_stageOne_eq_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.mul_omega_le_stageOne_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.add_lt_coordMinBound_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.add_coordMinBound_eq_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.mul_omega_le_coordMinBound_of_cutLowerData_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.add_leastCore_eq_of_shiftIsoE
#print axioms LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.r1check_cut_walls_and_nonwall_below_eps0
