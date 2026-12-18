import LogicUnity.CrossRepo.JointPinsOpusLowerCut
import LogicUnity.CrossRepo.JointPinsOpusRestart

/-!
# A lowering cut is a restart point

`relCut_of_lowerCut : LowerCut B → RelCut B`.  So the restart hypothesis `RelCut S_E`
(`JointPinsOpusRestart`) is implied by the pinning-plus-lowering hypothesis `LowerCut S_E`
(`JointPinsOpusLowerCut`), and it is the weaker of the two sufficient conditions for `S_E = C_E`.

Proof: respond to the row on `F` plus pinning witnesses of its points below `B`, keep the points
below `B` where they are, and keep the response above `B`.  Pinned points only go up under a
response, so order is kept; rows that reach `B` have their part below `B` fixed, and their images
get their prefix lowered back (`E_lower_prefix_of_lowerCut`).
-/

namespace LogicUnity.CrossRepo.JointPinsOpusLowerToRestart

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering
open LogicUnity.CrossRepo.JointPinsOpusLowerCut
open LogicUnity.CrossRepo.JointPinsOpusRestart

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem relCut_of_lowerCut {B : Ω} (hB : LowerCut B) : RelCut B := by
  intro n x y hE s hsn hlow hys
  classical
  have hyn : B ≤ y n := by
    rcases hsn.eq_or_lt with rfl | h
    · exact hys
    · exact hys.trans (hE.shape.right s n h le_rfl).le
  have hxn : B ≤ x n := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hE hyn
  have hfix : ∀ i < s, x i = y i := fun i hi =>
    eq_of_pinnedBelowIn hE (by omega) ((hB.pinnedDownIn (y i) (hlow i hi)).mono hyn)
  have hxs : B ≤ x s := by
    rcases hsn.eq_or_lt with rfl | h
    · exact hxn
    · by_contra hlt
      rw [not_le] at hlt
      exact lt_irrefl _ (lt_of_pinnedBelowIn hE h (hlt.trans_le hys)
        ((hB.pinnedDownIn (x s) hlt).mono hyn))
  refine ⟨hfix, fun w hw hwB => ?_⟩
  have hsn' : s + (n - s) = n := by omega
  have hX : ∀ j, j ≤ n - s → B ≤ x (s + j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hxs
    · exact hxs.trans (hE.shape.left s (s + j) (by omega) (by omega)).le
  have hY : ∀ j, j ≤ n - s → B ≤ y (s + j) := fun j hj =>
    (hX j hj).trans (hE.shape.le (s + j) (by omega))
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj
    rcases i with _ | i
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hwB.trans_le (hX j (by omega))
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hE.shape.left (s + i) (s + j) (by omega) (by omega)
  · intro i j hij hj
    rcases i with _ | i
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hwB.trans_le (hY j (by omega))
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hE.shape.right (s + i) (s + j) (by omega) (by omega)
  · intro i hi
    rcases i with _ | i
    · exact le_rfl
    · exact hE.shape.le (s + i) (by omega)
  · have hroof : cons w (fun j => y (s + j)) (n - s + 1) = y n := by
      show y (s + (n - s)) = y n
      rw [hsn']
    rw [hroof] at low
    let Flow := F.filter (· < B)
    have witness (p : {a // a ∈ Flow}) :
        ∃ (k : ℕ) (P : PosDemand (k + 1)) (i : Fin (k + 1)) (wv : Fin (k + 1) → Ω),
          LeastCoord P i p.1 ∧ JointPinsCoreLocation.Realizes P wv ∧ wv i = p.1 ∧
            wv (Fin.last k) < B := by
      obtain ⟨k, P, i, hlc, wv, hwv, hwvi, hwvt⟩ :=
        hB.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
      exact ⟨k, P, i, wv, hlc, hwv, hwvi, hwvt⟩
    choose kp Pp ip wp hlcp hRp heqp htopp using witness
    let Fplus : Finset Ω := F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (wp p))
    have hF_sub : F ⊆ Fplus := Finset.subset_union_left
    have hwp_sub (p : {a // a ∈ Flow}) (j : Fin (kp p + 1)) : wp p j ∈ Fplus :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hlowPlus : ∀ a ∈ Fplus, a < y n := by
      intro a ha
      rcases Finset.mem_union.mp ha with haF | haW
      · exact low a haF
      · obtain ⟨p, _, hap⟩ := Finset.mem_biUnion.mp haW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hap
        exact ((hRp p).1.monotone (Fin.le_last j)).trans_lt ((htopp p).trans_le hyn)
    obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
    have hle_below : ∀ a ∈ F, a < B → a ≤ f a := by
      intro a haF haB
      let p : {b // b ∈ Flow} := ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩⟩
      have hrealp : JointPinsCoreLocation.Realizes (Pp p) (f ∘ wp p) :=
        (hRp p).map (hwp_sub p) rf.mono rf.keep
      have := (hlcp p).2 (f ∘ wp p) hrealp
      simpa [Function.comp_apply, heqp p] using this
    let f' : Ω → Ω := fun a => if a < B then a else f a
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      dsimp only [f']
      split_ifs with haB hbB hbB
      · exact hab
      · exact (hle_below a ha haB).trans_lt (rf.mono a (hF_sub ha) b (hF_sub hb) hab)
      · exact absurd (hab.trans hbB) haB
      · exact rf.mono a (hF_sub ha) b (hF_sub hb) hab
    · intro a ha haw
      have haB : a < B := haw.trans hwB
      simp only [f', if_pos haB]
    · intro i hi hyF
      rcases i with _ | i
      · simp only [cons, f', if_pos hwB]
      · have hyi : B ≤ y (s + i) := hY i (by omega)
        change f' (y (s + i)) = x (s + i)
        simp only [f', if_neg (not_lt.mpr hyi)]
        exact rf.pin (s + i) (by omega) (hF_sub hyF)
    · intro a ha
      have hroofx : cons w (fun j => x (s + j)) (n - s + 1) = x n := by
        show x (s + (n - s)) = x n
        rw [hsn']
      rw [hroofx]
      dsimp only [f']
      split_ifs with haB
      · exact haB.trans_le hxn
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
          have him : i < m := by
            rcases (show i < m ∨ i = m by omega) with h | h
            · exact h
            · exact absurd (h ▸ hBum) (not_le.mpr (hu_lt i hi))
          rcases lt_or_ge (v i) B with hviB | hBvi
          · exact eq_of_pinnedBelowIn hEuv him ((hB.pinnedDownIn (v i) hviB).mono hBvm)
          · exact absurd (lt_of_pinnedBelowIn hEuv him ((hu_lt i hi).trans_le hBvi)
              ((hB.pinnedDownIn (u i) (hu_lt i hi)).mono hBvm)) (lt_irrefl (u i))
        have hstep := E_lower_prefix_of_lowerCut hB ((f ∘ v) m) m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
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

/-- At `S_E`: the pinning-plus-lowering hypothesis implies the restart hypothesis. -/
theorem relCut_stageOne_of_lowerCut (hreg : OmegaRegular Ω) (hB : LowerCut (iterCore hreg 1).1) :
    RelCut (iterCore hreg 1).1 :=
  relCut_of_lowerCut hB

end LogicUnity.CrossRepo.JointPinsOpusLowerToRestart

open LogicUnity.CrossRepo.JointPinsOpusLowerToRestart in
#print axioms relCut_of_lowerCut
