import LogicUnity.CrossRepo.JointPinsClosureInputTest
import LogicUnity.CrossRepo.DotJointPinsReachLimitPivot

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCommonInput
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d a x : Ω}

include hreg in
/-- Cofinal input families have a common cofinal non-step refinement
for every finite family of origins. A later origin's pin absorbs all
earlier routes once a finite set of pivot inputs is passed. -/
theorem simultaneous_limit_inputs (S : Finset Ω) (Ne : S.Nonempty)
    (Origin : ∀ b ∈ S, d < b ∧ LimitInputs b a) (X : x < a) :
    ∃ u k, x < u ∧ u < a ∧ ¬Step u ∧ u ⋖ k ∧
      ∀ b ∈ S, PinnedFrom d b u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let b := S.max' Ne
  have bS : b ∈ S := S.max'_mem Ne
  have L := (Origin _ bS).2
  have E (c) (m : c ∈ S) : ∃ v, b < v ∧ v < a ∧ PinnedFrom d c v := by
    obtain ⟨v,k,bv,va,cv,P⟩ := (Origin _ m).2.limit.near _ L.lt
    exact ⟨v,bv,va,(Origin _ m).1,cv,k,P⟩
  let V (c : Ω) := if h : c ∈ S then (E c h).choose else b
  have VS (c) (h : c ∈ S) : b < V c ∧ V c < a ∧ PinnedFrom d c (V c) := by
    simpa only [V,dif_pos h] using (E c h).choose_spec
  let Test := insert x (S.image V)
  have N : Test.Nonempty := Finset.insert_nonempty _ _
  have A : Test.max' N < a := (Finset.mem_insert.mp (Test.max'_mem N)).elim
    (fun e => e.trans_lt X)
    (fun m => (Finset.mem_image.mp m).elim (fun c ⟨mc,E⟩ => E ▸ (VS c mc).2.1))
  obtain ⟨u,k,H,Ua,Bu,U,Pin⟩ := L.near _ A
  obtain ⟨h,Kh⟩ := exists_covBy_of_noMaxOrder u
  have P₁ : PinnedFrom d b u := ⟨(Origin _ bS).1,Bu,_,Pin⟩
  refine ⟨u,h,(Test.le_max' _ (Finset.mem_insert_self _ _)).trans_lt H,Ua,U,Kh,?_⟩
  intro c m
  have S₁ := VS c m
  have Vu := (Test.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem V m))).trans_lt H
  exact source_tail hreg S₁.2.2 P₁ S₁.1 Vu.le (S.le_max' _ m)

#print axioms simultaneous_limit_inputs
end LogicUnity.CrossRepo.DotJointPinsReachLimitCommonInput
