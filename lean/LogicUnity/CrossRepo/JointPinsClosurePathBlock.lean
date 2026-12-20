import LogicUnity.CrossRepo.JointPinsClosurePathMark

/-!
# Arbitrary chains of starts split into maximal intervals of motions
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

theorem Region.rigid_input (T : Region q t δ) : InputRigid (o) q := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro a b M
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder q
  have h := (le_of_not_gt (w.2 T.lt)).trans_lt T.bound
  obtain ⟨f,V,K⟩ := T.fixed _ _ _ (M.trim w).2 h 1 (by decide) le_rfl T.lt.le
    {q} (by change ∀ z ∈ ({q} : Finset Ω), z < p; simpa using w.lt)
  exact M.1.ne ((V.pin 1 (by decide) (Finset.mem_singleton_self q)).symm.trans
    (K q (Finset.mem_singleton_self q) le_rfl))

theorem greatest_path_rigid (T : Reach q t) (I : PathRigid (o) q) (l : q ≤ a) (k : a ≤ t) :
    ∃ b, q ≤ b ∧ IsGreatest {z | z ≤ a ∧ Reach z t ∧ PathRigid (o) z} b := by
  let B := {b | ∀ z, z ≤ a → Reach z t → PathRigid (o) z → z ≤ b}
  have top : a ∈ B := fun _ h _ _ => h
  obtain ⟨b,H,J⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨a,top⟩
  have s := le_of_not_gt (J _ top)
  have g := H _ l T I
  have U (r) (h : r < b) : ∃ z, r < z ∧ z ≤ b ∧ Reach z t ∧ PathRigid (o) z := by
    have m : ¬∀ z, z ≤ a → Reach z t → PathRigid (o) z → z ≤ r := fun e => J _ e h
    push Not at m
    obtain ⟨z,u,v,Y,w⟩ := m
    exact ⟨z,w,H _ u v Y,v,Y⟩
  refine ⟨b,g,⟨s,?_,?_⟩,fun _ m => H _ m.1 m.2.1 m.2.2⟩
  · rcases g.eq_or_lt with rfl|g
    · exact T
    refine reach_of_ages hreg ((botElem_le hreg _).trans_lt g) (s.trans k) ?_
    intro r h
    obtain ⟨z,w,u,v,_⟩ := U _ h
    exact JointPinsLaneThresholds.E1_of_reach w u (s.trans k) v
  apply path_rigid_limit hreg
  intro r h
  obtain ⟨z,w,u,v,L⟩ := U _ h
  exact ⟨z,w,v.lower u (s.trans k),L⟩

/-- One part of the ordered set of starts reaching t. Every start
strictly after d through a moves to d, and a is the last such start. -/
structure PathBlock (z d a t : Ω) : Prop where
  root : PathRigid z d
  start : Reach d t
  last : MovingMaximum z d a t

theorem path_block_at (T : Reach q t) (I : PathRigid (o) q) (nz : o < q)
    (g : q ≤ j) (R : Reach j t) :
    ∃ d a, q ≤ d ∧ PathBlock (o) d a t ∧ d ≤ j ∧ j ≤ a := by
  obtain ⟨d,G,⟨h,P,Y⟩,D⟩ := greatest_path_rigid hreg T I g (reach_le R)
  obtain ⟨a,M⟩ := moving_maximum hreg (nz.trans_le G) P
  refine ⟨_,_,G,⟨Y,P,M⟩,h,?_⟩
  rcases h.eq_or_lt with rfl|h
  · exact M.lower
  apply M.greatest _ R
  by_contra N
  obtain ⟨w,s,V,B,_⟩ := first_path_rigid hreg Y (P.lower h.le (reach_le R)) h N
  exact s.not_ge (D (show w ∈ {z | z ≤ j ∧ Reach z t ∧ PathRigid (o) z}
    from ⟨reach_le V,reach_trans V R,B⟩))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.rigid_input
#print axioms LogicUnity.CrossRepo.JointPinsClosure.greatest_path_rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.path_block_at
