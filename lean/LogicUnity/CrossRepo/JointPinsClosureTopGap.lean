import LogicUnity.CrossRepo.JointPinsClosureTopPassage

/-!
# An exact three-start configuration and a further region in any strict gap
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

open JointPinsClosureOverlapWide

theorem top_root_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w j k, δ ≤ S ∧ LeastObstructionBound δ ∧
      PriorWideDoubles q d t δ ∧ ¬WideDoubled d t δ ∧
      TopRoot hreg q d a p t δ b r u w j k ∧
      d < a ∧ a < u ∧ u < j ∧ j ⋖ k ∧ k < t ∧
      Reach a t ∧ Reach u t ∧ Reach j t ∧
      (∀ z, d < z → z < j → Reach z t → z = a ∨ z = u) ∧
      (∀ z < u, ¬Age a z u) ∧ (∀ z < j, ¬Age u z j) ∧
      WideDoublePassage a j k t δ ∧ Passage u j k t δ ∧
      ∃ y, RestartChild j k y t t δ ∧ Region y t δ ∧ j < y ∧ y < t := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,i,g,l,m⟩ := X.witness
  obtain ⟨d,U,z,K,N⟩ := first_unwide hreg V.minimal V.base e s v i g l m
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨_,b,r,u,w,j,k,D⟩ := B.forced_top hreg U M J K N
  have A := (D.start hreg).trans D.roof.lt
  have L := D.room.trans (s.trans_le (e.shape.le _ le_rfl))
  have f := le_of_not_gt fun f =>
    l.ne (D.quiet_low hreg e L v i z.le (f.trans A))
  obtain ⟨y,W,T,Y⟩ := (D.next_double hreg).advance hreg U.minimal e s v i f l m
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,J,K,N,D,M.1,D.start hreg,D.roof.lt,D.last_step hreg,
    D.room,D.band.top.1,D.reach hreg,D.covers,fun _ => D.starts hreg,
    fun _ => D.no_age hreg,fun _ => D.clear_last hreg,D.next_double hreg,
    D.passage hreg,_,W,T,W.low,Y.trans (l.trans_le m)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.top_root_in_gap
