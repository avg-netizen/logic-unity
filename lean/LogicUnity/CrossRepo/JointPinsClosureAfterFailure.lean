import LogicUnity.CrossRepo.JointPinsClosureAfterException

/-!
# The first failure at each finite length has an exact final interval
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

structure AfterFailure (n : ℕ) (q d t δ : Ω) : Prop where
  stuck : QuietObstruction q d t δ
  prior : PriorPassages (AfterBound n) q d t δ
  failed : ¬Passable (AfterBound n) d t δ

theorem AfterFailure.exact (F : AfterFailure n q d t δ) (J : LeastObstructionBound δ) :
    ∃ a p b r u w s x y k, CappedEnd hreg q d a p t t δ b r u w w ∧
      Passage d a w t δ ∧ AfterBound (n+1) a w ∧ AfterBound n a k ∧
      Motion a s x y ∧ y ⋖ s ∧ IterSucc n s k ∧ k ⋖ u ∧ Age a s k ∧ PrefixLevel a k ∧
      ∃ z, b ≤ z ∧ z ≤ x ∧ AnyMotion (o) d z ∧ Age a z k ∧ ¬FiniteLayer z x := by
  have U := F.stuck
  have K := F.prior
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,u,w,v,D,rfl,R,T,A,_,Y⟩ := B.after_pass hreg U M J K F.failed
  unfold AfterBound at Y
  push Not at Y
  obtain ⟨s,x,y,k,P,i,j,Z,_⟩ := Y
  have H := D.base
  obtain ⟨e,f,g,L,z,W,G,⟨m,N⟩,O⟩ :=
    B.after_exception hreg U K M H.layer H.next ⟨_,H.motion⟩ H.low H.step P i j Z
  obtain rfl := le_antisymm A.le (((L.next g).next H.step).blocks A le_rfl)
  have J' : AfterBound n a k := by
    intro s' x' y' k' P' i' j' Z'
    obtain ⟨_,_,g',_⟩ :=
      B.after_exception hreg U K M H.layer H.next ⟨_,H.motion⟩ H.low H.step P' i' (j'.trans j) Z'
    exact g'.2 j' g.lt
  have Y' := G.trans_lt P.1
  have V := P.hi.le.trans Z.le
  have X := B.far_output hreg U K M N (O.le.trans (g.le.trans H.low)) P G
    (U.immediate hreg N) (age_part hreg O le_rfl Y'.le V)
  exact ⟨_,_,_,_,_,_,_,_,_,_,D,R,T,J',P,e,f,g,Z,L,z,W,G,⟨_,N⟩,O,X⟩

include hreg in
theorem AfterFailure.next (F : AfterFailure n q d t δ) (J : LeastObstructionBound δ) :
    Passable (AfterBound (n+1)) d t δ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,R,T,_⟩ := F.exact hreg J
  exact ⟨_,_,R,.inr T⟩

theorem Passable.weaken (F : Passable (AfterBound m) d t δ) (g : m ≤ n) :
    Passable (AfterBound n) d t δ := by
  obtain ⟨a,r,R,T⟩ := F
  exact ⟨_,_,R,T.imp_right (fun D => D.weaken g)⟩

include hreg in
theorem AfterFailure.less (F : AfterFailure n q d t δ) (J : LeastObstructionBound δ)
    (G : AfterFailure m q b t δ) (h : n < m) : d < b := by
  have H : ¬Passable (AfterBound n) b t δ := fun W => G.failed (W.weaken h.le)
  rcases lt_trichotomy d b with l|l|l
  · exact l
  · subst b
    exact (G.failed ((F.next hreg J).weaken h)).elim
  obtain ⟨_,_,_,R,T,_⟩ := F.prior _ G.stuck.limit.1.le l (G.stuck.limit.reach hreg G.stuck.lt.le).2
  exact (H ⟨_,_,R,T⟩).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterFailure.exact
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterFailure.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Passable.weaken
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterFailure.less
