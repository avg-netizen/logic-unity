import LogicUnity.CrossRepo.JointPinsClosureLevelFailure

/-!
# An anchored motion in the age of a moving input marks that input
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

variable {j k l : Ω}

theorem ProperBand.mark_mover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (D : Motion (o) w d u) (h : u ≤ c)
    (N : Motion a l j k) (g : u ≤ j) (W : w ≤ k) (A : Age a u k) :
    Marked (Response 2 (triple a j l) (triple a k l) E E) l u u := by
  classical
  let T : Finset Ω := {o,d,a,u,w,k}
  have V := (g.trans_lt N.1).trans N.hi
  refine ⟨T,?_,?_⟩
  · intro z m
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [M.lo.trans (D.1.trans V),D.1.trans V,A.lo.trans V,V,W.trans_lt N.hi,N.hi]
  intro F f R I
  have O : o ∈ F := I (by simp [T])
  have D' : d ∈ F := I (by simp [T])
  have X : a ∈ F := I (by simp [T])
  have Y : u ∈ F := I (by simp [T])
  have Z : w ∈ F := I (by simp [T])
  have J : k ∈ F := I (by simp [T])
  have Q : PosCopy l a F f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have L := D.map Q O D' Y Z
  rw [Q.fix _ O (M.lo.trans M.1),Q.fix _ D' M.1] at L
  have G := A.map Q X Y J
  have fa : f a = a := R.pin 0 (by decide) X
  have fk : f k = j := R.pin 1 (by decide) J
  rw [fa,fk] at G
  exact le_of_not_gt fun y => B.separate hreg U K M ⟨_,D⟩ h ⟨_,L⟩ y
    (age_part hreg G le_rfl y.le g)

theorem ProperBand.far_output (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (D : Motion (o) w d u) (h : u ≤ c)
    (N : Motion a l j k) (g : u ≤ j) (W : u ⋖ w) (A : Age a u k) :
    ¬FiniteLayer u j := by
  have T := B.mark_mover hreg U K M D h N g (le_of_not_gt (W.2 (g.trans_lt N.1))) A
  exact fun X => N.1.ne (marked_finite N.2 T (i := 1) (by decide) X)

theorem age_predecessor (g : a < u) (h : u ⋖ w) (A : Age a w v) (k : w < v) :
    Age a u v := by
  have P : ¬PrefixLevel a u := fun L => k.not_ge ((L.next h).blocks A le_rfl)
  exact E.comp ((prefix_level_iff g h).not.mp P |> of_not_not) A

theorem CappedBand.exception_far (D : CappedBand hreg q d a p c t δ b r u w)
    (K : PriorPassages LevelActions q d t δ) (A : Age a w v)
    (N : Motion a l j k) (g : w < l) (W : k ⋖ l) (m : l ≤ v) :
    u < j ∧ ¬FiniteLayer u j ∧ Age a u v := by
  have H := age_predecessor (D.start hreg) D.step A (g.trans_le m)
  have V := D.step.lt.trans_le (W.le_of_lt g)
  have y := le_of_not_gt fun z => D.band.level_no_age hreg D.stuck K D.first D.layer
    D.next ⟨_,D.motion⟩ D.low z (age_part hreg (age_motion N) le_rfl z.le V.le)
  have B := D.band.far_output hreg D.stuck K D.first D.motion D.low N y D.step
    (age_part hreg H le_rfl V.le (N.hi.le.trans m))
  exact ⟨y.lt_of_ne (fun e => B (e ▸ FiniteLayer.base _)),B,H⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.mark_mover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.far_output
#print axioms LogicUnity.CrossRepo.JointPinsClosure.age_predecessor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.exception_far
