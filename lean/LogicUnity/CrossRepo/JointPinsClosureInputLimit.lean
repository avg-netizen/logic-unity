import LogicUnity.CrossRepo.JointPinsClosureEdgePassage

/-!
# The first cut with no last earlier input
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

def LastAt (b c : Ω) :=
  ∀ w k, b < w → w < c → DirectPin b w k →
    ∃ r l, b < r ∧ r < c ∧ DirectPin b r l ∧
      ∀ u a, b < u → u < c → DirectPin b u a → u ≤ r

structure InputLimit (b j : Ω) : Prop where
  lt : b < j
  near : ∀ x < j, ∃ v k, x < v ∧ v < j ∧ b < v ∧ DirectPin b v k

/-- We allow the current cut itself to be a limit of strict inputs. -/
def PinInitial (z d j : Ω) :=
  ∀ b < j, AnyMotion z d b → ∀ c < j, LastAt b c

def PinClosed (z d j : Ω) :=
  ∀ b < j, AnyMotion z d b → ∀ c ≤ j, LastAt b c

theorem PinInitial.lower (N : PinInitial z' d j) (K : v < j) :
    PinClosed z' d v :=
  fun _ h M _ b => N _ (h.trans K) M _ (b.trans_lt K)

theorem PinClosed.initial (N : PinClosed z' d j) : PinInitial z' d j :=
  fun _ h M _ b => N _ h M _ b.le

theorem InputLimit.no_step (T : InputLimit b j) : ¬Step j := by
  rintro ⟨r,W⟩
  obtain ⟨_,_,s,h,_⟩ := T.near _ W.lt
  exact W.2 s h

theorem InputLimit.no_last (T : InputLimit b j) : ¬LastAt b j := by
  intro H
  obtain ⟨v,k,s,h,_,Y⟩ := T.near _ T.lt
  obtain ⟨r,_,_,l,_,Z⟩ := H _ _ s h Y
  obtain ⟨u,a,A,B,g,R⟩ := T.near _ l
  exact A.not_ge (Z _ _ g B R)

theorem InputLimit.reach (T : InputLimit b j) : Reach b j := by
  apply reach_right_limit T.lt
  · intro r h
    obtain ⟨u,_,s,k,_⟩ := T.near _ h
    exact ⟨u,s,k⟩
  intro v g h
  obtain ⟨u,_,s,_,_,Y⟩ := T.near _ h
  exact Y.reach.lower g s.le

theorem input_limit_of_no_last (N : ¬LastAt b c) : ∃ j ≤ c, InputLimit b j := by
  classical
  let S' := {x | ∀ w k, b < w → w < c → DirectPin b w k → w < x}
  have C₁ : c ∈ S' := fun _ _ _ h _ => h
  obtain ⟨j,H,M⟩ := (@wellFounded_lt Ω _ _).has_min S' ⟨c,C₁⟩
  have B := le_of_not_gt (M c C₁)
  unfold LastAt at N
  push Not at N
  obtain ⟨w,k,g,v,Y,F⟩ := N
  refine ⟨_,B,g.trans (H _ _ g v Y),?_⟩
  intro x a
  have L : ¬∀ u l, b < u → u < c → DirectPin b u l → u < x := fun r => M x r a
  push Not at L
  obtain ⟨u,l,h,r,T,X⟩ := L
  obtain ⟨q,p,A,K,Z,U⟩ := F _ _ h r T
  exact ⟨q,p,X.trans_lt U,H _ _ A K Z,A,Z⟩

theorem PinInitial.last_succ (N : PinInitial z' d j) (Y : AnyMotion z' d b)
    (K : v ⋖ c) (B : c ≤ j) : LastAt b c := by
  by_contra Z
  obtain ⟨u,r,P⟩ := input_limit_of_no_last Z
  have h := r.lt_of_ne fun e => P.no_step ⟨_,e.symm ▸ K⟩
  have g := h.trans_le B
  exact P.no_last (N _ (P.lt.trans g) Y _ g)

theorem LastAt.bound (N : LastAt b j) (P : b < u) (K : u < j) (T : DirectPin b u k) :
    ∃ r, u ≤ r ∧ r < j ∧ ∀ v a, r < v → v < j → b < v → ¬DirectPin b v a := by
  obtain ⟨r,_,_,h,_,Y⟩ := N _ _ P K T
  exact ⟨r,Y _ _ P K T,h,fun _ _ s g l R => s.not_ge (Y _ _ l g R)⟩

#print axioms InputLimit.reach
#print axioms input_limit_of_no_last
#print axioms PinInitial.last_succ

end LogicUnity.CrossRepo.JointPinsClosure
