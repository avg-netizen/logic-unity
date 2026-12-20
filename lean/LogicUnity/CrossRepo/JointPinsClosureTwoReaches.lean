import LogicUnity.CrossRepo.JointPinsClosureInfiniteExact

/-!
# A displaced lower start needs two consecutive strict reaches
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

/-- The start of two consecutive strict reaches. -/
def TwoReaches (j : Ω) :=
  ∃ k l, j < k ∧ k < l ∧ Reach j k ∧ Reach k l

theorem TwoReaches.limit (H : TwoReaches j) : ¬Step j :=
  let ⟨_,_,g,_,R,_⟩ := H
  no_step_of_reach R g

theorem TwoReaches.infinite (H : TwoReaches j) : ∀ n, ReachSpan n j := by
  by_contra N
  obtain ⟨k,l,g,h,R,T⟩ := H
  obtain ⟨_,_,F,G⟩ := finite_reach_of_gap N
  exact ((show FiniteLayer j _ from ⟨_,F⟩).lower g.le (G.2 R)).no_reach g h T

theorem two_reaches_of_copy {c : Ω} (P : PosCopy l c F f)
    (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (g : d < a) (h : a < u)
    (R : Reach d u) (T : Reach a u) : TwoReaches (f d) :=
  ⟨_,_,P.mono _ X _ A g,P.mono _ A _ U h,
    P.keep _ _ _ (R.lower g.le h.le) (fun _ _ => ⟨X,A⟩),
    P.keep _ _ _ T (fun _ _ => ⟨A,U⟩)⟩

theorem ShieldedWindow.past_double (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (H : ∀ z, u < z → z < k → TwoReaches z → AnyMotion (o) d z)
    (P : PosCopy l d F f) (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (W : w ∈ F)
    (m : f u ≤ v) (z : u ≤ f d) : k ≤ f d := by
  have g := (D.skips hreg P O X A U W m z).1
  have R := (D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.motion.1.le
    (D.low.trans D.band.high)
  have T := Reach.lower D.band.top.1 (D.start hreg).le D.low
  exact le_of_not_gt fun p => D.skip_mover hreg P O X A U W m z
    (H _ g p (two_reaches_of_copy P X A U D.first.1 (D.start hreg) R T))

theorem ShieldedWindow.double_exit (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (g : u < j) (M : Motion (o) k d j)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j)
    (K : k ≤ l) (V : l ≤ v) (H : PrefixLevel u l)
    (B : ∀ z, u ≤ z → z < l → BlockThrough d u z l)
    (Z : ∀ z, u < z → z < l → TwoReaches z → AnyMotion (o) d z) :
    ShieldedExit hreg q d a p c t δ b r u w v j l k := by
  have U := M.hi.le.trans (K.trans V)
  have t := U.trans D.inside
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) g t
      ((D.reach hreg).lower g.le U))
    (D.start hreg) g.le t M.hi.le
  refine D.exit_from_blocks g.le M U (fun A => J _ A) H (fun h => B _ h) ?_
    (fun P O X A _ => D.past_double hreg Z P O X A) K (.inr V)
  intro z _
  obtain ⟨A,L,T⟩ := Q
  exact ⟨A,fun _ m => (L _ m).trans K,fun _ I _ _ P m =>
    T _ I _ _ P (m.trans (min_le_right _ _))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoReaches.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoReaches.infinite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.two_reaches_of_copy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.past_double
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.double_exit
