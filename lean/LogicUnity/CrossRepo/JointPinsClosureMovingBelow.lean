import LogicUnity.CrossRepo.JointPinsClosureMovingReflection

/-!
# Earlier moving inputs form a closed set under the local hypotheses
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

variable (D : MovingCut hreg q d a p c t δ b r u w)
include D

theorem MovingCut.cofinal_input (g : b ≤ j) (k : j ≤ u)
    (Z : ∀ z < j, ∃ x, z < x ∧ x < j ∧ AnyMotion (o) d x) : AnyMotion (o) d j := by
  rcases g.eq_or_lt with E|E
  · exact ⟨_,E ▸ D.next⟩
  obtain ⟨x,h,l,_⟩ := Z _ E
  have H := (le_of_not_gt ((D.stuck.immediate hreg D.next).2 h)).trans_lt l
  have A := D.band.closed_quiet hreg D.stuck D.prior D.first D.layer D.next
    (D.actions.lower k).stop (fun _ _ _ M s =>
      (D.immediate hreg M (M.1.trans (s.trans_le k))).2) H (k.trans D.low)
    (fun _ m => by obtain ⟨_,s,t,_⟩ := Z _ m; exact ⟨_,s,t⟩)
  have V := (k.trans D.low).trans D.band.high
  have Y := D.stuck.limit.flat V D.stuck.base.bound A
  have e := D.next.1.trans E
  exact Y.motion hreg ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
    e.le V) D.first.lo le_rfl e Z

theorem MovingCut.greatest_before (g : b ≤ j) (k : j ≤ u) :
    ∃ m, b ≤ m ∧ m ≤ j ∧ AnyMotion (o) d m ∧
      ∀ z, AnyMotion (o) d z → z ≤ j → z ≤ m := by
  classical
  let A := {x | ∀ z, AnyMotion (o) d z → z ≤ j → z ≤ x}
  have Y : j ∈ A := fun _ _ h => h
  obtain ⟨m,J,H⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,Y⟩
  have l := J _ ⟨_,D.next⟩ g
  have h := le_of_not_gt (H _ Y)
  refine ⟨_,l,h,?_,J⟩
  by_contra T
  refine T (D.cofinal_input hreg l (h.trans k) ?_)
  intro z t
  have Q : ¬∀ r, AnyMotion (o) d r → r ≤ j → r ≤ z := fun B => H _ B t
  push Not at Q
  obtain ⟨w,W,b,f⟩ := Q
  exact ⟨_,f,(J _ W b).lt_of_ne (fun e => T (e ▸ W)),W⟩

theorem MovingCut.next_input (M : AnyMotion (o) d j)
    (g : r < l) (h : l ≤ j) (k : j ≤ u) (E : s' ⋖ l)
    (T : PrefixLevel a s') (N : ¬AnyMotion (o) d s') : AnyMotion (o) d l := by
  have z := E.lt.trans_le (h.trans k)
  have V := D.band.short_liftable hreg D.stuck D.prior D.first D.layer D.next
    (D.actions.lower z.le).stop (h.trans (k.trans D.low)) g (D.no_over hreg z T) E T N
  have A := V.terminal (Reach.lower D.band.top.1 (V.lt.le.trans h) (k.trans D.low)) h
  obtain ⟨_,Q⟩ := M
  exact A.pull_motion hreg h Q (D.first.1.trans V.lt)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.cofinal_input
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.greatest_before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.next_input
