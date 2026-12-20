import LogicUnity.CrossRepo.JointPinsClosureSecondCluster

/-!
# Exact moving inputs on the entire interval before the second limit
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
variable (D : SecondCluster hreg q d a p c t δ b r u w v j)
include D

theorem SecondCluster.lift_step (g : u ≤ k) (H : k ⋖ l) (s : l ≤ j)
    (N : ¬AnyMotion (o) d k) : LiftableRoof u l := by
  have K := H.lt.trans_le s
  have p := g.lt_of_ne fun e => N ⟨_,e ▸ D.motion⟩
  have G : Step k := by
    by_contra h
    exact N ((D.earlier hreg g K).2.2 p h)
  refine D.lift_guarded hreg (g.trans_lt H.lt) (s.trans D.within) ?_
    (fun _ a b _ => .inl ((D.earlier hreg a.le (b.trans_le s)).2.1 a)) ?_ ?_
  · intro z h M
    exact ⟨k,(H.le_of_lt h).lt_of_ne fun e => N (e ▸ M),H.lt⟩
  · intro z h m
    rcases (H.le_of_lt m).eq_or_lt with e|e
    · subst z
      obtain ⟨x,W⟩ := G
      exact (D.earlier hreg (W.le_of_lt p) (W.lt.trans K)).1.step_below W H.lt
    exact (D.earlier hreg h (m.trans_le s)).1.below e H.lt
  intro z h m R
  rcases (H.le_of_lt m).eq_or_lt with e|e
  · subst z
    exact no_step_of_reach R m G
  exact (D.earlier hreg h.le (m.trans_le s)).2.1 h e H.lt R

theorem SecondCluster.toggle (g : u ≤ k) (H : k ⋖ l) (s : l ≤ j) :
    AnyMotion (o) d l ↔ ¬AnyMotion (o) d k := by
  constructor
  · rintro ⟨_,M⟩ ⟨_,N⟩
    exact N.1.ne (D.stuck.quiet_at hreg M (s.trans (D.within.trans (D.upper hreg)))
      _ _ _ (N.trim H).2 rfl 1 (by decide) D.stuck.limit.1.le)
  intro N
  obtain ⟨_,M⟩ := D.moving hreg
  have T := D.lift_step hreg g H s N
  exact (T.terminal (D.reached hreg) s).pull_motion hreg s M (D.motion.1.trans T.lt)

theorem SecondCluster.offset (g : u ≤ k) (A : AnyMotion (o) d k)
    (E : IterSucc n k l) (s : l ≤ j) : AnyMotion (o) d l ↔ Even n := by
  induction n generalizing l with
  | zero =>
    obtain rfl := iterSucc_zero.mp E
    exact iff_of_true A Even.zero
  | succ n ih =>
    obtain ⟨x,h,p⟩ := E
    rw [D.toggle hreg (g.trans (iterSucc_le h)) p s,ih h (p.le.trans s),Nat.even_add_one]

theorem SecondCluster.exact_motion (g : u ≤ k) (s : k < j) :
    AnyMotion (o) d k ↔ ∃ x n, u ≤ x ∧ ¬Step x ∧ IterSucc n x k ∧ Even n := by
  have L (x) (p : u ≤ x) (z : x < j) (N : ¬Step x) : AnyMotion (o) d x := by
    rcases p.eq_or_lt with rfl|p
    · exact ⟨_,D.motion⟩
    exact (D.earlier hreg p.le z).2.2 p N
  refine ⟨?_,?_⟩
  · have H : ∃ x n, u ≤ x ∧ ¬Step x ∧ IterSucc n x k := by
      clear L s
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        by_cases K : Step k
        · obtain ⟨z,T⟩ := K
          have p := g.lt_of_ne fun e => D.limit (e.symm ▸ (show Step k from ⟨z,T⟩))
          obtain ⟨_,n,h,i,R⟩ := ih _ T.lt (T.le_of_lt p)
          exact ⟨_,n+1,h,i,z,R,T⟩
        exact ⟨_,0,g,K,iterSucc_zero.mpr rfl⟩
    obtain ⟨x,n,p,N,R⟩ := H
    exact fun M => ⟨_,_,p,N,R,(D.offset hreg p (L _ p ((iterSucc_le R).trans_lt s) N) R s.le).mp M⟩
  rintro ⟨x,n,p,N,R,E⟩
  exact (D.offset hreg p (L _ p ((iterSucc_le R).trans_lt s) N) R s.le).mpr E

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.lift_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.toggle
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.offset
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.exact_motion
