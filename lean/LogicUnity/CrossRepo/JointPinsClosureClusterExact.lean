import LogicUnity.CrossRepo.JointPinsClosureWindowFinite
import LogicUnity.CrossRepo.JointPinsClosureWindowCluster

/-!
# The first accumulation occurs after exactly omega steps, with alternate moving inputs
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
variable (D : FirstCluster hreg q d a p c t δ b r u w v j)
include D

theorem FirstCluster.toggle (F : FiniteLayer u k) (H : k ⋖ l) (B : l ≤ j) :
    AnyMotion (o) d l ↔ ¬AnyMotion (o) d k := by
  constructor
  · rintro ⟨_,M⟩ ⟨_,N⟩
    exact N.1.ne (D.stuck.quiet_at hreg M (B.trans (D.within.trans (D.upper hreg)))
      _ _ _ (N.trim H).2 rfl 1 (by decide) D.stuck.limit.1.le)
  intro N
  obtain ⟨_,M⟩ := D.moving hreg
  have T := D.lift_finite hreg F H (B.trans D.within) N
  exact (T.terminal (D.reached hreg) B).pull_motion hreg B M (D.motion.1.trans T.lt)

theorem FirstCluster.omega : LayerEnd u j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have G := D.lt hreg
  have H : ¬NearLayer u j := by
    intro P
    obtain ⟨n,E⟩ := P.resolve_left G.not_gt
    cases n with
    | zero => exact G.ne (iterSucc_zero.mp E)
    | succ n =>
      obtain ⟨_,_,Q⟩ := E
      obtain ⟨_,h,l⟩ := D.boundary hreg Q.lt
      exact Q.2 h l
  obtain ⟨s,k,T⟩ := layer_end H
  rcases k.eq_or_lt with rfl|m
  · exact T
  apply False.elim (D.first_acc _ m ?_)
  refine ⟨T.lt,?_⟩
  intro z h
  obtain ⟨x,l,p⟩ := T.limit hreg (max_lt T.lt h)
  obtain ⟨a,b⟩ := max_lt_iff.mp l
  by_cases U : AnyMotion (o) d x
  · exact ⟨_,b,p,U⟩
  obtain ⟨y,w⟩ := exists_covBy_of_noMaxOrder x
  obtain ⟨_,g,v⟩ := T.limit hreg p
  have q := (le_of_not_gt (w.2 g)).trans_lt v
  exact ⟨_,b.trans w.lt,q,(D.toggle hreg ((T.all _ p).resolve_left a.not_gt) w
    (q.trans m).le).mpr U⟩

theorem FirstCluster.even (E : IterSucc n u k) (B : k ≤ j) :
    AnyMotion (o) d k ↔ Even n := by
  induction n generalizing k with
  | zero =>
    obtain rfl := iterSucc_zero.mp E
    exact iff_of_true ⟨_,D.motion⟩ Even.zero
  | succ n ih =>
    obtain ⟨x,g,p⟩ := E
    rw [D.toggle hreg ⟨_,g⟩ p B,ih g (p.le.trans B),Nat.even_add_one]

theorem FirstCluster.exact_reach (H : j ⋖ k) : IsGreatest {z | Reach j z} k := by
  classical
  refine ⟨D.step_up hreg H,?_⟩
  intro z R
  by_contra! h
  let F : Finset Ω := {u,j,k}
  have X : u ∈ F := by simp [F]
  have Y : j ∈ F := by simp [F]
  have Z : k ∈ F := by simp [F]
  have g := D.lt hreg
  obtain ⟨f,P⟩ := E.respond (show Reach j z from R) F (by
    intro i m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [(g.trans H.lt).trans h,H.lt.trans h,h])
  have V : Reach (f j) (f k) := P.keep _ _ _ (D.step_up hreg H) (fun _ _ => ⟨Y,Z⟩)
  have G := (P.fix _ X g).symm.trans_lt (P.mono _ X _ Y g)
  exact (((D.omega hreg).all _ (P.bound _ Y)).resolve_left G.not_gt).no_reach G
    (P.mono _ Y _ Z H.lt) V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.toggle
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.omega
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.even
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.exact_reach
