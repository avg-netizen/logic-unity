import LogicUnity.CrossRepo.JointPinsClosureClusterEarlier

/-!
# Finite tests excluding displacement into a moving path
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

theorem IsolatedBefore.stop_at (N : IsolatedBefore (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t)
    (M : AnyMotion (o) d v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) (Q : AnyMotion (o) d u)
    (H : u ⋖ k) (V : k < j) : ChainStop d d v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder k
  have L := le_of_not_gt (A.2 V)
  have R := L.eq_or_lt.elim (fun e => e.trans_lt
    (Z.resolve_right fun h => h ⟨_,e ▸ A⟩)) (fun h => h.trans_le W)
  have g := Q.choose_spec.1
  have T := QuietObstruction.direct hreg U (Q.choose_spec.trim H) (V.le.trans B)
  have h := g.trans (H.lt.trans A.lt)
  refine ⟨{d,u,k,a},?_,?_⟩
  · intro z r
    simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl
    exacts [h.trans R,H.lt.trans (A.lt.trans R),A.lt.trans R,R]
  intro F s f I P Y
  apply le_of_not_gt
  intro w
  have G : d ∈ F := I (by simp)
  have U' : u ∈ F := I (by simp)
  have K : k ∈ F := I (by simp)
  have E' : a ∈ F := I (by simp)
  have D := T.map P G U' K
  have Q' : Reach (f d) (f a) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower h.le (L.trans B)) (fun _ _ => ⟨G,E'⟩)
  have m := (ChainActive.before hreg (Or.inr M) Y w.le).resolve_left w.ne'
  have E := N.ends hreg U B m ((reach_le Y).trans_lt X)
  exact (P.mono _ K _ E' A.lt).not_ge (E D (P.mono _ G _ U' g) Q')

theorem IsolatedBefore.stop_lower (N : IsolatedBefore (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t)
    (M : AnyMotion (o) d v) (X : v < j) (H : ¬Step j) : ChainStop d d v j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder v
  have V := (le_of_not_gt (W.2 X)).lt_of_ne fun e => H ⟨_,e ▸ W⟩
  exact N.stop_at hreg U B M X le_rfl (.inr H) M W V

theorem ChainStop.raise_target (D : ChainStop d p v c) (g : p ≤ b) : ChainStop d b v c := by
  obtain ⟨A,H,K⟩ := D
  exact ⟨A,H,fun {_ _ _} I P R => (K I P R).trans g⟩

theorem IsolatedBefore.stop_active (N : IsolatedBefore (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (G : d ≤ p) (A : ReachParent p j)
    (M : AnyMotion (o) d v) (g : p < v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) : ChainStop d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder v
  rcases (le_of_not_gt (H.2 X)).eq_or_lt with rfl|V
  case inr => exact (N.stop_at hreg U B M X W Z M H V).raise_target G
  by_cases E : ∃ u, p < u ∧ u < v ∧ AnyMotion (o) d u
  · obtain ⟨u,_,u',Y⟩ := E
    obtain ⟨s,S'⟩ := exists_covBy_of_noMaxOrder u
    exact (N.stop_at hreg U B M X W Z Y S'
      ((le_of_not_gt (S'.2 u')).trans_lt X)).raise_target G
  have L := Z.resolve_right fun n => n ⟨_,H⟩
  refine ⟨{d,k},?_,?_⟩
  · intro z m
    rcases Finset.mem_insert.mp m with rfl|r
    exacts [(G.trans A.lt.le).trans_lt L,(Finset.mem_singleton.mp r).trans_lt L]
  intro F s f I P R
  apply le_of_not_gt
  intro h
  rcases (reach_le R).eq_or_lt with e|b
  · have Y : Reach (f d) (f k) := P.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower (G.trans A.lt.le) B)
      (fun _ _ => ⟨I (by simp),I (by simp)⟩)
    have y := P.mono _ (I (by simp)) _ (I (by simp)) (G.trans_lt A.lt)
    rw [e] at Y y
    exact A.gap _ g X (Y.lower X.le (le_of_not_gt (H.2 y)))
  exact E ⟨_,h,b,(ChainActive.before hreg (Or.inr M) R (G.trans h.le)).resolve_left
    (G.trans_lt h).ne'⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedBefore.stop_at
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedBefore.stop_lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainStop.raise_target
#print axioms LogicUnity.CrossRepo.JointPinsClosure.IsolatedBefore.stop_active
