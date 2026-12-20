import LogicUnity.CrossRepo.JointPinsClosureMovingFinite
import LogicUnity.CrossRepo.JointPinsClosureWindowSecondExit

/-!
# Transfinite induction up to the first base of unbounded finite reach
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

theorem BlockBelow.next (H : BlockBelow d u j l) (K : j ⋖ k) (g : k < l) :
    BlockBelow d u k l := by
  classical
  obtain ⟨A,B,T⟩ := H
  refine ⟨insert j (insert k A),?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [K.lt.trans g,g,B _ m]
  intro F I b f P X Y
  have R := T _ (fun _ m => I (by simp [m])) _ _ P X Y
  exact le_of_not_gt (K.2 (R.trans_lt
    (P.mono _ (I (by simp)) _ (I (by simp)) K.lt)))

theorem FiniteBelow.stops (B : FiniteBelow u j) (N : ¬Step j)
    (g : u < k) (h : k < j) : ¬Reach k j := by
  intro R
  obtain ⟨_,_,T,G⟩ := finite_reach_of_gap (B _ g h)
  have L : FiniteLayer k j := (show FiniteLayer k _ from ⟨_,T⟩).lower h.le (G.2 R)
  obtain ⟨n,M⟩ := L
  cases n with
  | zero => exact h.ne (iterSucc_zero.mp M)
  | succ _ =>
    obtain ⟨_,_,H⟩ := M
    exact N ⟨_,H⟩

theorem LowerBases.blocks (A : LowerBases hreg q d a p c t δ b r u w v j)
    (B : FiniteBelow u j) (Z : ∀ z, u < z → z < j → ¬Reach z j)
    (g : u ≤ k) (h : k < j) : BlockBelow d u k j := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rcases g.eq_or_lt with rfl|g
    · exact ⟨∅,by simp,fun _ _ _ _ _ _ => id⟩
    by_cases K : Step k
    · obtain ⟨_,H⟩ := K
      exact (ih _ H.lt (H.le_of_lt g) (H.lt.trans h)).next H h
    obtain ⟨l,_,_,G,T⟩ := (A _ g h K).finite_block hreg (A.lower hreg h.le) (B _ g h)
    exact T.below (lt_of_not_ge fun m => Z _ g h
      (Reach.lower (show Reach k l from G.1) h.le m))

theorem LowerBases.roof (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (A : LowerBases hreg q d a p c t δ b r u w v j) (B : FiniteBelow u j)
    (N : ¬Step j) (g : u < j) (h : j ≤ v) : LiftableRoof u j := by
  have L (z) (p : z < j) : ∃ x, z < x ∧ x < j := by
    by_contra! Q
    exact N ⟨_,p,fun _ t b => b.not_ge (Q _ t)⟩
  exact D.lift_guarded hreg g h (fun _ p _ => L _ p)
    (fun _ i s W => .inr (A _ i s W).active)
    (fun _ p t => A.blocks hreg B (fun _ => B.stops N) p t)
    (fun _ => B.stops N)

theorem LowerBases.base (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (A : LowerBases hreg q d a p c t δ b r u w v j) (B : FiniteBelow u j)
    (N : ¬Step j) (g : u < j) (h : j ≤ v) (M : AnyMotion (o) d j) :
    MovingBase hreg q d a p c t δ b r u w v j :=
  ⟨⟨D,h,A.roof hreg D B N g h,M,N⟩,by
    intro l F f P O X Y _ U W m p
    refine D.past_limits hreg ?_ P O X Y U W m p
    intro z i s R
    rcases i.eq_or_lt with rfl|i
    · exact ⟨_,D.motion⟩
    exact (A _ i s R).active,
    fun _ i s => (A.blocks hreg B (fun _ => B.stops N) i s).through⟩

theorem ShieldedWindow.before_infinite (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (V : ActiveTo hreg d u v j) (B : FiniteBelow u j) :
    LowerBases hreg q d a p c t δ b r u w v j := by
  intro z g h N
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    have A : LowerBases hreg q d a p c t δ b r u w v z :=
      fun _ i s => ih _ s i (s.trans h)
    obtain ⟨y,p,t,_,M⟩ := V _ g.le h
    have K := p.le.trans t
    have R := (D.reach hreg).lower (g.le.trans p.le) t
    exact A.base hreg D (B.lower h.le) N g K
      (((A.roof hreg D (B.lower h.le) N g K).terminal R p.le).pull_motion hreg
        p.le M (D.motion.1.trans g))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.BlockBelow.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteBelow.stops
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LowerBases.blocks
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LowerBases.roof
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LowerBases.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.before_infinite
