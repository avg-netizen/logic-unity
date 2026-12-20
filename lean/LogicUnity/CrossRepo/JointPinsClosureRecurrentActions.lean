import LogicUnity.CrossRepo.JointPinsClosureOpenBand

/-!
# Checking motions before recurrent points suffices under finite extension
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

def RecurrentActions (a v : Ω) : Prop :=
  ∀ z ≤ v, ∀ y, z < y → Reach z y → OpenActions a z

theorem OpenActions.lower (H : OpenActions a v) (k : j ≤ v) : OpenActions a j :=
  ⟨fun _ _ _ M h => H.immediate _ _ _ M (h.trans_le k),
   fun _ _ _ _ M g h => H.stop _ _ _ _ M g (h.trans_le k)⟩

theorem OpenActions.extend (H : OpenActions a v) (L : FiniteLayer v j) :
    RecurrentActions a j := by
  intro z l y g R
  exact H.lower (le_of_not_gt fun m => (L.lower m.le l).no_reach m g R)

theorem MotionFree.recurrent (H : MotionFree a v) : RecurrentActions a v := by
  intro z l y _ _
  exact ⟨fun _ _ _ M k => (H _ _ _ M (k.le.trans l)).elim,
    fun _ _ _ _ M h k _ => H _ _ _ M ((h.trans k).le.trans l)⟩

theorem FlatRoof.recurrent_of_limit (D : FlatRoof a b)
    (k : a < b) (R : Reach a b) (L : ¬Step b) : Recurrent b := by
  classical
  intro F low
  let B := insert a F
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have K : B.max' m < b := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt k) (low _)
  have S' : ∃ u, B.max' m < u ∧ u < b := by
    by_contra! Q
    exact L ⟨_,K,fun l g h => (Q _ g).not_gt h⟩
  obtain ⟨u,g,j⟩ := S'
  have T := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  refine ⟨u,j,fun _ r => (B.le_max' _ (Finset.mem_insert_of_mem r)).trans_lt g,?_⟩
  rintro n x y ⟨e,X,Y,_,i,h,w⟩
  have G (s) (r : s < n) : y s < a :=
    lt_of_not_ge fun l => w.ne (D _ _ _ e X Y _ r l _ h.le)
  exact shorten_terminal e (Nat.zero_lt_of_lt h) (Y.symm ▸ R)
    (k.le.trans_eq X.symm) G T.le le_rfl (j.le.trans_eq Y.symm)

theorem mover_recurrent (U : QuietObstruction q d t δ)
    (M : Motion (o) w d u) (k : u ≤ t) (L : ¬Step u) : Recurrent u :=
  (U.limit.flat k U.base.bound (U.quiet_at hreg M k)).recurrent_of_limit M.1
    ((U.limit.reach hreg U.lt.le).2.lower M.1.le k) L

theorem no_step_of_reach (R : Reach a b) (g : a < b) : ¬Step a := by
  rintro ⟨s,w⟩
  obtain ⟨_,h,k⟩ := reach_dense R g _ w.lt
  exact w.2 h k

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenActions.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenActions.extend
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MotionFree.recurrent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FlatRoof.recurrent_of_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.mover_recurrent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.no_step_of_reach
