import LogicUnity.CrossRepo.JointPinsClosureShiftFixed
import LogicUnity.CrossRepo.JointPinsClosureShiftUnpinned
import LogicUnity.CrossRepo.JointPinsClosurePairKeep

/-!
# Cofinal repetition of a positive finite reach forces one further step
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
variable (D : MovingBase hreg q d a p c t δ b r u w v j)
include D

theorem MovingBase.shift_keep (H : j ⋖ k) (K : k ≤ l)
    (R : Reach j l) (T : FiniteLayer j l)
    (g : u < z') (p : z' < j) (L : LiftableRoof u z') (M : Reach z' (f l))
    (Q : FiniteShift j z' f) (W : ∀ z ∈ F, z ≤ l) (G : ∀ z ∈ F, z < j → z < z')
    (e : E n x y) (m : On F n x y) : E n (f ∘ x) (f ∘ y) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have O := Q.order T W G
  have V := W _ (m _ le_rfl).2
  rcases le_or_gt (y n) k with h|h
  · obtain ⟨s',A⟩ := exists_covBy_of_noMaxOrder z'
    have B : PairDrop F f j k z' s' :=
      ⟨H,A,p,O,G,fun _ _ => Q.fix _,Q.base,Q.succ H A⟩
    exact D.pair_keep hreg D.roof D.within (D.capped hreg (R.lower H.le K)) (R.lower H.le K) B
      (L.terminal (D.reached hreg) p.le)
      (M.lower A.le (by
        obtain ⟨n,Y⟩ := T
        have c := ((span_of_steps (iterSucc_one.mpr H)).end_le K).max_steps Y
        exact iterSucc_mono c (iterSucc_one.mpr A) (Q.shift Y))) g.le e m h
  by_cases Z : ∃ i < n, j ≤ y i
  · obtain ⟨_,i,t⟩ := Z
    have b := H.le.trans h.le
    have A := D.fixed_row hreg H e h (R.lower b V) (fun z q =>
      (lt_or_ge z j).imp_right fun m => T.lower m (q.le.trans V)) i t
    exact (E.refl (image_shape e.shape O m).left).congr (fun _ _ => rfl)
      (fun _ l => congrArg f (A _ l))
  push Not at Z
  exact Q.unpinned D.roof (JointPinsCoreHardWalls.reach_trans (D.reached hreg) R)
    R M g.le T p D.dense O G e m V Z

/-- If n steps are reached cofinally often at earlier liftable bases, the
current base reaches one further step. -/
theorem MovingBase.longer (S' : ReachSpan (n+1) j)
    (C' : ∀ x < j, ∃ z, x < z ∧ z < j ∧ LiftableRoof u z ∧ ReachSpan (n+1) z) :
    ReachSpan (n+2) j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,T⟩ := steps_exist j (n+1)
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨s',J⟩ := exists_covBy_of_noMaxOrder l
  have K := iterSucc_mono (Nat.succ_le_succ (Nat.zero_le n)) (iterSucc_one.mpr H) T
  have R := S'.at_steps T
  refine ⟨s',?_,l,span_of_steps T,J.lt⟩
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => (iterSucc_le T).trans J.le⟩,?_⟩
  intro F low
  let B := insert u (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  have m : B.max' I < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt D.roof.lt) (fun p => (Finset.mem_filter.mp p).2)
  obtain ⟨z,g,h,L,P⟩ := C' _ m
  obtain ⟨f,Q⟩ := finite_shift j z
  have W (x) (b : x ∈ F) := J.le_of_lt (low _ b)
  have G (x) (p : x ∈ F) (b : x < j) :=
    (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨p,b⟩))).trans_lt g
  have A : FiniteLayer j l := ⟨_,T⟩
  refine ⟨f,Q.order A W G,fun _ _ => Q.fix _,fun _ _ b => (lt_irrefl _ (low _ b)).elim,
    fun _ b => Q.below A h D.dense _ (W _ b),?_⟩
  exact fun _ _ _ e a => D.shift_keep hreg H K R A L.lt h L
    (P.at_steps (Q.shift T)) Q W G e a

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.shift_keep
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.longer
