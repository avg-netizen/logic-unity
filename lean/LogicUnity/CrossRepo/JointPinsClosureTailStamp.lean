import LogicUnity.CrossRepo.JointPinsClosureTailClip
import LogicUnity.CrossRepo.JointPinsClosureClearRoom

/-!
# Full pin tests from local ones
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

/-- The sole remaining lower bound at p may be supplied by
another row test. No point below b has to be fixed in advance. -/
def RelativeStamp (b p v c : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ c) ∧ ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f →
    f b = b → p ≤ f p → v ≤ f v

theorem LocalStamp.promote (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (M : AnyMotion (o) d b) (T : LocalStamp b p v c) (H : b ≤ p) (G : b < v)
    (X : v ≤ c) (R : Reach b c) : RelativeStamp b p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have W (u) (w : Reach b u) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound) w)
  obtain ⟨l,Y⟩ := bounded_reach_top W
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  have Q := G.trans_le X
  obtain ⟨A,L,E⟩ := T
  let Z := {d,b,k} ∪ A
  have I (z) (a : z ∈ Z) : z ≤ c := by
    simp only [Z,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with (rfl|rfl|rfl)|a
    exacts [D.low.le.trans Q.le,Q.le,le_of_not_gt (K.2 Q),L _ a]
  refine ⟨Z,I,?_⟩
  intro F s a f J P X' p'
  obtain ⟨g,P',B⟩ := D.rebase hreg U M Y (W _ Y.1) (P.restrict J)
    (by simp [Z]) (by simp [Z]) X' K (by simp [Z]) (fun _ m => (I _ m).trans (Y.2 R))
  exact (E Finset.subset_union_right P' ((B _ le_rfl).trans X') (p'.trans_eq (B _ H).symm)).trans_eq
    (B _ G.le)

theorem RelativeStamp.exact (T : RelativeStamp b b v c) : PinStamp b v c := by
  obtain ⟨A,L,M⟩ := T
  exact ⟨_,L,fun {_ _ _ _} I P X => M I P X X.ge⟩

theorem FirstInput.long_stamp (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : FirstInput (o) d b j) (B : j ≤ t) (G : ¬ReachCofinal j j) :
    ∃ l, j < l ∧ IsGreatest {v | Reach j v} l ∧ l ≤ t ∧ PinStamp b j l := by
  obtain ⟨l,g,T,H,Y⟩ := D.long_test hreg U J B G
  exact ⟨l,g,T,H,(Y.promote hreg U (D.root hreg U J B) D.moves le_rfl D.limit.lt
    g.le (reach_trans D.limit.reach T.1)).exact⟩

theorem FirstInput.separate (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : FirstInput (o) d b j) (B : j < t) (G : ¬ReachCofinal j j)
    (K : j ⋖ k) (N : LimitInputs b j) :
    ¬PinStamp b j k ∧ ∃ l, k < l ∧ IsGreatest {v | Reach j v} l ∧ l ≤ t ∧ PinStamp b j l := by
  obtain ⟨l,_,T,H,Y⟩ := D.long_stamp hreg U J B.le G
  have X := (D.stamp_iff hreg U J B K).not.mpr (not_not.mpr N)
  exact ⟨X,l,lt_of_not_ge (fun a => D.no_short hreg U J B K N (Y.local_stamp a)),T,H,Y⟩

#print axioms LocalStamp.promote
#print axioms FirstInput.long_stamp
#print axioms FirstInput.separate

end LogicUnity.CrossRepo.JointPinsClosure
