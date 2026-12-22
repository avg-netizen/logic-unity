import LogicUnity.CrossRepo.JointPinsClosureTwinStamp

/-!
# Separation between successive and full reach tests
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

theorem FirstInput.no_short (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : FirstInput (o) d b j) (B : j < t) (K : j ⋖ k) (Y : LimitInputs b j) :
    ¬LocalStamp b b j k := by
  rintro ⟨A,L,H⟩
  obtain ⟨f,P,T,g,_⟩ := D.lower hreg U J B Y K L
  have X : PosCopy j b A f := ⟨P.mono,fun _ i h => P.fix _ i (h.trans Y.lt),P.bound,P.keep⟩
  exact g.not_ge (H (Finset.Subset.refl _) X T T.ge)

theorem FirstInput.beyond (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : FirstInput (o) d b j) (B : j < t) (K : j ⋖ k) (Y : LimitInputs b j)
    (W : k ⋖ w) : Reach j w := by
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => K.le.trans W.le⟩,?_⟩
  intro F L
  obtain ⟨f,P,_⟩ := D.lower hreg U J B Y K (fun _ i => W.le_of_lt (L _ i))
  exact ⟨f,P.mono,P.fix,fun _ _ i => (lt_irrefl w (L _ i)).elim,P.bound,P.keep⟩

theorem FirstInput.strict_tests (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : FirstInput (o) d b j) (B : j < t) (K : j ⋖ k) (Y : LimitInputs b j)
    (G : ¬ReachCofinal j j) :
    ¬LocalStamp b b j k ∧ ∃ l, k < l ∧ l ≤ t ∧ IsGreatest {v | Reach j v} l ∧
      LocalStamp b b j l := by
  have T := D.no_short hreg U J B K Y
  obtain ⟨l,_,R,H,M⟩ := D.long_test hreg U J B.le G
  exact ⟨T,l,lt_of_not_ge (fun a => T (M.enlarge a)),H,R,M⟩

#print axioms FirstInput.no_short
#print axioms FirstInput.beyond
#print axioms FirstInput.strict_tests

end LogicUnity.CrossRepo.JointPinsClosure
