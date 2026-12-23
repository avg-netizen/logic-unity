import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLaw
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)

/-! ## Nine more beginnings outside `OrdA` -/

/-- `stays` and `holds` for any leaf test. -/
def staysL (L : Pat → Bool) (k : ℕ) : ℕ → Pat → Bool
  | 0, _ => false
  | n+1, H => (OmegaLinedSeeds.patternSyntax H && stableOK H && decide (3 ≤ H.length)) && !(decide (H.take 3 = stem) && (H.drop 3).all formOK) &&
      decide (askB L k H = some false) &&
      (List.range H.length).all fun c => !cutAtB H c || (decide (askB L k (H.take c) = some false) || staysL L k n (base ++ unLift (c-2) (H.drop c)))
def holdsL (L : Pat → Bool) (k : ℕ) : ℕ → Pat → Bool
  | 0, _ => false
  | n+1, H => (OmegaLinedSeeds.patternSyntax H && (stableOK H || staysL L k n (completed H)) && decide (3 ≤ H.length)) &&
      !(decide (H.take 3 = stem) && (H.drop 3).all formOK) && decide (askB L k H = some false) &&
      (List.range H.length).all fun c => !cutAtB H c || (decide (askB L k (H.take c) = some false) || holdsL L k n (base ++ unLift (c-2) (H.drop c)))
theorem staysL_eq (k : ℕ) : ∀ (n : ℕ) (H : Pat), staysL leafAS k n H = stays k n H
  | 0, _ => rfl
  | n+1, H => by simp only [staysL,stays,staysL_eq k n]
theorem holdsL_eq (k : ℕ) : ∀ (n : ℕ) (H : Pat), holdsL leafAS k n H = holds k n H
  | 0, _ => rfl
  | n+1, H => by simp only [holdsL,holds,holdsL_eq k n,staysL_eq]

/-- The nine tapes with five rows. -/
def nine : List Pat := [([0,1,2,3,4,5,6],3),([0,1,2,3,5,6],2),([0,1,2,3,5,6],3),([0,1,2,4,5,6],3),([0,1,3,4,5,6],3),([2,3,4,5,6],2),([2,3,5,6],1),([3,4,5,6],1),([4,5,6],1)].map
  fun t => base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),t]
theorem nine_holds : nine.all (holdsL leafAT 12 3) = true := by decide +kernel
/-- **Over the nine tapes, too, every tape is outside `OrdA`.** -/
theorem nine_out : ∀ H ∈ nine, (Valid H ∧ ¬ Stable H) ∧ ∀ {P : Pat}, H <+: P → ¬ Wide.OrdA P := by
  have a : nine.all (fun H => OmegaLinedSeeds.patternSyntax H && !stableOK H) = true := by decide +kernel
  intro H m
  have a := List.all_eq_true.mp a H m
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at a
  have v := valid_iff_syntax.mpr a.1
  refine ⟨⟨v,fun t => by rw [(stableOK_iff v).mpr t] at a; cases a.2⟩,fun {P} pre => ?_⟩
  have b := List.all_eq_true.mp nine_holds H m
  rw [leafAT_eq] at b
  exact holds_out 3 ((holdsL_eq 12 3 H).symm.trans b) pre
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
