import LogicUnity.CrossRepo.RoadCrossRootOpsCount
import LogicUnity.CrossRepo.RoadCrossRootWqoYall
/-!
# CROSS-ROOT: the classes on the valid tapes with at most four rows

* **`three_in`**: every valid tape with at most three rows is in `OrdZ`, so in `OrdP`, `OrdK`, `OrdC`, `OrdW` and `OrdA`.
* **`four_out`**: the four tapes in `out4` are valid, have four rows and are not in `OrdA`, so in none of the classes `OrdZ`, `OrdP`, `OrdK`, `OrdC`, `OrdW`.
  Four is the least number of rows outside (`least_out`).
* **`four_rows`**: every other valid tape with four rows is in `OrdZ`, except the 14 in `long4` and `open4`, about which nothing is said here.
  `long4`: a program outside Lean followed the calls to the base, after more than 6000 calls; the kernel was not asked. `open4`: no end was found.

Membership in `OrdZ` gives a rank. For a tape outside nothing is said about a rank.
-/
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff)
namespace Count
variable {P : Pat}

/-- The leaf test of `OrdA`, with the shape of a cut tested first. -/
def leafAS (P : Pat) : Bool := Tool.leafKR Tool.reader P ||
  (decide (P = stem ++ P.drop 3) && blkS Wide.leafAB ((P.drop 3).length+1) (P.drop 3))
theorem leafAS_eq : leafAS = Wide.leafA := by
  funext P
  rw [leafAS,Wide.leafA,Wide.blkAQ,blkS_eq]
theorem inA_no {k : ℕ} (h : askB leafAS k P = some false) : ¬ Wide.OrdA P := fun c => askB_cls (Wide.clsA_iff.mpr c) k (leafAS_eq ▸ h)

theorem in_wide (k : ℕ) (h : ((Tool.wide k P).bind id).isSome = true) : OrdZ P := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
  cases e : Tool.wide k P with
  | none => rw [e] at h; cases h
  | some o =>
    rw [e] at h
    exact (Tool.wide_yes (k:=k) (t:=t) (by rw [e]; exact congrArg some h)).1

theorem base_in : OrdZ base := in_wide 3 (by decide +kernel)

/-- **Every valid tape with at most three rows is in the smallest closed class.** -/
theorem three_in (v : Valid P) (l : P.length ≤ 3) : OrdZ P := by
  have two := v.base_len
  rcases (by omega : P.length = 0+2 ∨ P.length = 1+2) with e|e
  · rw [List.mem_singleton.mp ((tapes_iff 0 P).mpr ⟨v,e⟩)]
    exact base_in
  · exact walk_in base_in 19 v (List.all_eq_true.mp (by decide +kernel : (tapes 1).all (walk base 19) = true) P ((tapes_iff 1 P).mpr ⟨v,e⟩))

/-- More than 20 calls to the base, at most 376. -/
def mid4 : List Pat := [
  [([0,1,3,4],1),([1,2,4,5],1)],
  [([2,3,4],1),([1,2,3,4,5],2)],
  [([0,2,3,4],1),([0,1,4,5],1)],
  [([2,3,4],1),([1,2,4,5],1)],
  [([0,2,3,4],1),([2,4,5],1)],
  [([0,1,2,3,4],2),([1,4,5],1)],
  [([1,2,3,4],1),([0,1,4,5],1)],
  [([1,2,3,4],1),([2,4,5],1)],
  [([1,2,3,4],1),([0,1,3,4,5],2)],
  [([0,1,3,4],1),([1,4,5],1)],
  [([2,3,4],1),([1,4,5],1)],
  [([0,3,4],1),([0,1,4,5],1)],
  [([0,3,4],1),([2,4,5],1)],
  [([1,3,4],1),([0,1,3,4,5],2)],
  [([1,3,4],1),([0,1,4,5],1)],
  [([1,3,4],1),([2,4,5],1)],
  [([1,3,4],1),([1,2,4,5],1)]].map (base ++ ·)
/-- The calls end at a tape with a limit call that the search accepts. -/
def leaf4 : List Pat := [
  [([0,3,4],1),([0,1,2,3,4,5],3)],
  [([0,2,3,4],1),([0,1,2,3,4,5],3)],
  [([0,1,2,3,4],2),([2,3,4,5],1)],
  [([0,1,2,3,4],2),([0,1,2,3,4,5],2)],
  [([0,1,2,3,4],2),([0,1,2,3,4,5],3)]].map (base ++ ·)
/-- **Outside all classes.** -/
def out4 : List Pat := [
  [([1,3,4],1),([0,1,2,3,4,5],3)],
  [([0,1,3,4],1),([0,1,2,3,4,5],3)],
  [([2,3,4],1),([0,1,2,3,4,5],3)],
  [([1,2,3,4],1),([0,1,2,3,4,5],3)]].map (base ++ ·)
/-- More than 6000 calls to the base, by a computation outside Lean. -/
def long4 : List Pat := [
  [([0,1,3,4],1),([0,1,4,5],1)],
  [([0,1,3,4],1),([3,4,5],1)],
  [([0,1,3,4],1),([2,3,4,5],1)],
  [([0,1,3,4],1),([0,1,2,3,4,5],2)],
  [([2,3,4],1),([0,1,4,5],1)],
  [([0,1,2,3,4],2),([0,1,4,5],1)]].map (base ++ ·)
/-- No end of the calls was found, and no answer. -/
def open4 : List Pat := [
  [([0,1,3,4],1),([2,4,5],1)],
  [([0,1,3,4],1),([0,1,3,4,5],2)],
  [([2,3,4],1),([2,4,5],1)],
  [([2,3,4],1),([3,4,5],1)],
  [([2,3,4],1),([0,1,3,4,5],2)],
  [([2,3,4],1),([2,3,4,5],1)],
  [([2,3,4],1),([0,1,2,3,4,5],2)],
  [([0,1,2,3,4],2),([2,4,5],1)]].map (base ++ ·)

theorem split4 : (tapes 2).all (fun P => walk base 20 P || decide (P ∈ mid4) || decide (P ∈ leaf4) || decide (P ∈ out4) || decide (P ∈ long4 ++ open4)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid4_walk : mid4.all (walk base 376) = true := by decide +kernel
theorem leaf4_wide : leaf4.all (fun P => ((Tool.wide 4 P).bind id).isSome) = true := by decide +kernel

/-- **Four valid tapes with four rows are in none of the classes.** -/
theorem four_out (h : P ∈ out4) : Valid P ∧ P.length = 4 ∧ ¬ Wide.OrdA P := by
  have a := List.all_eq_true.mp (by decide +kernel : out4.all (fun P => OmegaLinedSeeds.patternSyntax P && decide (P.length = 4) && decide (askB leafAS 3 P = some false)) = true) P h
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at a
  exact ⟨valid_iff_syntax.mpr a.1.1,a.1.2,inA_no a.2⟩

/-- **The valid tapes with four rows**: in the smallest closed class, or one of the four outside, or one of the 14 listed ones. -/
theorem four_rows (v : Valid P) (l : P.length = 4) : OrdZ P ∨ P ∈ out4 ∨ P ∈ long4 ++ open4 := by
  have a := List.all_eq_true.mp split4 P ((tapes_iff 2 P).mpr ⟨v,l⟩)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  rcases a with (((a|a)|a)|a)|a
  · exact .inl (walk_in base_in 20 v a)
  · exact .inl (walk_in base_in 376 v (List.all_eq_true.mp mid4_walk P a))
  · exact .inl (in_wide 4 (List.all_eq_true.mp leaf4_wide P a))
  · exact .inr (.inl a)
  · exact .inr (.inr a)

/-- **Four is the least number of rows of a valid tape outside `OrdA`, the largest of the classes.** -/
theorem least_out : (∃ P, Valid P ∧ P.length = 4 ∧ ¬ Wide.OrdA P) ∧ ∀ P, Valid P → ¬ Wide.OrdA P → 4 ≤ P.length := by
  constructor
  · have m : base ++ [([1,3,4],1),([0,1,2,3,4,5],3)] ∈ out4 := by decide +kernel
    exact ⟨_,four_out m⟩
  · intro P v n
    by_contra k
    exact n (Wide.OrdC.toA (three_in v (by omega)).toK.toC)

theorem count4 : (tapes 2).length = 112 ∧ (tapes 2).Nodup ∧ out4.length = 4 ∧ (long4 ++ open4).length = 14 := by decide +kernel
theorem count5 : (tapes 3).length = 4032 := by decide +kernel

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
