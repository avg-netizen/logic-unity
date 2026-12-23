import LogicUnity.CrossRepo.RoadCrossRootWqoClass
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
/-!
# CROSS-ROOT: examples for the choice of markers and the class test

* `finds`, `rejects`: `clQ 60` on tapes of 28, 46 and 51 rows, and on a cut tape of 40 rows. A rejection by `clQ` is a computation, not a proof that no
  tree has these rows.
* `marker_wrong`: with the step `ε` as marker of a closed inscribed step there is no amount; with the inscribed step there is one.
* `step_no_eps`: over no described tape a word with the rows of an inscribed step has an amount in the step `ε`.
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
theorem finds : (clQ 60 rowOne.rows).isSome = true ∧ (clQ 60 mixT.rows).isSome = true ∧ (clQ 60 capT.rows).isSome = true := by decide +kernel
theorem rejects : clQ 60 (rowThree.rows.take 40) = none := by decide +kernel

theorem marker_wrong : (∀ j, (Wd.cap .eps (.one ins1)).den j = (Wd.cap ins1 (.one ins1)).den j) ∧
    (sd.desc.map fun D => (((Wd.cap .eps (.one ins1)).inc D none).isSome,(ins1.key.bind fun k => (Wd.cap .eps (.one ins1)).inc D k).isSome,
      (ins1.key.bind fun k => (Wd.cap ins1 (.one ins1)).inc D k).isSome)) = some (false,false,true) :=
  ⟨fun j => by simp only [Wd.den],by decide +kernel⟩

theorem step_no_eps {V : Pat} {D : Desc} (r : Reads V D) {j : ℕ} (hj : 4 < j) : ∀ e : Wd, e.den j = ins1.step j → e.inc D none = none := by
  have i : ins1.key.isSome = true := by decide +kernel
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp i
  have n : k ≠ none := by
    rintro rfl
    have : ins1.key.map Option.isSome = some true := by decide +kernel
    rw [hk] at this; cases this
  refine no_amount descT_exact r (C:=.st (ins1.step j)) (m:=k) hj ⟨.eps,by rw [Sp.key]⟩ (ins1.stepM.ok hj) rfl
    (by rw [Co.top]; exact keyG_of descT_exact hj hk) ?_
  rintro (h|h)
  · exact n h
  · cases k with
    | none => exact n rfl
    | some k => exact h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
