import LogicUnity.CrossRepo.RnII3Canonical313
import Proofs.N61.WilkenII3Bridge
import Lean

open OriginalProblems.Patterns Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo RnII3Canonical313

#check value_eq_canonical
#check valueIs_all_rows
#check image_eq_canonicalRange
#check test_canonical
#check effectiveMinimaCompare_two
#check ii3_two_canonical
#check ii3_two_iff
#check complete_image_iso
#check ii3_two_iff_complete_image

example : effectiveMinimaCompare 2 := effectiveMinimaCompare_two
example : ii3 2 (Or.inl rfl) (canonicalAnswer 2) := ii3_two_canonical
example (c : ℕ) (hc : pattern 2 c) :
    valueIs (canon (fun _ => True) false) 2 c (RnCarlson313.value c) :=
  valueIs_all_rows hc
example (θ : Ordinal.{0}) : ii3 2 (Or.inl rfl) θ ↔ θ = canonicalAnswer 2 :=
  ii3_two_iff θ
example (θ : Ordinal.{0}) :
    ii3 2 (Or.inl rfl) θ ↔
      Nonempty ((RnCarlson313.value '' {c | pattern 2 c}) ≃o Set.Iio θ) :=
  ii3_two_iff_complete_image θ

#print axioms value_eq_canonical
#print axioms effectiveMinimaCompare_two
#print axioms ii3_two_canonical
#print axioms complete_image_iso
#print axioms ii3_two_iff_complete_image

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.RnII3Canonical313,
      `Proofs.N61.OrderTwoSourceBridge, `Proofs.N61.II3Reduction,
      `Proofs.N61.WilkenII3Bridge] do
    let mut count : Nat := 0
    let mut thms : Nat := 0
    let some idx := env.getModuleIdx? mod | throwError "Missing import {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      count := count + 1
      if let .thmInfo _ := info then thms := thms + 1
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {info.name}"
    unless thms > 0 do throwError "No theorems found in {mod}"
    logInfo m!"Checked {mod} ({count} declarations, {thms} theorems)"
