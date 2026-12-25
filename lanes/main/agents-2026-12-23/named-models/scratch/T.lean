import LogicUnity.CrossRepo.RoadWeakBaseNamTab
import LogicUnity.CrossRepo.RoadWeakBaseCltGood
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpDef
open LogicUnity.CrossRepo
set_option pp.explicit true in
#check @MainMeasSum.sm_lt
open Ordinal in
example (φ : ℕ → Ordinal.{0}) (l : List ℕ) (k : Ordinal.{0}) (h : ∀ a ∈ l, φ a < k) : MainMeasSum.sm φ l < ω ^ k := by
  have := @MainMeasSum.sm_lt ℕ φ k l h
  exact this
