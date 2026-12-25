import LogicUnity.CrossRepo.RoadCrossRootMainPlainMore

open Ordinal
universe u
example (o : Ordinal.{u}) : WellFoundedLT o.ToType := inferInstance
example (o : Ordinal.{u}) : IsWellOrder o.ToType (· < ·) := inferInstance
set_option pp.all true in
#synth ∀ o : Ordinal.{0}, WellFoundedLT o.ToType
#check @isWellOrder_lt
