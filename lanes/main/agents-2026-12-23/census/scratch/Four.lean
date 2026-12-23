import LogicUnity.CrossRepo.RoadCrossRootOpsCount
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RawFrozenSuffixCopy LogicUnity.CrossRepo.RawIsolatedProduct
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
theorem in_wide {P : Pat} (k : ℕ) (h : ((Tool.wide k P).bind id).isSome = true) : OrdZ P := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
  cases e : Tool.wide k P with
  | none => rw [e] at h; cases h
  | some o =>
    rw [e] at h
    exact (Tool.wide_yes (k:=k) (t:=t) (by rw [e]; exact congrArg some h)).1
theorem base_in : OrdZ base := in_wide 3 (by decide +kernel)
theorem in3 : ∀ P ∈ tapes 1, OrdZ P := fun P h =>
  walk_in base_in 19 ((tapes_iff 1 P).mp h).1 (List.all_eq_true.mp (by decide +kernel : (tapes 1).all (walk base 19) = true) P h)
#print axioms in3
def lo4 : List Pat := (tapes 2).filter fun P => (childOf P).isNone
#eval lo4.map (·.drop 2)
#eval lo4.map fun P => (askB leafCS 3 P, ((Tool.wide 3 P).bind id).isSome)
#eval ((tapes 2).filter (walk base 20)).length
#eval ((tapes 2).filter (walk base 40)).length
