import LogicUnity.CrossRepo.RoadCrossRootMainBenchStrTab

/-! Second reader for `closed-strength`: the pattern for the first m elements is computed from m. `tup_pat`, `least_first` only say that it exists. -/

namespace LogicUnity.CrossRepo.MainBench
open Set
open LogicUnity.CrossRepo.MainMeasStr LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasFin LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp

/-- The names of m seeds, and the pattern of their closure. -/
def sds (m : ℕ) : List (Tm ℕ) := (List.range m).map fun i => [(some i, [])]
def tupD (m : ℕ) : Dat := typN (hs (sds m))

theorem tupD_ax (m : ℕ) : Ax (tupD m) := (core_cov (sds m)).1
theorem tupD_seeds (m : ℕ) : ∀ i < m, ∃ M ∈ hs (sds m), nrm M = [(some i, [])] := fun i hi =>
  (core_cov (sds m)).2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
theorem tupD_primrec : Primrec tupD := by
  refine typN_primrec.comp (hs_primrec.comp (Primrec.list_map Primrec.list_range ?_))
  exact (Primrec.list_cons.comp (Primrec.pair (Primrec.option_some.comp Primrec.snd) (Primrec.const [])) (Primrec.const [])).to₂
end LogicUnity.CrossRepo.MainBench
#print axioms LogicUnity.CrossRepo.MainBench.tupD_ax
#print axioms LogicUnity.CrossRepo.MainBench.tupD_primrec
#print axioms LogicUnity.CrossRepo.MainBench.every_order
#print axioms LogicUnity.CrossRepo.MainBench.good_order
#print axioms LogicUnity.CrossRepo.MainBench.well_order
#print axioms LogicUnity.CrossRepo.MainBench.no_least
#eval (List.range 4).map fun m => (LogicUnity.CrossRepo.MainBench.tupD m).1
