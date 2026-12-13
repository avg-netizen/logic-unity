import LogicUnity.CrossRepo.RawNativeMissesInit
import LogicUnity.CrossRepo.RawUnderExact

/-! The fourth row of Qi's initial pattern and its relocations (note A-R967).

`rootAt h b c k = (h,b,c,k,k+1)/2` and `fourthAt h b c k = (h,b,c,k,k+1,k+2)/2`.
The prefix of p_init is the base followed by `rootAt 0 1 2 3`, `fourthAt 0 1 2 3`,
and the first M child of p_init ends with the same two rows relocated to
`(3,5,6)` at 7. In the vocabulary of the rooted interpreter a fourth row is a
cap row `(h,b,c,i,k,n,n+1)/3` whose pointer `i` has been collapsed onto `c`.

`fbare2` is the first tape under p_init in which a relocated fourth row is the
last row of a tape not otherwise known to be ranked: it is the first limit
child of the five-row prefix of p_init. Its M child is the six-row prefix of
p_BO followed by a root and a fourth row at the site `(2,5,6)`. -/
namespace LogicUnity.CrossRepo.RawInitFourth
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves RawRelativeClosure
open RawNativeMissesInit

def rootAt (h b c k : ℕ) : Row×ℕ := ([h,b,c,k,k+1],2)
def fourthAt (h b c k : ℕ) : Row×ℕ := ([h,b,c,k,k+1,k+2],2)

theorem prefix4_shape : Named.prefix4=base++[rootAt 0 1 2 3,fourthAt 0 1 2 3] := by decide

theorem init_child_shape :
    initChild=Named.prefix4++[([0,1,2,3,5,6],3),([0,1,2,3,5,6,7],3),rootAt 3 5 6 7,
      fourthAt 3 5 6 7] := by decide

/-- Two root-and-fourth pairs over the base. -/
def fbare2 : Pat := Named.prefix4++[rootAt 0 1 2 5,fourthAt 0 1 2 5]

theorem fbare2_valid : Valid fbare2 := valid_iff_syntax.mpr (by decide)

/-- It is the first limit child of the five-row prefix of p_init. -/
theorem fbare2_call : rawStep (Named.init.take 5) 0=some fbare2 := by decide

theorem fbare2_under_init : Under Named.init fbare2 :=
  .step (.pre .self (List.take_prefix 5 Named.init) (by decide)) ⟨0,fbare2_call⟩

/-- The call of the relocated fourth row: rows 2 to 4 are copied with 0 sent to 2
and 1 sent to 5. The result is the six-row prefix of p_BO followed by a root and
a fourth row at the site `(2,5,6)`. -/
theorem fbare2_child :
    Raw.case fbare2=.M ∧
      M fbare2=some (Named.bo.dropLast++[rootAt 2 5 6 7,fourthAt 2 5 6 7]) := by decide

theorem fbare2_rank_iff :
    Ranked fbare2 ↔ Ranked (Named.bo.dropLast++[rootAt 2 5 6 7,fourthAt 2 5 6 7]) :=
  RawUnderExact.ranked_iff_child fbare2_valid fbare2_child.1 fbare2_child.2

theorem fbare2_not_native (k : ℕ) : ¬ Under (Stages.startTape k) fbare2 :=
  not_native_of_six (by decide) k

/-- A rank for p_init gives one for `fbare2`. -/
theorem fbare2_ranked_of_init (r : Ranked Named.init) : Ranked fbare2 :=
  (RawUnderExact.under_ranked init_valid (LogicUnity.Lanes.AstraA2.stable_of_local (by decide)) r
    _ fbare2_under_init).2.2

end LogicUnity.CrossRepo.RawInitFourth

#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_under_init
#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_rank_iff
#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_ranked_of_init
