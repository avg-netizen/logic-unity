import LogicUnity.CrossRepo.AppMovingRealized

/-! The realized domain is not inside the fixed region. The valid
pattern `base ++ [(2,3,4)/1]` is realized at every stage with cap word
critical exactly at the stage pivot, so its reverse depth is a positive
multiple of `2^pivot`: such keys lie outside `Fixed` at every stage,
and the plain `acc_of_fixed` route cannot close the realized block.
Also: the realized cap word's critical point is exactly the pin under
the first entry of the last row. -/
namespace LogicUnity.CrossRepo.AppMovingRealizedEscape

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawMacroLeaves RawBLPWellFormed RawCallOrder AppRibbonCopy AppMixedSuffix
open AppDyadicCritical AppDyadicOutputBound AppDyadicBoundedPaths
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift
open AppMovingCapFrontier AppMovingSameCapNumeric AppMovingSameCapLow AppMovingRealized
open AppHigherMovingShoulder
open AppFirstMovingCap (depth pivot)

variable {H : Leveled}

/-- Exact form of `realized_crit`: the cap word is critical at the pin of
the first entry of the last row. -/
theorem realized_crit_eq {S : State H} {P : Pat} (R : Realized S P) :
    ∃ r, P.getLast? = some r ∧ ∃ h : 0<r.1.length,
      (canonicalAlgebra H).crit S.localCap.word=R.chart.pins (r.1[0]'h) := by
  have lst := R.chart.last
  rw [R.aligned] at lst
  obtain ⟨row,hr,⟨⟨h0,crit⟩,_⟩⟩ := R.chart.rows.last lst
  refine ⟨row,hr,by simpa using h0,?_⟩
  rw [crit,List.getElem_map]

/-- The witness pattern: base plus the row (2,3,4)/1. -/
def escapePat : Pat := base ++ [([2,3,4],1)]

theorem escapePat_valid : Valid escapePat := valid_iff_syntax.mpr (by decide)

/-- Any realization of `escapePat` has cap word critical at the pivot. -/
theorem escape_crit {S : State H} (R : Realized S escapePat) :
    (canonicalAlgebra H).crit S.localCap.word=pivot H S.stage := by
  obtain ⟨r,hr,h,c⟩ := realized_crit_eq R
  have e : r=([2,3,4],1) := by
    have : escapePat.getLast?=some ([2,3,4],1) := by decide
    rw [this] at hr
    exact (Option.some.inj hr).symm
  subst e
  rw [c]
  change R.chart.pins 2=_
  rw [R.low 2 (by decide)]
  change kappa _ _ (sourceIndex (S.stage+1) 2)=kappa _ _ (S.stage+2)
  unfold sourceIndex
  congr 1

/-- Realized keys outside the fixed region exist at every stage, on rail 2. -/
theorem realized_escape (H : Leveled) (n : ℕ) :
    ∃ S : State H, S.stage=n ∧ Under 2 S ∧ Realizable S ∧
      ¬ Fixed H (AppMovingSameCapNumeric.key S) ∧
      2^(pivot H S.stage) ∣ depth S.localCap := by
  obtain ⟨S0,st,cap,⟨R0⟩⟩ := init_exact H escapePat_valid
  have u0 : Under 2 S0 := by
    unfold Under railCap
    rw [st,cap]
    exact le_of_eq (congrArg (kappa (canonicalAlgebra H) generator) (by decide))
  let S := S0.future n
  let R := R0.future n
  have pt := realized_pivot_lt R
  have dv : 2^(pivot H S.stage) ∣ depth S.localCap :=
    (pow_dvd_depth_iff S.localCap pt.le).mpr (escape_crit R).ge
  refine ⟨S,by rw [State.future_stage,st,Nat.zero_add],under_future u0 n,⟨_,⟨R⟩⟩,?_,dv⟩
  intro fx
  rcases fx with f|f
  · exact absurd pt (not_lt.mpr (le_of_lt f))
  · exact (Nat.not_lt.mpr (Nat.le_of_dvd (depth_pos _) dv)) f

#print axioms realized_crit_eq
#print axioms escape_crit
#print axioms realized_escape

end LogicUnity.CrossRepo.AppMovingRealizedEscape
