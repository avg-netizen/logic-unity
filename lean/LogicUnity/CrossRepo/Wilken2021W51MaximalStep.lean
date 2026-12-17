import LogicUnity.CrossRepo.Wilken2021W50CriticalKappa

namespace LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa

noncomputable section

inductive Next where
  | kappa (index : O)
  | nu (index : O)
  deriving DecidableEq

/-- Definition 3.64, with the two ways of adjoining an index kept distinct.
The intended domain has a nonempty final row. -/
def choose (width : ℕ) (base last : O) : Option Next :=
  if base < last ∧ last ∈ range upsilon then none
  else if width = 1 then
    if base = last then none
    else if base < last ∧ IsEps last then some (.nu (segmentMu last))
    else some (.kappa (log ω (last / base)))
  else if last = 1 then none
  else if base < last ∧ IsEps last then
    if last = segmentMu base ∧ last < segmentLambda base then
      some (.kappa (segmentLambda base))
    else some (.nu (segmentMu last))
  else if last < segmentMu base then some (.kappa (rhoExt (baseΩ base) last))
  else some (.kappa (segmentLambda base))

theorem choose_none_iff (w : ℕ) (a z : O) :
    choose w a z = none ↔
      (a < z ∧ z ∈ range upsilon) ∨ (w = 1 ∧ a = z) ∨ (w ≠ 1 ∧ z = 1) := by
  unfold choose
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [or_iff_right h]
    split
    · rename_i k
      simp only [k, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      split
      · rename_i e
        simp [e]
      · rename_i e
        split <;> simp [e]
    · rename_i k
      simp only [k, false_and, false_or]
      split
      · rename_i e
        simp [k,e]
      · rename_i e
        split <;> split <;> simp [e]

def indexOf (c : IndexChain) : Option Next :=
  let n := c.rows.length
  choose (rowAt c.rows n).length (maxBase c.rows n).value (lastEnd c.rows n)

def append (r : Grid) : Next → Grid
  | .kappa x => r ++ [[x]]
  | .nu x => r.dropLast ++ [r.getLastD [] ++ [x]]

def ec (c : IndexChain) : Option Grid := (indexOf c).map (append c.rows)

private theorem split_final {r : Grid} (h : r ≠ []) :
    r.dropLast ++ [r.getLastD []] = r := by
  induction r with
  | nil => contradiction
  | cons row rows ih =>
    cases rows with
    | nil => rfl
    | cons b l =>
      change row :: ((b :: l).dropLast ++ [(b :: l).getLastD []]) = row :: b :: l
      rw [ih (by simp)]

theorem append_one {r : Grid} (h : r ≠ []) (s : Next) :
    (append r s).flatten.length = r.flatten.length + 1 := by
  cases s with
  | kappa x => simp [append]
  | nu x =>
    have eq := congrArg (List.length ∘ List.flatten) (split_final h)
    simp only [Function.comp_apply,List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.length_append] at eq
    simp only [append,List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.length_append,List.length_singleton]
    rw [← Nat.add_assoc,eq]

theorem ec_one {c : IndexChain} {r : Grid} (h : ec c = some r) :
    r.flatten.length = c.rows.flatten.length + 1 := by
  cases t : indexOf c with
  | none => simp [ec,t] at h
  | some s =>
    have q : append c.rows s = r := by simpa [ec,t] using h
    rw [← q]
    exact append_one c.nonempty s

theorem no_short_cycle {c : IndexChain} : ec c ≠ some c.rows := by
  intro e
  have eq := ec_one e
  omega

private abbrev E : O := ε_ ω

private theorem E1 : (1:O) < E := one_lt_omega0.trans (omega0_lt_epsilon ω)
private theorem Ei : E < infOp 1 :=
  LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl

def correctedStart : IndexChain := ⟨[[E,ω]],by simp,by simp⟩

theorem corrected_step : ec correctedStart = some correctedSample := by
  have hEnd : lastEnd correctedStart.rows 1 = ω :=
    tEnd_of_principal isPrincipal_add_omega0 omega0_ne_zero
  have hBase : (maxBase correctedStart.rows 1).value = E := by
    rw [maxBase]
    change (baseAt correctedStart.rows 1 2).value=E
    rw [base_previous_column _ _ _ (by decide : 1<2)]
    exact tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'
  have hMu : segmentMu E = ω :=
    (segmentMu_one_of E1 Ei).trans
    (LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl)
  have hLam : segmentLambda E = E+1 := by
    rw [segmentLambda_core Ei,baseΩ_one]
    exact LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega
  have hNo : ¬ E < ω := (omega0_lt_epsilon ω).le.not_gt
  have hStep : indexOf correctedStart = some (.kappa (E+1)) := by
    change choose 2 (maxBase correctedStart.rows 1).value (lastEnd correctedStart.rows 1) = _
    simp [choose,hBase,hEnd,hNo,hMu,hLam,one_lt_omega0.ne']
  simp [ec,hStep]
  rfl

def correctedFinal : IndexChain := ⟨correctedSample,by simp [correctedSample],
  by simp [correctedSample]⟩

private theorem Eend : tEnd E = E :=
  tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'

private theorem EplusEnd : tEnd (E+1) = 1 := by
  exact (tEnd_add E one_ne_zero).trans tEnd_one
  
theorem corrected_final_stops : ec correctedFinal = none := by
  have hI : (initialSegment correctedFinal.rows).1=0 := by
    change (upsilonSeg E).1=0
    have eq := upsilonSeg_eq_zero_iff.2 (Ei.trans_eq upsilon_one.symm)
    rw [eq]
  have hz : ¬ (candidates correctedFinal.rows 2).Nonempty := by
    rintro ⟨b,h⟩
    have q : toLex (ofLex b) ∈ candidates correctedFinal.rows 2 := h
    let c := ofLex b
    obtain ⟨row,hr,bi,bj,bv⟩ := candidate_exact.1 q
    have C : c.1=0 := by change c.1+1<2 at bi; omega
    have rowEq : row=[E,ω] := by simpa [c,C,correctedFinal,correctedSample] using hr.symm
    have D : c.2=0 := by rw [rowEq] at bj; change c.2+1<2 at bj; omega
    have bad : E≤1 := by
      change endpoint correctedFinal.rows (c.1+1) (c.2+1) ≤ endpoint correctedFinal.rows 2 1 at bv
      rw [C,D] at bv
      change tEnd E ≤ tEnd (E+1) at bv
      rwa [Eend,EplusEnd] at bv
    exact E1.not_ge bad
  have U : (unit correctedFinal.rows 2).value = 1 := by
    rw [unit_virtual hz,core_fallback_unit hI]
  have B : (maxBase correctedFinal.rows 2).value = 1 := U
  have Z : lastEnd correctedFinal.rows 2 = 1 := EplusEnd
  have index : indexOf correctedFinal = none := by
    change choose 1 (maxBase correctedFinal.rows 2).value (lastEnd correctedFinal.rows 2) = _
    rw [B,Z]
    exact (choose_none_iff _ _ _).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  simp [ec,index]
  
theorem boundary_stops : ec boundary = none := by
  have mm : (maxBase boundary.rows 1).value = 1 := by
    rw [maxBase]
    exact boundary_unit_mismatch.1
  have endp : lastEnd boundary.rows 1 = upsilon 1 := boundary_unit_mismatch.2.1
  have hN : choose 1 1 (upsilon 1) = none :=
    (choose_none_iff _ _ _).2 (Or.inl ⟨by rw [upsilon_one]; exact lt_infOp (.inl rfl),⟨1,rfl⟩⟩)
  have index : indexOf boundary = none := by
    change choose 1 (maxBase boundary.rows 1).value (lastEnd boundary.rows 1) = _
    rwa [mm,endp]
  simp [ec,index]

end
end LogicUnity.CrossRepo.Wilken2021W51MaximalStep

open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
#print axioms choose_none_iff
#print axioms append_one
#print axioms ec_one
#print axioms no_short_cycle
#print axioms corrected_step
#print axioms boundary_stops
#print axioms corrected_final_stops
