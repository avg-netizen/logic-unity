import LogicUnity.CrossRepo.Wilken2021W49UnitsBases
import LogicUnity.CrossRepo.Wilken2021W32IotaMeasure
import LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda

namespace LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand (eps_lt_inf mu_band)
noncomputable section
set_option maxHeartbeats 500000

/-- At a successor υ endpoint the extended λ value is its own infinity.
In the interior use the preceding half-open segment's base. -/
def segmentLambda (a : O) : O :=
  if ∃ i, a=upsilon (i+1) then infOp a
  else lambdaOp (baseΩ (floorBase a)) (baseΩ a) a

theorem segmentLambda_endpoint (i : O) : segmentLambda (upsilon (i+1))=infOp (upsilon (i+1)) :=
  if_pos ⟨i,rfl⟩

theorem segmentLambda_core {a : O} (h : a < infOp 1) :
    segmentLambda a=lambdaOp (baseΩ 1) (baseΩ a) a := by
  have seg : upsilonSeg a=(0,0) := upsilonSeg_eq_zero_iff.2 (h.trans_eq upsilon_one.symm)
  have ne : ¬∃ i, a=upsilon (i+1) := by
    rintro ⟨i,rfl⟩
    have k : upsilon 1 ≤ upsilon (i+1) := upsilon_strictMono.monotone le_add_self
    exact (h.trans_eq upsilon_one.symm).not_ge k
  simp [segmentLambda,ne,floorBase,seg,upsilon_zero]

def tailCritical (a z : O) : O :=
  if z < segmentMu a then
    if chiExt (baseΩ a) z=0 then rhoExt (baseΩ a) z+a else rhoExt (baseΩ a) z+1
  else segmentLambda a+1

def rowAt (r : Grid) (i : ℕ) : List O := r[i-1]?.getD []

def lastEnd (r : Grid) (i : ℕ) : O := tEnd ((rowAt r i).getLastD 0)

def critical (r : Grid) (i : ℕ) : O :=
  if (rowAt r i).length≤1 then log ω (endpoint r i 1 / (unit r i).value)+1
  else tailCritical (maxBase r i).value (lastEnd r i)

def KappaRegularRows (r : Grid) : Prop :=
  (∀ i, 1≤ i → i≤ r.length → 1<(rowAt r i).length → (unit r i).value< endpoint r i 1) ∧
  (∀ i, 1≤ i → i< r.length → nth r (i+1) 1 < critical r i ∧
    ((maxBase r i).value< lastEnd r i → IsEps (lastEnd r i) →
      nth r (i+1) 1≠lastEnd r i))

def KappaNuUpsilon (c : IndexChain) : Prop := NuRegularRows c.rows ∧ Segmented c ∧ KappaRegularRows c.rows

private theorem tail_bound_of (a z : O)
    (lo : z < segmentMu a → rhoExt (baseΩ a) z≤ segmentLambda a)
    (hi : z < segmentMu a → chiExt (baseΩ a) z=0 → rhoExt (baseΩ a) z+a≤ segmentLambda a) :
    tailCritical a z≤ segmentLambda a+1 := by
  unfold tailCritical
  split
  · rename_i t
    split
    · rename_i s
      exact (hi t s).trans le_self_add
    · exact add_le_add_left (lo t) (1:O)
  · exact le_rfl

theorem tailCritical_core {a z : O} (e : IsEps a) (h1 : 1< a) (h : a < infOp 1) :
    tailCritical a z≤ segmentLambda a+1 := by
  have h0 : IsE1 (1:O) := .inl rfl
  let L := baseLadder h0
  let A := baseLadder (.inr e)
  have T := evalTheta h0 (epsP₁₉ e) h1.le h
  have d := epsilon_delta_ne_zero h0 e h1 T
  have b := lemma_3_14b L A (baseΩ_zero a) T d
  have m := (lemma_3_7_bounds L A (baseΩ_zero a) T d).2
  have μ := segmentMu_one_of h1 h
  have lam := segmentLambda_core h
  apply tail_bound_of
  · intro hz
    rw [μ] at hz
    have j : z< oneInf (baseΩ a) := hz.trans m
    rw [rhoExt_of_ne j.ne,lam]
    exact b.1 _ hz.le
  · intro hz zz
    rw [μ] at hz
    have j : z< oneInf (baseΩ a) := hz.trans m
    rw [rhoExt_of_ne j.ne,lam]
    rw [chiExt_of_ne j.ne] at zz
    exact b.2 _ hz zz

private theorem endpoint_rho_bound {a z : O} (e : IsE1 a) (h : z < infOp a) :
    rhoExt (baseΩ a) z + a < infOp a := by
  have I : IsEps (infOp a) := opow_infOp e
  have mulP : IsPrincipal (· * ·) (infOp a) := (epsMult₁₉ I).1
  have addP : IsPrincipal (· + ·) (infOp a) := principal_of_eps I
  have al : a < infOp a := lt_infOp e
  have g : logend z < infOp a := (logend_le_self z).trans_lt h
  have p : a * logend z < infOp a := mulP al g
  have h' : z < oneInf (baseΩ a) := h
  have b : rhoExt (baseΩ a) z < infOp a := by
    rw [rhoExt_of_ne h'.ne]
    exact (lemma_3_12 (Ω := baseΩ a) z).trans_lt p
  exact addP b al

theorem tailCritical_endpoint (i : O) (z : O) :
    tailCritical (upsilon (i+1)) z≤segmentLambda (upsilon (i+1))+1 := by
  let a := upsilon (i+1)
  change tailCritical a z≤segmentLambda a+1
  have e : IsE1 a := .inr (upsilon_succ_eps i)
  have m : segmentMu a=infOp a := by
    change segmentMu (upsilon (i+1))=infOp (upsilon (i+1))
    rw [segmentMu_endpoint,upsilon_add_one]
    rw [max_eq_left (one_lt_of_eps (upsilon_succ_eps i)).le]
  have lam : segmentLambda a=infOp a := segmentLambda_endpoint i
  apply tail_bound_of
  · intro hz
    rw [m] at hz
    rw [lam]
    have b : rhoExt (baseΩ a) z ≤ rhoExt (baseΩ a) z + a := le_self_add
    exact b.trans (endpoint_rho_bound e hz).le
  · intro hz _
    rw [m] at hz
    rw [lam]
    exact (endpoint_rho_bound e hz).le

theorem critical_singleton_bound {r : Grid} {i : ℕ} {x : O}
    (hm : (rowAt r i).length≤1) (h1 : 1≤(unit r i).value) (h : x< critical r i) :
    x≤ endpoint r i 1 := by
  rw [critical,if_pos hm] at h
  have q : endpoint r i 1 / (unit r i).value≤ endpoint r i 1 :=
    Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le h1)
  exact (Order.lt_add_one_iff.1 h).trans ((log_le_self _ _).trans q)

/-! The right-endpoint exception to the half-open same-segment remark. -/

def boundary : IndexChain := ⟨[[upsilon 1]],by simp,by simp⟩

private theorem upsilon1_seg : upsilonSeg (upsilon 1)=(0,1) := by
  refine upsilonSeg_unique (.inl rfl) ?_ ?_
  · simp
  · simp only [Nat.cast_one,zero_add]
    exact upsilon_strictMono (lt_add_one 1)

theorem boundary_valid : NuRegularRows boundary.rows ∧ Segmented boundary := by
  have l : (initialSegment boundary.rows).1=0 := by
    change (upsilonSeg (upsilon 1)).1=0
    rw [upsilon1_seg]
  constructor
  · intro row hr
    have eq : row=[upsilon 1] := by simpa [boundary] using hr
    simp [eq]
  · unfold Segmented
    refine ⟨?_,?_,fun _ => ⟨upsilon 1,rfl⟩,?_,?_,?_⟩
    · rw [l,upsilon_zero]; exact zero_le
    · change upsilon 1≤ upsilon ((initialSegment boundary.rows).1+1)
      rw [l,zero_add]
    · right
      simp only [boundary,List.mem_singleton,forall_eq,upsilon_one]
      exact (zero_lt_one.trans (lt_infOp (.inl rfl))).ne'
    · simp [boundary,headSegments]
    · simp [boundary,assoc,headSegments]

theorem boundary_unit_mismatch :
    (unit boundary.rows 1).value=1 ∧ endpoint boundary.rows 1 1=upsilon 1 ∧
    upsilonSeg (unit boundary.rows 1).value≠upsilonSeg (endpoint boundary.rows 1 1) := by
  have l : (initialSegment boundary.rows).1=0 := by
    change (upsilonSeg (upsilon 1)).1=0
    rw [upsilon1_seg]
  have no : ¬(candidates boundary.rows 1).Nonempty := by
    rintro ⟨b,h⟩
    have q : toLex (ofLex b)∈candidates boundary.rows 1 := h
    obtain ⟨r,R,w,_,_⟩ := candidate_exact.1 q
    omega
  have u : (unit boundary.rows 1).value=1 := by rw [unit_virtual no,core_fallback_unit l]
  have e : endpoint boundary.rows 1 1=upsilon 1 := by
    change tEnd (upsilon 1)=upsilon 1
    exact tEnd_of_principal (principal_of_eps (by simpa using upsilon_succ_eps (0:O)))
      ((zero_lt_one.trans (by simpa [upsilon_one] using lt_infOp (.inl (rfl : (1:O)=1)))).ne')
  have one : upsilonSeg (1:O)=(0,0) :=
    upsilonSeg_eq_zero_iff.2 ((lt_infOp (.inl (rfl : (1:O)=1))).trans_eq upsilon_one.symm)
  exact ⟨u,e,by rw [u,e,one,upsilon1_seg]; intro h; exact Nat.zero_ne_one (congrArg Prod.snd h)⟩

/-! The corrected base-change example's κ-critical cut. -/
private abbrev E : O := ε_ ω
def correctedSample : Grid := [[E,ω],[E+1]]

private theorem Ei : E < infOp 1 :=
  LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl

private theorem E1 : (1:O)< E := one_lt_omega0.trans (omega0_lt_epsilon ω)

theorem corrected_first_critical : critical correctedSample 1=E+1+1 := by
  have Eend : tEnd E=E := tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'
  have Ωend : tEnd (ω:O)=ω := tEnd_of_principal isPrincipal_add_omega0 omega0_ne_zero
  have base : (maxBase correctedSample 1).value=E := by
    rw [maxBase]
    change (baseAt correctedSample 1 2).value=E
    rw [base_previous_column _ _ _ (by decide : 1<2)]
    exact Eend
  have l : lastEnd correctedSample 1=ω := Ωend
  have muE : segmentMu E=ω :=
    (segmentMu_one_of E1 Ei).trans (LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl)
  have lam : segmentLambda E=E+1 := by
    rw [segmentLambda_core Ei,baseΩ_one]
    exact LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega
  unfold critical
  rw [if_neg (by decide : ¬ (rowAt correctedSample 1).length≤1),base,l,tailCritical,muE,if_neg (lt_irrefl _),lam]

theorem corrected_next_cut :
    nth correctedSample 2 1 < critical correctedSample 1 ∧
    ¬ ((maxBase correctedSample 1).value< lastEnd correctedSample 1) := by
  constructor
  · rw [corrected_first_critical]
    exact lt_add_one (E+1)
  · have e : tEnd E=E := tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'
    have l : lastEnd correctedSample 1=ω := tEnd_of_principal isPrincipal_add_omega0 omega0_ne_zero
    rw [l,maxBase]
    change ¬ (baseAt correctedSample 1 2).value<ω
    rw [base_previous_column _ _ _ (by decide : 1<2)]
    change ¬ tEnd E<ω
    rw [e]
    exact (omega0_lt_epsilon ω).le.not_gt

end
end LogicUnity.CrossRepo.Wilken2021W50CriticalKappa

open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
#print axioms segmentLambda_core
#print axioms tailCritical_core
#print axioms tailCritical_endpoint
#print axioms critical_singleton_bound
#print axioms boundary_valid
#print axioms boundary_unit_mismatch
#print axioms corrected_first_critical
#print axioms corrected_next_cut
