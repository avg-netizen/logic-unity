import LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
import LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints

namespace LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth (Stack global_one)
open LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth (local_lambda_value)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu fullNu_successor depthOffset dualAt queried)

noncomputable section

def nuDepth (a z v : O) (κ dp : O → O) : O :=
  let p := rhoExt (baseΩ a) z
  κ p + dp p + (1-chiExt (baseΩ a) z : ℕ) * v

/-- Def. 3.79, with the undefined μ case and out-of-range case kept separate
from a genuine zero depth. The depth reference rs is not ers. -/
def chainDepth (ops : Operators) (dp : List O → O → O) (r : Grid) : Option O :=
  let i := r.length
  let w := (rowAt r i).length
  let s := rs r i (w-1)
  let z := lastEnd r i
  let a := (maxBase r i).value
  if w≤1 then some (dp s z)
  else match guardedMu a with
  | none => none
  | some mu =>
    if z< mu then some (nuDepth a z (tailValue ops r i (w-1)) (ops.kappa s) (dp s))
    else if z=mu then
      some (ops.kappa s (globalLambda a) + dp s (globalLambda a))
    else none

def coreDepth (r : Grid) : Option O :=
  chainDepth coreOps (fun s a => (corePair s a).2) r

theorem logend_end_eq {x : O} (h : x≠0) : logend (tEnd x)=logend x := by
  have p := tEnd_spec h
  unfold logend
  rw [if_neg p.2,if_neg h]
  change log ω (tEnd (tEnd x))= log ω (tEnd x)
  rw [tEnd_of_principal p.1 p.2]

theorem nuDepth_end_eq {a g : O} (e : IsE1 a) (hg : g≠0)
    (lt : g < infOp a) (v : O) (κ dp : O → O) :
    nuDepth a (tEnd g) v κ dp = nuDepth a g v κ dp := by
  have b : tEnd g < oneInf (baseΩ a) := (tEnd_le hg).trans_lt lt
  unfold nuDepth
  rw [rhoExt_of_ne b.ne,rhoExt_of_ne lt.ne,chiExt_of_ne b.ne,chiExt_of_ne lt.ne,
    ← chi_tEnd (baseLadder e) hg]
  simp only [rhoOp,logend_end_eq hg]

/-- The local arithmetic content of Lemma 3.80(1) holds for every
nonzero last ν index below the relative infinity, not just principal indices. -/
theorem nu_succ_add_depth {a g : O} (e : IsE1 a) (hg : g≠0) (lt : g< infOp a)
    (s : List O) (κ dp : O → O) :
    fullNu s a κ dp (g+1)=fullNu s a κ dp g +
      nuDepth a (tEnd g) (LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO s) κ dp := by
  rw [fullNu_successor,nuDepth_end_eq e hg lt]
  simp only [depthOffset,dualAt,queried,nuDepth,add_assoc]

private abbrev E : O := ε_ ω
private theorem Ei : E< infOp 1 :=
  LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl
private theorem E1 : (1:O)< E := one_lt_omega0.trans (omega0_lt_epsilon ω)
private theorem Eend : tEnd E=E :=
  tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'

theorem rs_core_first (r : Grid) (h : (initialSegment r).1=0) (j : ℕ) :
    rs r 1 j = rowRefs r 1 j := by
  have hn : ¬(candidates r 1).Nonempty := by
    rintro ⟨b,h⟩
    have p : toLex (ofLex b)∈candidates r 1 := h
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 p
    omega
  have w : (unit r 1).address.2=0 := by
    rw [unit_virtual hn,core_fallback_unit h]
  rw [rs_virtual _ le_rfl _ w]
  simp [virtualRefs,core_no_segment_marks h]

private theorem epsCoreSeg : upsilonSeg E=(0,0) :=
  upsilonSeg_eq_zero_iff.2 (Ei.trans_eq upsilon_one.symm)

private theorem lambdaE : globalLambda E=E+1 := by
  rw [globalLambda_core Ei,segmentLambda_core Ei,baseΩ_one]
  exact LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega

private theorem muE : guardedMu E=some ω := by
  have ne : ¬ IsLimitUpsilonRoot E := by
    rintro ⟨i,h,e⟩
    have h1 : (1:O)≤ i := Order.one_le_iff_pos.2 h.bot_lt
    exact (Ei.trans_eq upsilon_one.symm).not_ge (e.symm ▸ upsilon_strictMono.monotone h1)
  rw [guardedMu,if_pos ⟨omega0_opow_epsilon _,ne⟩,
    segmentMu_one_of E1 Ei,LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl]

private theorem lambda_pair : corePair [E] (E+1)=(E+1,0) := by
  have lc : (stackOf [E]).Legal := ⟨trivial,omega0_opow_epsilon _,E1,Ei,Ei.le,Ei.le⟩
  have ep : IsEps (infOp (1:O)) := opow_infOp (.inl rfl)
  have hi : E+1 < infOp (stackOf [E]).base :=
    (principal_of_eps ep Ei (lt_infOp (.inl rfl))).trans_eq (Stack.shared_inf lc).symm
  have cap : (stackOf [E]).cap=E+1 := by
    change lambdaOp (baseΩ 1) (baseΩ E) E=_
    rw [baseΩ_one]
    exact LogicUnity.CrossRepo.Wilken2021W32IotaMeasure.lambda_eps_omega
  rw [corePair,dif_pos ⟨lc,by rw [cap],hi⟩]
  exact local_lambda_value _ rfl rfl

theorem corrected_anchor_depth : coreDepth correctedStart.rows=some (E+1) := by
  have seg : (initialSegment correctedStart.rows).1=0 := congrArg Prod.fst epsCoreSeg
  have ref : rs correctedStart.rows 1 1=[E] := by
    rw [rs_core_first _ seg]
    change [tEnd E]=[E]
    rw [Eend]
  have b : (maxBase correctedStart.rows 1).value=E := by
    rw [maxBase]
    change (baseAt correctedStart.rows 1 2).value=E
    rw [base_previous_column _ _ _ (by decide : 1<2)]
    exact Eend
  have l : lastEnd correctedStart.rows 1=ω :=
    tEnd_of_principal isPrincipal_add_omega0 omega0_ne_zero
  have len : correctedStart.rows.length=1 := rfl
  have width : (rowAt correctedStart.rows 1).length=2 := rfl
  unfold coreDepth chainDepth
  rw [len]
  dsimp only
  rw [width,if_neg (by decide : ¬ (2:ℕ)≤1),b,muE]
  dsimp only
  rw [l,if_neg (lt_irrefl (ω:O)),if_pos rfl,lambdaE]
  change some (coreOps.kappa (rs correctedStart.rows 1 1) (E+1) +
    (corePair (rs correctedStart.rows 1 1) (E+1)).2)=_
  rw [ref]
  change some ((corePair [E] (E+1)).1+(corePair [E] (E+1)).2)=_
  simp [lambda_pair]

theorem corrected_terminal_depth : coreDepth correctedFinal.rows=some 0 := by
  have seg : (initialSegment correctedFinal.rows).1=0 := congrArg Prod.fst epsCoreSeg
  have l : lastEnd correctedFinal.rows 2=1 := (tEnd_add E one_ne_zero).trans tEnd_one
  have none : ¬(candidates correctedFinal.rows 2).Nonempty := by
    rintro ⟨b,h⟩
    have P : toLex (ofLex b)∈candidates correctedFinal.rows 2 := h
    let c := ofLex b
    obtain ⟨row,rr,ri,cj,ends⟩ := candidate_exact.1 P
    have cz : c.1=0 := by change c.1+1<2 at ri; omega
    have eq : row=[E,ω] := by simpa [c,cz,correctedFinal,correctedSample] using rr.symm
    have dz : c.2=0 := by rw [eq] at cj; change c.2+1<2 at cj; omega
    change endpoint correctedFinal.rows (c.1+1) (c.2+1)≤ endpoint correctedFinal.rows 2 1 at ends
    rw [cz,dz] at ends
    change tEnd E≤ tEnd (E+1) at ends
    have h1 : tEnd (E+1)=1 := l
    rw [Eend,h1] at ends
    exact E1.not_ge ends
  have u : (unit correctedFinal.rows 2).address.2=0 := by
    rw [unit_virtual none,core_fallback_unit seg]
  have ref : rs correctedFinal.rows 2 0=[] := by
    rw [rs_virtual _ (by omega) _ u]
    simp [virtualRefs,core_no_segment_marks seg,rowRefs]
  have oneI : (1:O)< infOp 1 := lt_infOp (.inl rfl)
  have len : correctedFinal.rows.length=2 := rfl
  have width : (rowAt correctedFinal.rows 2).length=1 := rfl
  unfold coreDepth chainDepth
  rw [len]
  dsimp only
  rw [width,if_pos le_rfl]
  change some (corePair (rs correctedFinal.rows 2 0) (lastEnd correctedFinal.rows 2)).2 = _
  rw [ref,l,corePair,dif_pos (show CoreKappaScope [] 1 from ⟨trivial,oneI.le,oneI⟩)]
  change some ((LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth.global 1 oneI).2)=_
  rw [global_one]

theorem corrected_anchor_value : value coreOps correctedStart.rows=E*ω := by
  have seg : (initialSegment correctedStart.rows).1=0 := congrArg Prod.fst epsCoreSeg
  have rs1 : rs correctedStart.rows 1 1=[E] := by
    rw [rs_core_first _ seg]
    change [tEnd E]=[E]
    rw [Eend]
  have es : ers correctedStart.rows 1 2=[E] :=
    (ers_row_entry _ le_rfl le_rfl).trans rs1
  have h1 : indexValue coreOps correctedStart.rows 1 1 =
      indexValue coreOps correctedSample 1 1 := rfl
  have h2 : tailValue coreOps correctedStart.rows 1 1 =
      tailValue coreOps correctedSample 1 1 := rfl
  have h3 : indexValue coreOps correctedStart.rows 1 2 =
      indexValue coreOps correctedSample 1 2 := by
    unfold indexValue evalArgument
    rw [es,corrected_ref_triplet.2.1]
    rfl
  have ⟨a,b,c,_⟩ := corrected_evaluated_arguments
  change valueAt coreOps correctedStart.rows 1 2=_
  rw [valueAt]
  change valueAt coreOps correctedStart.rows 1 1 +
    (indexValue coreOps correctedStart.rows 1 2-tailValue coreOps correctedStart.rows 1 1)=_
  rw [valueAt,valueAt]
  simp only [zero_add,h1,h2,h3,a,b,c]
  exact Ordinal.add_sub_cancel_of_le (le_mul_of_one_le_right bot_le one_lt_omega0.le)

theorem corrected_depth_transfer :
    (fun d => value coreOps correctedStart.rows+d) <$> coreDepth correctedStart.rows =
    (fun d => value coreOps correctedFinal.rows+d) <$> coreDepth correctedFinal.rows := by
  rw [corrected_anchor_depth,corrected_terminal_depth,corrected_anchor_value]
  change some (E*ω+(E+1))=some (value coreOps correctedSample+0)
  rw [add_zero,corrected_chain_value,mul_add_one,add_assoc]

end
end LogicUnity.CrossRepo.Wilken2021W63TrackingDepth

open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
#print axioms logend_end_eq
#print axioms nuDepth_end_eq
#print axioms nu_succ_add_depth
#print axioms rs_core_first
#print axioms corrected_anchor_depth
#print axioms corrected_terminal_depth
#print axioms corrected_anchor_value
#print axioms corrected_depth_transfer
