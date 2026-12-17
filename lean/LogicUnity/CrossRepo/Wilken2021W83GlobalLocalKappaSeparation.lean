import LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth

namespace LogicUnity.CrossRepo.Wilken2021W83GlobalLocalKappaSeparation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
  (kappaPrincipal kappa_equals_segment_eval localKappaPrincipal kappaCut kappa_closed_upper kappa_fixes_upsilon)
noncomputable section

private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

private theorem small_cube {t : O} (E : IsEps t) : t*(t*ω) < t^ω := by
  have tn := (zero_lt_one.trans (one_lt_of_eps E)).le
  have h : t*(t*ω) ≤ t*(t*t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (omega0_le_of_opow_self E) tn) tn
  have b : t*(t*t)=t^(3:O) := by
    rw [show (3:O)=1+(1+1) by norm_num,opow_add,opow_add,opow_one]
  exact h.trans_lt (b.symm ▸ (opow_lt_opow_iff_right (one_lt_of_eps E)).2 (natCast_lt_omega0 3))

theorem root_prefix_separation {l : O} (L : l=0 ∨ IsSuccLimit l) (n : ℕ) :
    let a := upsilon (l+(n:O)+1)
    let b := a*ω
    localKappaPrincipal l (n+1) [] b=b ∧ kappaPrincipal b=a*b ∧ b < kappaPrincipal b := by
  let a := upsilon (l+(n:O)+1)
  let b := a*ω
  let q := segPrefix l (n+1)
  have aE : IsEps a := upsilon_succ_eps _
  have ap := epsP₁₉ aE
  have wP : IsAddPrincipal (ω:O) := ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
  have bp : IsAddPrincipal b := eval_mul_principal ap wP
  have a1 := one_lt_of_eps aE
  have aw := omega0_le_of_opow_self aE
  have ab : a<b := (mul_one a).symm.trans_lt ((mul_lt_mul_iff_of_pos_left ap.2.bot_lt).2 one_lt_omega0)
  have be : ω^(a+1)=b := by rw [opow_add,aE,opow_one]
  have prod : ω^(a+(a+1))=a*b := by rw [opow_add,aE,be]
  have bc : b < a*b := by
    have h : a+1 < a+(a+1) := by
      rw [← add_assoc]
      exact ((add_lt_add_iff_left a).2 a1).trans (lt_add_one _)
    calc
      b = ω^(a+1) := be.symm
      _ < ω^(a+(a+1)) := (opow_lt_opow_iff_right one_lt_omega0).2 h
      _ = a*b := prod
  have hlast : evalLast q=a := by simp [q,segPrefix,evalLast,a]
  have qa : ev q=a := by
    have h := kappa_closed_upper L n
    change ev (segPrefix l n ++ [a]) = kappaPrincipal a at h
    rw [kappa_fixes_upsilon] at h
    simpa [q,segPrefix] using h
  have bfac : mnfFactors b=[a,ω] := by
    apply mnf_unique (mnf_normal b)
    · refine ⟨by simp [aw],?_⟩
      intro t ht
      simp at ht
      rcases ht with rfl|rfl
      · exact ⟨epsMult₁₉ aE,ap⟩
      · exact ⟨⟨isPrincipal_mul_omega0,one_lt_omega0⟩,wP⟩
    · simp [mnf_prod bp,b]
  have eb : 1+a=a := by
    have h : (1:O) < ω^a := aE.symm ▸ a1
    exact aE ▸ add_omega0_opow h
  have cut : kappaCut l (n+1) [] b=q := by
    have eb' : 1+upsilon (l+((n+1:ℕ):O))=a := by simpa [Nat.cast_succ,add_assoc,a] using eb
    unfold kappaCut
    simp only [ne_eq,not_true_eq_false,and_false,if_false,List.takeWhile_nil,List.append_nil]
    rw [eb',if_pos ab]
  have bl : b < infOp a :=
    (epsMult₁₉ (opow_infOp (.inr aE))).1 (lt_infOp (.inr aE)) (aw.trans_lt (lt_infOp (.inr aE)))
  have prodl : a*b < infOp a := (epsMult₁₉ (opow_infOp (.inr aE))).1 (lt_infOp (.inr aE)) bl
  have up : infOp a=upsilon (l+((n+1:ℕ):O)+1) := by
    rw [Nat.cast_succ,← add_assoc,upsilon_add_one,max_eq_left a1.le]
  have aa : upsilon (l+((n+1:ℕ):O))=a := by simp [a,Nat.cast_succ,add_assoc]
  have seg : upsilonSeg (a*b)=(l,n+1) := upsilonSeg_unique L
    (aa.symm ▸ ab.le.trans bc.le) (prodl.trans_eq up)
  have ts : tsExt (a*b)=q++[b] := by
    unfold tsExt
    rw [seg]
    simp only [Nat.succ_ne_zero,if_false]
    rw [aa,if_neg (ab.trans bc).ne',if_pos (small_cube aE),Ordinal.mul_div_cancel _ ap.2]
  have G : kappaPrincipal b=a*b := by
    rw [kappa_equals_segment_eval (m := n+1) L bp (aa.symm ▸ ab) (bl.trans_eq up).le]
    change ev (q++[b])=a*b
    rw [← ts]
    exact (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (eval_mul_principal ap bp)
  change localKappaPrincipal l (n+1) [] b=b ∧ kappaPrincipal b=a*b ∧ b < kappaPrincipal b
  refine ⟨?_,G,bc.trans_eq G.symm⟩
  have qne : q≠[] := by simp [q,segPrefix]
  simp [localKappaPrincipal,cut,qne,mnfHead,mnfTail,bfac,hlast,qa,b]

end
end LogicUnity.CrossRepo.Wilken2021W83GlobalLocalKappaSeparation
open LogicUnity.CrossRepo.Wilken2021W83GlobalLocalKappaSeparation
#print axioms root_prefix_separation
