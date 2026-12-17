import LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity

namespace LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase floorBase_cover floorBase_IsE1)
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (log_notzero)
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor (max_root)
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial (rho_positive)
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
noncomputable section

theorem lambda_bounds {a : O} (e : IsEps a) (N : ¬ IsLimitUpsilonRoot a) :
    a ≤ segmentLambda a ∧ segmentLambda a ≤ infOp a := by
  by_cases root : a ∈ range upsilon
  · obtain ⟨i,rfl⟩ := eps_root_is_successor e N root
    rw [segmentLambda_endpoint]
    exact ⟨(lt_infOp (.inr e)).le,le_rfl⟩
  · let τ := floorBase a
    have E := floorBase_IsE1 a
    have l : τ<a := max_lt ((upsilonSeg_spec a).2.1.lt_of_ne (fun h => root ⟨_,h⟩)) (one_lt_of_eps e)
    have I := floorBase_cover a
    have T := evalTheta E (epsP₁₉ e) l.le I
    have D := epsilon_delta_ne_zero E e l T
    have H := lemma_3_14c (baseLadder E) (baseLadder (.inr e)) (baseΩ_zero a) T D
    have L : a ≤ lambdaOp (baseΩ τ) (baseΩ a) a := by
      by_cases μ : muOp (baseΩ τ) (baseΩ a) a < a
      · exact (H.1 μ).1
      · exact (H.2 (le_of_not_gt μ) a e).1 (le_of_not_gt μ)
    exact ⟨by rw [segmentLambda,if_neg (fun ⟨i,e⟩ => root ⟨i+1,e.symm⟩)]; exact L,
      (interior_mu_lambda_lt e root).2.le⟩

theorem unit_is_E1 {g : Grid} (N : NuRegularRows g) {i : ℕ} (I : i ≤ g.length) :
    IsE1 (unit g i).value := by
  by_cases M : (candidates g i).Nonempty
  · obtain ⟨a,⟨r,R,li,lj,V⟩,_,_,eq⟩ := unit_max M
    have H : rowAt g (a.1+1)=r := by simp [rowAt,R]
    exact .inr (eq.symm ▸ (edge_current N (by omega : 1 ≤ a.1+1) (li.le.trans I)
      (by omega : 1 ≤ a.2+1) (H.symm ▸ lj)).1)
  · rw [unit_virtual M,fallback]
    split
    · rw [← max_root]; exact isE1_max (upsilon_zero_or_eps _)
    · rw [← max_root]; exact isE1_max (upsilon_zero_or_eps _)

theorem choose_kappa_data {a b y : O} {w : ℕ} (H : choose w a b=some (.kappa y)) :
    (w=1 ∧ a ≠ b ∧ y=log ω (b/a)) ∨ (w ≠ 1 ∧ b ≠ 1 ∧
      (y=segmentLambda a ∨ b < segmentMu a ∧ y=rhoExt (baseΩ a) b)) := by
  by_cases R : a < b ∧ b ∈ range upsilon
  · simp [choose,R] at H
  unfold choose at H
  rw [if_neg R] at H
  by_cases w1 : w=1
  · rw [if_pos w1] at H
    by_cases ab : a=b
    · simp [ab] at H
    rw [if_neg ab] at H
    by_cases E : a < b ∧ IsEps b
    · simp [E] at H
    rw [if_neg E] at H
    exact .inl ⟨w1,ab,(Next.kappa.inj (Option.some.inj H)).symm⟩
  · rw [if_neg w1] at H
    by_cases b1 : b=1
    · simp [b1] at H
    rw [if_neg b1] at H
    apply Or.inr
    refine ⟨w1,b1,?_⟩
    by_cases E : a < b ∧ IsEps b
    · rw [if_pos E] at H
      by_cases st : b=segmentMu a ∧ b < segmentLambda a
      · rw [if_pos st] at H
        exact .inl (Next.kappa.inj (Option.some.inj H)).symm
      · rw [if_neg st] at H
        cases H
    · rw [if_neg E] at H
      by_cases low : b < segmentMu a
      · rw [if_pos low] at H
        exact .inr ⟨low,(Next.kappa.inj (Option.some.inj H)).symm⟩
      · rw [if_neg low] at H
        exact .inl (Next.kappa.inj (Option.some.inj H)).symm

theorem kappa_positive_countable (c : IndexChain) (G : GuardedRegular c) (nz : c.rows ≠ [[0]])
    {y : O} (S : indexOf c=some (.kappa y)) : y ≠ 0 ∧ y < ω₁ := by
  obtain ⟨K,M,ct⟩ := G
  have D := good_regular c K nz
  let g := c.rows
  let i := g.length
  let r := rowAt g i
  let w := r.length
  let a := (maxBase g i).value
  let b := lastEnd g i
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have R := row_lookup (g := g) il (by rfl : i ≤ g.length)
  have rm : r∈g := List.mem_of_getElem? R
  have rn := c.nonemptyRow r rm
  have wp : 0 < w := List.length_pos_iff.2 rn
  have raw : r.getLastD 0∈r := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast rn]
    exact List.getLast_mem rn
  have bn := D.pos r rm _ raw
  have bp : IsAddPrincipal b := tEnd_spec bn
  have bc : b < ω₁ := (tEnd_le bn).trans_lt (ct r rm _ raw)
  have choice : choose w a b=some (.kappa y) := S
  rcases choose_kappa_data choice with ⟨one,ne,Y⟩ | ⟨wide,b1,Y⟩
  · obtain ⟨u,rU⟩ := List.length_eq_one_iff.1 one
    let p := g.dropLast
    have sh : g=p++[[u]] := by
      have E : g=p++[r] := by
        rw [show r=g.getLast c.nonempty by
          unfold r rowAt
          rw [← List.getLast?_eq_getElem?,List.getLast?_eq_some_getLast c.nonempty]; rfl]
        exact (List.dropLast_append_getLast c.nonempty).symm
      rw [E,rU]
    have i' : i=p.length+1 := by change g.length=_; rw [sh]; simp
    have aa : a=(unit g i).value := by
      change (baseAt g i w).value=_
      rw [one]; rfl
    have bU : b=tEnd u := by unfold b lastEnd; change tEnd (r.getLastD 0)=_; rw [rU]; rfl
    have ab : a < b := by
      refine (show a ≤ b from ?_).lt_of_ne ne
      rw [aa,bU,i',sh]
      exact unit_le_initial_singleton p u (sh ▸ D)
    have A : IsAddPrincipal a := by
      rw [aa]
      rcases unit_is_E1 K.1 (by rfl : i ≤ g.length) with h | h
      · rw [h]; exact ⟨isPrincipal_add_one,one_ne_zero⟩
      · exact epsP₁₉ h
    rw [Y]
    have B : b/a ≤ b := Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le
      (one_le_iff_pos.2 A.2.bot_lt))
    exact ⟨log_notzero A bp ab,((log_le_self _ _).trans B).trans_lt bc⟩
  · have W : 1 < w := by omega
    have ap := wide_base_eps K.1 il (by rfl : i ≤ g.length) W
    let j := w-1
    have J : 1 ≤ j := by omega
    have J' : j < (rowAt g i).length := by change j<w; omega
    have E : a=endpoint g i j := by
      change (baseAt g i w).value=_
      rw [base_previous_column _ _ _ W]
    have ac : a < ω₁ := by
      rw [E,endpoint,nth_current il (by rfl) J J'.le]
      exact (tEnd_le (D.pos r rm _ (List.getElem_mem _))).trans_lt (ct r rm _ (List.getElem_mem _))
    have guard : ¬ IsLimitUpsilonRoot a := E.symm ▸ M i j il le_rfl J J'
    have lam := lambda_bounds ap guard
    have yc : segmentLambda a < ω₁ := lam.2.trans_lt (infOp_lt_omega1 (.inr ap) ac)
    rcases Y with eq | ⟨low,eq⟩
    · rw [eq]
      exact ⟨((epsP₁₉ ap).2.bot_lt.trans_le lam.1).ne',yc⟩
    · have L := low.trans_le (segmentMu_le_inf ap guard)
      have bgt := (one_le_iff_pos.2 bp.2.bot_lt).lt_of_ne (Ne.symm b1)
      have T := tailCritical_global (z := b) ap guard
      rw [show globalLambda a=segmentLambda a from dif_neg guard,tailCritical,if_pos low] at T
      have Q : rhoExt (baseΩ a) b ≤ segmentLambda a := by
        apply Order.lt_add_one_iff.1
        apply lt_of_lt_of_le _ T
        split
        · exact lt_add_of_pos_right _ (epsP₁₉ ap).2.bot_lt
        · exact lt_add_one _
      rw [eq]
      exact ⟨(rho_positive ap bp bgt L).ne',Q.trans_lt yc⟩

theorem guarded_kappa_extension (c c' : IndexChain) (G : GuardedRegular c)
    (nz : c.rows ≠ [[0]]) {y : O} (step : indexOf c=some (.kappa y))
    (shape : c'.rows=c.rows++[[y]]) : GuardedRegular c' := by
  obtain ⟨yn,yc⟩ := kappa_positive_countable c G nz step
  refine ⟨kappa_full_regular c c' G.1 G.2.1 nz yn step shape,?_,?_⟩
  · intro i j P I J H
    by_cases l : i ≤ c.rows.length
    · rw [shape,rowAt_append [[y]] P l] at H
      rw [shape,endpoint_old_append [[y]] P l]
      exact G.2.1 i j P l J H
    · have E : i=c.rows.length+1 := by simp [shape] at I; omega
      rw [E,shape] at H
      simp [rowAt] at H
      omega
  · intro r h a m
    rw [shape] at h
    rcases List.mem_append.1 h with h | h
    · exact G.2.2 r h a m
    · have E : r=[y] := List.mem_singleton.1 h
      rw [E] at m
      exact (List.mem_singleton.1 m).symm ▸ yc

theorem guarded_step_closure (c c' : IndexChain) (G : GuardedRegular c)
    (nz : c.rows ≠ [[0]]) (step : ec c=some c'.rows) : GuardedRegular c' := by
  unfold ec at step
  cases H : indexOf c with
  | none => simp [H] at step
  | some n =>
    have E : append c.rows n=c'.rows := by simpa [H] using step
    cases n with
    | kappa y => exact guarded_kappa_extension c c' G nz H E.symm
    | nu y => exact guarded_nu_extension c c' G nz H E.symm
end
end LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
#print axioms lambda_bounds
#print axioms kappa_positive_countable
#print axioms guarded_kappa_extension
#print axioms guarded_step_closure
