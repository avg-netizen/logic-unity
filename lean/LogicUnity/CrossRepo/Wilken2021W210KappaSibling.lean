import LogicUnity.CrossRepo.Wilken2021W209RejectedNuSibling
namespace LogicUnity.CrossRepo.Wilken2021W210KappaSibling
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (nextRows nextRows_eq_ec)
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower (operator_nu_strict_base)
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored ceiling)
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization (stack_mu)
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier

open LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment (tsExt_bounded)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixed_kappa_global)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain

open LogicUnity.CrossRepo.Wilken2021W209RejectedNuSibling
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
noncomputable section

private theorem segment_one_min (s : Segment) : segLE (upsilonSeg 1) s := by
  have one : (1:O) < upsilon 1 := by rw [upsilon_one]; exact lt_infOp (.inl rfl)
  rw [upsilonSeg_eq_zero_iff.2 one]
  change toLex ((0:O),(0:ℕ)) ≤ toLex s
  exact bot_le

theorem successor_same_upsilon_segment (y : O) : upsilonSeg (y+1)=upsilonSeg y := by
  obtain ⟨A,B,C⟩ := upsilonSeg_spec y
  let f := (upsilonSeg y).1+((upsilonSeg y).2:O)
  have eps := upsilon_succ_eps f
  have L : IsSuccLimit (upsilon (f+1)) :=
    isSuccLimit_of_isPrincipal_add (one_lt_of_eps eps) (epsP₁₉ eps).1
  exact (upsilonSeg_unique A (B.trans (lt_add_one _).le)
    (by simpa [Order.succ_eq_add_one] using L.succ_lt C)).trans (Prod.eta _)

private theorem kappa_sibling_segmented (c d e : IndexChain) (S : Segmented d) {y : O}
    (D : d.rows=c.rows++[[y]]) (E : e.rows=c.rows++[[y+1]]) : Segmented e := by
  let g := c.rows
  let sg := initialSegment g
  have di : initialSegment d.rows=sg := by rw [D]; exact initial_append c.nonempty [[y]]
  have ei : initialSegment e.rows=sg := by rw [E]; exact initial_append c.nonempty [[y+1]]
  have v : firstVal e.rows=firstVal d.rows := by
    rw [E,D]
    cases ce : c.rows with
    | nil => exact (c.nonempty ce).elim
    | cons => rfl
  have raw : headSegments e.rows.tail=headSegments d.rows.tail := by
    rw [E,D]
    cases ce : c.rows with
    | nil => exact (c.nonempty ce).elim
    | cons => simp [headSegments,headVal,successor_same_upsilon_segment]
  have aE : headSegments (assoc e.rows).tail=headSegments (assoc g).tail++[upsilonSeg 1] := by
    rw [E]
    cases ce : c.rows with
    | nil => exact (c.nonempty ce).elim
    | cons => simp [headSegments,headVal,assoc,tEnd_add _ one_ne_zero,tEnd_one,g,ce]
  have aD : headSegments (assoc d.rows).tail=headSegments (assoc g).tail++[upsilonSeg (tEnd y)] := by
    rw [D]
    cases ce : c.rows with
    | nil => exact (c.nonempty ce).elim
    | cons => simp [headSegments,headVal,assoc,g,ce]
  have dl : 1<d.rows.length := by
    have A := List.length_pos_iff.2 c.nonempty
    simp [D]
    omega
  have dn : d.rows≠[[0]] := by
    intro Z
    have H := dl
    simp [Z] at H
  obtain ⟨lo,hi,U,N,R,A⟩ := S
  change upsilon (initialSegment d.rows).1≤firstVal d.rows at lo
  change firstVal d.rows≤upsilon ((initialSegment d.rows).1+1) at hi
  have cN := N.resolve_left dn
  refine ⟨?_,?_,?_,.inr ?_,?_,?_⟩
  · simpa [v,ei,di] using lo
  · simpa [v,ei,di] using hi
  · intro eq
    have eq' : firstVal d.rows=upsilon (initialSegment d.rows).1 := by simpa [v,ei,di] using eq
    obtain ⟨z,Z⟩ := U eq'
    have H := dl
    simp [Z] at H
  · intro row H z Z
    rw [E] at H
    rcases List.mem_append.1 H with H|H
    · exact cN row (D.symm ▸ List.mem_append_left _ H) z Z
    · rw [List.mem_singleton.1 H] at Z
      exact List.mem_singleton.1 Z ▸ (lt_add_one y).bot_lt.ne'
  · simpa [ei,di,raw] using R
  · change (initialSegment d.rows::headSegments (assoc d.rows).tail).Pairwise _ at A
    rw [aD,di,← List.cons_append] at A
    rw [aE,ei,← List.cons_append]
    apply List.pairwise_append.2
    refine ⟨(List.pairwise_append.1 A).1,by simp,?_⟩
    intro a _ b B
    rw [List.mem_singleton.1 B]
    exact segment_one_min a

theorem kappa_sibling_iff (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Gd : GuardedRegular d) {y : O} (D : d.rows=c.rows++[[y]]) :
    (∃ e : IndexChain, e.rows=c.rows++[[y+1]] ∧ GuardedRegular e ∧ Tracking e) ↔
      y+1 < critical c.rows c.rows.length := by
  let g := c.rows
  let i := g.length
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  constructor
  · rintro ⟨e,E,H,_⟩
    have up : i<e.rows.length := by simp [E,i,g]
    have A := (H.1.2.2.2 i il up).1
    rw [E, (critical_old_append c.nonempty [[y+1]] il le_rfl).1] at A
    simpa [i,g,nth,entryAt] using A
  · intro B
    let e : IndexChain := ⟨g++[[y+1]],by simp,by
      intro q Q
      rcases List.mem_append.1 Q with Q|Q
      · exact c.nonemptyRow q Q
      · rw [List.mem_singleton.1 Q]
        simp⟩
    have E : e.rows=g++[[y+1]] := rfl
    have el : e.rows.length=i+1 := by simp [E,i]
    have kap : KappaRegularRows e.rows := kappa_append_of_bound c.nonempty _ G.1.2.2 B
      (fun _ eps eq => (not_isSuccLimit_add_one y
        (eq.symm ▸ isSuccLimit_of_isPrincipal_add (one_lt_of_eps eps) (epsP₁₉ eps).1)))
    have nu : NuRegularRows e.rows := by
      intro q Q
      rw [E] at Q
      rcases List.mem_append.1 Q with Q|Q
      · exact G.1.1 q Q
      · rw [List.mem_singleton.1 Q]
        simp
    have md : MuDefinedOnRows e.rows := by
      intro k j K H J P
      have old : k ≤ i := by
        by_contra no
        have hi : k ≤ i+1 := el ▸ H
        have eq : k=i+1 := by omega
        rw [E,eq] at P
        simp [rowAt,i] at P
        omega
      rw [E,endpoint_old_append [[y+1]] K old]
      exact G.2.1 k j K old J ((rowAt_append [[y+1]] K old) ▸ P)
    have yct : y<ω₁ := Gd.2.2 [y] (by rw [D]; simp) y (by simp)
    have eps := opow_infOp ((blockOf y yct).floorE)
    have roof : infOp (blockOf y yct).floor < ω₁ :=
      infOp_lt_omega1 (blockOf y yct).floorE (blockOf y yct).small
    have ins : y < infOp (blockOf y yct).floor := Wilken2021W31GreedyResolution.floorBase_cover y
    have L : IsSuccLimit (infOp (blockOf y yct).floor) :=
      isSuccLimit_of_isPrincipal_add (one_lt_of_eps eps) (epsP₁₉ eps).1
    have sc : y+1 < ω₁ := (show y+1 < _ by simpa [Order.succ_eq_add_one] using L.succ_lt ins).trans roof
    have ct : ∀ q∈e.rows, ∀ z∈q, z<ω₁ := by
      intro q H z Z
      rw [E] at H
      rcases List.mem_append.1 H with H|H
      · exact G.2.2 q H z Z
      · rw [List.mem_singleton.1 H] at Z
        exact (List.mem_singleton.1 Z).symm ▸ sc
    have R : KappaNuUpsilon e := ⟨nu,kappa_sibling_segmented c d e Gd.1.2.1 D E,kap⟩
    refine ⟨e,E,⟨R,md,ct⟩,.intro e R ?_ ?_⟩
    · intro q H
      rw [E] at H
      rcases prefix_kappa_cases c.rows (y+1) H with P|P
      · have Eq : q=c := by
          cases q
          cases c
          cases P
          rfl
        exact Eq.symm ▸ T
      · exact tracking_prefix T P
    · intro _ p H Eq
      obtain ⟨u,v,U,V,_⟩ := H.1.1
      obtain ⟨r,L,J⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom e.rows from by
        change (entryAt _ _ _).isSome=true; rw [V]; rfl)
      have ix := (List.getElem?_eq_some_iff.1 L).choose
      have rE : rowAt e.rows (p.1+1)=r := by simp [rowAt,L]
      have ce := (edge_current nu (i:=p.1+1) (j:=p.2+1) (by omega) (by omega) (by omega) (rE.symm ▸ J)).1
      have Q : endpoint e.rows e.rows.length 1=1 := by
        rw [el,E]
        simp [endpoint,nth,entryAt,i,tEnd_add _ one_ne_zero,tEnd_one]
      rw [← Eq,Q] at ce
      exact (lt_irrefl _) (one_lt_of_eps ce)


open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace (unit_one_le)
open LogicUnity.CrossRepo.Wilken2021W22Witness (eps_absorb_mul)
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit (rho_epsilon_exact)
open LogicUnity.CrossRepo.Wilken2021W172NontrivialTerminalSingleton (interior_mu_gt_one)
open LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula (stopped_wide_root_row)

private theorem log_div_epsilon {a x : O} (A : IsE1 a) (X : IsEps x) (Ax : a<x) :
    log ω (x/a)=x := by
  have H : a*x=x := by rcases A with rfl|e; exact one_mul _; exact eps_absorb_mul X e Ax
  have an : a≠0 := by
    rcases A with rfl|e
    · exact one_ne_zero
    · exact (epsP₁₉ e).2
  have eq : x/a=x := (congrArg (fun z => z/a) H).symm.trans (Ordinal.mul_div_cancel x an)
  rw [eq]
  calc
    log ω x=log ω (ω^x) := congrArg (log ω) X.symm
    _=x := log_opow one_lt_omega0 _

private theorem ord_succ_cancel {x y : O} (h : x+1=y+1) : x=y :=
  (Order.lt_add_one_iff.1 ((lt_add_one x).trans_eq h)).antisymm
    (Order.lt_add_one_iff.1 ((lt_add_one y).trans_eq h.symm))

theorem nonmaximal_kappa_successor_below_critical (c d : IndexChain)
    (G : GuardedRegular c) (Gd : GuardedRegular d) {y : O} (Y : y≠0)
    (D : d.rows=c.rows++[[y]]) (outside : value fixedOps c.rows∉range upsilon)
    (nonmax : ec c≠some d.rows) :
    y+1<critical c.rows c.rows.length := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  let a := (maxBase g i).value
  let x := lastEnd g i
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have R := row_lookup (g := g) il (show i≤g.length from le_rfl)
  have W : 1≤w := List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? R))
  have dl : i<d.rows.length := by simp [D,i,g]
  have gear := Gd.1.2.2.2 i il dl
  have N : nth d.rows (i+1) 1=y := by simp [D,i,g,nth,entryAt]
  rw [N,D] at gear
  obtain ⟨q,m,l⟩ := critical_old_append c.nonempty [[y]] il (show i≤g.length from le_rfl)
  change critical (g++[[y]]) i=critical g i at q
  rw [q,m,l] at gear
  have B : y < critical g i := gear.1
  have forbid : a<x → IsEps x → y≠x := gear.2
  have J : indexOf c=choose w a x := rfl
  have no : choose w a x≠some (.kappa y) := by
    intro e
    apply nonmax
    rw [ec,J,e]
    exact congrArg some D.symm
  change y+1<critical g i
  refine (Order.add_one_le_iff.2 B).lt_of_ne ?_
  intro eq
  by_cases w1 : w=1
  · have Aeq : a=(unit g i).value := by
      change (baseAt g i w).value=_
      rw [w1]
      rfl
    have E : endpoint g i 1=x := by
      have h : rowAt g i=[nth g i 1] := by
        obtain ⟨b,bEq⟩ := List.length_eq_one_iff.1 w1
        have t : nth g i 1=b := by rw [nth_head,bEq]; rfl
        rw [t,bEq]
      change tEnd (nth g i 1)=tEnd ((rowAt g i).getLastD 0)
      rw [h]
      rfl
    have byEq : y=log ω (x/a) := by
      unfold critical at eq
      change y+1=(if w≤1 then log ω (endpoint g i 1 / (unit g i).value)+1 else _) at eq
      rw [if_pos w1.le,E,← Aeq] at eq
      exact ord_succ_cancel eq
    have A : IsE1 a := Aeq ▸ unit_is_E1 G.1.1 (show i≤g.length from le_rfl)
    have ae : a≠x := by
      intro H
      have AA : 1≤a := Aeq.symm ▸ unit_one_le G.1.1 (show i≤g.length from le_rfl)
      have an : a≠0 := (zero_lt_one.trans_le AA).ne'
      rw [← H,Ordinal.div_self an,log_one_right] at byEq
      exact Y byEq
    have n : ¬ (a<x ∧ IsEps x) := by
      rintro ⟨h,XP⟩
      exact forbid h XP (byEq.trans (log_div_epsilon A XP h))
    have rt : ¬(a<x ∧ x∈range upsilon) := by
      rintro ⟨ax,k,h⟩
      have kn : k≠0 := by intro z; rw [z,upsilon_zero] at h; exact ax.not_ge (h.symm ▸ zero_le)
      exact n ⟨ax,h ▸ upsilon_eps k kn⟩
    apply no
    unfold choose
    rw [if_neg rt,if_pos w1,if_neg ae,if_neg n,← byEq]
  · have ww : 1<w := W.lt_of_ne (Ne.symm w1)
    let j := w-1
    have jl : 1≤j := by dsimp [j]; omega
    have jh : j<w := by dsimp [j]; omega
    have jw : j+1=w := by dsimp [j]; omega
    have ae : a=endpoint g i j := by
      change (baseAt g i w).value=_
      rw [base_previous_column _ _ _ ww]
    have MD := G.2.1 i j il le_rfl jl jh
    have va := (edge_current G.1.1 il le_rfl jl jh).1
    have md : ¬ IsLimitUpsilonRoot a := ae ▸ MD
    have A : IsEps a := ae ▸ va
    have la : globalLambda a=segmentLambda a := dif_neg md
    have xmu : x≤segmentMu a := by
      have vn : nth g i (j+1)≠0 := by
        have nz : g≠[[0]] := by
          intro F
          have HH := ww
          change 1<(rowAt g g.length).length at HH
          simp [F,rowAt] at HH
        rw [nth_current il le_rfl (by omega) jw.le]
        exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
      have xlast : x=endpoint g i (j+1) := by
        change tEnd ((rowAt g i).getLastD 0)=endpoint g i (j+1)
        rw [endpoint,nth_current il le_rfl (by omega) jw.le]
        have ne := c.nonemptyRow _ (List.mem_of_getElem? R)
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne]
        simp [List.getLast_eq_getElem,jw,w]
      have U := (edge_current G.1.1 il le_rfl jl jh).2
      rw [← ae] at U
      exact (xlast.trans_le (tEnd_le vn)).trans U
    have rt : ¬ (a<x ∧ x∈range upsilon) := by
      rintro ⟨ax,xr⟩
      have st : ec c=none := by
        rw [ec,J,(choose_none_iff w a x).2 (.inl ⟨ax,xr⟩)]
        rfl
      have ne : x≠1 := by
        obtain ⟨k,h⟩ := xr
        have kn : k≠0 := by
          intro z
          rw [z,upsilon_zero] at h
          exact ax.not_ge (h.symm ▸ zero_le)
        exact (one_lt_of_eps (h ▸ upsilon_eps _ kn)).ne'
      obtain ⟨_,v⟩ := stopped_wide_root_row c G ww st ne
      exact outside (v.symm ▸ xr)
    have mu1 : 1<segmentMu a := by
      by_cases r : a∈range upsilon
      · obtain ⟨k,F⟩ := eps_root_is_successor A md r
        rw [F,segmentMu_endpoint]
        exact one_lt_of_eps (upsilon_succ_eps _)
      · exact interior_mu_gt_one A r
    have ch1 : x=1 → chiExt (baseΩ a) x=0 := by
      intro h
      have I : (1:O) < infOp a := (one_lt_of_eps A).trans (lt_infOp (.inr A))
      rw [h,chiExt_of_ne I.ne]
      exact chi_of_lt (by simpa [baseΩ_zero] using one_lt_of_eps A)
    unfold critical at eq
    change y+1=(if w≤1 then _ else tailCritical a x) at eq
    rw [if_neg ww.not_ge,tailCritical] at eq
    by_cases sub : x<segmentMu a
    · rw [if_pos sub] at eq
      by_cases ch : chiExt (baseΩ a) x=0
      · rw [if_pos ch] at eq
        exact not_isSuccLimit_add_one y (eq.symm ▸ isSuccLimit_add _ (isSuccLimit_of_isPrincipal_add
          (one_lt_of_eps A) (epsP₁₉ A).1))
      · rw [if_neg ch] at eq
        have rho : y=rhoExt (baseΩ a) x := ord_succ_cancel eq
        have n : ¬ (a<x ∧ IsEps x) := by
          rintro ⟨ax,ep⟩
          exact forbid ax ep (rho.trans (rho_epsilon_exact A ep ax (sub.trans_le (segmentMu_le_inf A md))))
        have x1 : x≠1 := fun e => ch (ch1 e)
        apply no
        unfold choose
        rw [if_neg rt,if_neg w1,if_neg x1,if_neg n,if_pos sub,← rho]
    · rw [if_neg sub] at eq
      have yEq : y=segmentLambda a := ord_succ_cancel eq
      have xEq : x=segmentMu a := xmu.antisymm (le_of_not_gt sub)
      have x1 : x≠1 := (mu1.trans_eq xEq.symm).ne'
      apply no
      unfold choose
      rw [if_neg rt,if_neg w1,if_neg x1]
      by_cases eps : a<x ∧ IsEps x
      · have lo := (epsilon_below_globalLambda A eps.2 eps.1 xmu md).trans_eq la
        have strict : x<segmentLambda a := lo.lt_of_ne (fun E => forbid eps.1 eps.2 (yEq.trans E.symm))
        rw [if_pos eps,if_pos ⟨xEq,strict⟩,← yEq]
      · rw [if_neg eps,if_neg sub,← yEq]

theorem nonmaximal_kappa_has_sibling (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Gd : GuardedRegular d) (Td : Tracking d) {y : O} (Y : y≠0)
    (D : d.rows=c.rows++[[y]]) (outside : value fixedOps c.rows∉range upsilon)
    (nonmax : ec c≠some d.rows) :
    ∃ e : IndexChain, e.rows=c.rows++[[y+1]] ∧ GuardedRegular e ∧ Tracking e ∧
      ∃ dd : O, fixedDepth d.rows=some dd ∧
        value fixedOps e.rows=(value fixedOps d.rows+dd)+1 := by
  obtain ⟨e,E,H,U⟩ := (kappa_sibling_iff c d G T Gd D).2
    (nonmaximal_kappa_successor_below_critical c d G Gd Y D outside nonmax)
  exact ⟨e,E,H,U,guarded_kappa_incremented_sibling c d e Gd Td H Y D E⟩

#print axioms nonmaximal_kappa_successor_below_critical
#print axioms nonmaximal_kappa_has_sibling

#print axioms successor_same_upsilon_segment
#print axioms kappa_sibling_iff
end
end LogicUnity.CrossRepo.Wilken2021W210KappaSibling
