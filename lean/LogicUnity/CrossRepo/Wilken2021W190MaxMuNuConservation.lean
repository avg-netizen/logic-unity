import LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
namespace LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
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
noncomputable section
theorem rs_wide_append_stable (p : Grid) (r : List O) (y : O) (rn : r≠[]) {j : ℕ}
    (_jl : 1 ≤ j) (jh : j ≤ r.length) :
    rs (p++[r++[y]]) (p.length+1) j=rs (p++[r]) (p.length+1) j := by
  have E : headVal (r++[y])=headVal r := by cases r <;> simp_all [headVal]
  have B := same_head_refs p (by simp : r++[y]≠[]) rn E
  have S : rowRefs (p++[r++[y]]) (p.length+1) j=rowRefs (p++[r]) (p.length+1) j := by
    simp [rowRefs,rowAt,List.take_append_of_le_length jh]
  have fact (g : Grid) (i j : ℕ) (il : 1 ≤ i) : rs g i j=rs g i 0++rowRefs g i j := by
    by_cases Z : (unit g i).address.2=0
    · rw [rs_virtual g il j Z,rs_virtual g il 0 Z]; simp [rowRefs]
    · rw [rs_named g il j Z,rs_named g il 0 Z]; simp [rowRefs]
  exact (fact _ _ _ (by omega)).trans ((congrArg₂ List.append B S).trans (fact _ _ _ (by omega)).symm)

theorem evaluated_principal_nu_end (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length)
    (P : IsAddPrincipal (nth c.rows i (j+1))) (B : 1 < nth c.rows i (j+1)) :
    tEnd (valueAt fixedOps c.rows i (j+1))=indexValue fixedOps c.rows i (j+1) := by
  let r := ers c.rows i (j+1)
  let x := nth c.rows i (j+1)
  let n := indexValue fixedOps c.rows i (j+1)
  have Q : ValidNu r x := valid_tail_nu G.1 G.2.1 (countable_operands c G) il ih jl jh le_rfl
  have V : n=fixedOps.nu r x := by
    unfold n indexValue evalArgument
    rw [if_neg (by omega : j+1≠1)]
  have E : eval r=tailValue fixedOps c.rows i j := by
    change eval (ers c.rows i (j+1)) = _
    rw [ers_row_entry _ il jl]
    exact (nonfinal_tail_is_eval c G T nz il ih jl jh).symm
  have lt : tailValue fixedOps c.rows i j<n := by
    rw [← E,V]
    exact operator_nu_strict_base Q P.2
  have pn : IsAddPrincipal n := by
    obtain ⟨S,N,C⟩ := Q
    rw [V,fixed_nu_principal N S C P B]
    exact Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have sub : n-tailValue fixedOps c.rows i j=n := by
    conv_lhs => arg 1; rw [← pn.1.add_eq_right lt]
    exact Ordinal.add_sub_cancel _ _
  have vE : valueAt fixedOps c.rows i (j+1) =
      valueAt fixedOps c.rows i j+(n-tailValue fixedOps c.rows i j) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [valueAt]
  rw [vE,sub,tEnd_add _ pn.2,tEnd_of_principal pn.1 pn.2]

theorem maximal_mu_depth_formula (c : IndexChain) (G : GuardedRegular c)
    {j : ℕ} (jl : 1 ≤ j) (W : (rowAt c.rows c.rows.length).length=j+1)
    (maximal : lastEnd c.rows c.rows.length=segmentMu (endpoint c.rows c.rows.length j)) :
    let i := c.rows.length
    let x := globalLambda (endpoint c.rows i j)
    fixedDepth c.rows=some ((trackingPair (rs c.rows i j) x).total) := by
  let i := c.rows.length
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have jh : j < (rowAt c.rows i).length := by rw [W]; omega
  have e := (edge_current G.1.1 il le_rfl jl jh).1
  have md := G.2.1 i j il le_rfl jl jh
  have bb : (maxBase c.rows i).value=endpoint c.rows i j := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (W.symm ▸ (by omega : 1 < j+1)),W,Nat.add_sub_cancel]
  unfold fixedDepth chainDepth
  dsimp only
  rw [W,if_neg (by omega : ¬j+1≤1),bb,guardedMu,if_pos ⟨e,md⟩]
  dsimp only
  rw [maximal,if_neg (lt_irrefl _),if_pos rfl,Nat.add_sub_cancel]
  rfl

theorem maximal_mu_nu_conservation (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Max : tEnd v=segmentMu (tEnd u))
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  let r := pre++[u,v]
  let i := p.length+1
  let j := pre.length+1
  let a := tEnd u
  let x := tEnd v
  let refs := rs c.rows i j
  have len : c.rows.length=i := by simp [shape,i]
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := len.ge
  have jl : 1 ≤ j := by simp [j]
  have ww : (rowAt c.rows i).length=j+1 := by simp [shape,i,j,rowAt,Nat.add_assoc]
  have jh : j < (rowAt c.rows i).length := by rw [ww]; omega
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (ww.symm ▸ (by omega : 1 < j+1)),ww,Nat.add_sub_cancel]
    simp [shape,i,j,a,endpoint,nth,entryAt]
  have ep : endpoint c.rows i j=a := by simp [shape,i,j,a,endpoint,nth,entryAt]
  have lx : lastEnd c.rows i=x := by simp [shape,i,x,lastEnd,rowAt]
  have Pick : choose (j+1) a x=some (.nu y) := by
    have N' : indexOf c=choose (j+1) a x := by
      change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_
      rw [len,ww,mb,lx]
    exact N'.symm.trans N
  obtain ⟨up,eps,nr,yEq⟩ := choose_nu_data Pick
  obtain ⟨ae,mu⟩ := edge_current G.1.1 il ih jl jh
  have md := G.2.1 i j il ih jl jh
  rw [ep] at ae md mu
  have vEq : nth c.rows i (j+1)=v := by simp [shape,i,j,nth,entryAt]
  have v0 := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il ih)) _
    (actual_operand_mem c il ih (j:=j+1) (by omega) (by rw [ww]))
  rw [vEq] at v0 mu
  have vx : v=x := (tEnd_le v0).antisymm' (mu.trans_eq Max.symm)
  have epu : nth c.rows i j=u := by simp [shape,i,j,nth,entryAt]
  have uct := countable_operands c G i j il ih jl jh.le
  rw [epu] at uct
  have u0 : u≠0 := by
    have e := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il ih)) _
      (actual_operand_mem c il ih jl jh.le)
    rwa [epu] at e
  have ac : a < ω₁ := (tEnd_le u0).trans_lt uct
  obtain ⟨l,L,A⟩ := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl jh
  change Anchored l refs (endpoint c.rows i j) at A
  rw [ep] at A
  obtain ⟨S,base,cap⟩ := Scope.ofAnchor L A ac
  change S.stack.base=a at base
  have Rn : refs≠[] := by change rs c.rows i j≠[]; rw [rs_append il jl jh.le]; simp
  have lam_a : globalLambda a=segmentLambda a := dif_neg md
  have LL : x=globalLambda a := by
    have le := epsilon_below_globalLambda ae eps up Max.le md
    refine le.antisymm (le_of_not_gt ?_)
    intro h
    rw [lam_a] at h
    have no : ¬ (a < x ∧ x ∈ range upsilon) := fun z => nr z.2
    have x1 := one_lt_of_eps eps
    unfold choose at Pick
    rw [if_neg no,if_neg (by omega : j+1≠1),if_neg x1.ne',if_pos ⟨up,eps⟩,if_pos ⟨Max,h⟩] at Pick
    cases Pick
  have Cx : x=S.stack.cap := by rwa [cap,ceiling,if_neg (one_lt_of_eps ae).ne']
  have inside : x < infOp S.stack.base := by
    refine (Cx.trans_le (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro E
    apply nr
    exact ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
      ((S.stack.shared_inf S.legal).symm.trans E.symm)⟩
  obtain ⟨C,s,sx,sb,sr,sp⟩ := above_base_actual_state S (base.trans_lt up) Cx.le inside
  have E : IsEps s.x := sx.symm ▸ eps
  have Slt : s.stack.base < s.x := by rw [sb,base,sx]; exact up
  let z := (epsilonCall s E Slt).dst
  let m := s.enter.μ
  let n := nuPrincipal s.enter.fullRefs m
  let dd := (localCountableFix z).total
  let dc := (localCountableFix s).total
  have mEq : y=m := yEq.trans (sx ▸ (mu_data s E Slt).1)
  have shz : z.stack=s.enter := (epsilonCall_shape s E Slt).1
  have xz : z.x=s.enter.cap := (epsilonCall_shape s E Slt).2
  have cR : c.rows=p++[r] := shape
  have dR : d.rows=p++[r++[m]] := by
    have r' := (Option.some.inj ((by rw [ec,N]; rfl : ec c=some (append c.rows (.nu y))).symm.trans D)).symm
    rwa [cR,mEq,append_nu_form] at r'
  have Gd := guarded_step_closure c d G nz D
  have dn : d.rows≠[[0]] := by
    intro D0
    have Q := congrArg List.getLast? (dR.symm.trans D0)
    simp [r] at Q
    have E0 := congrArg List.length Q
    simp at E0
  have dl : d.rows.length=i := by simp [dR,i]
  have rl : r.length=j+1 := by simp [r,j,Nat.add_assoc]
  have dw : (rowAt d.rows i).length=(j+1)+1 := by simp [dR,i,rowAt,rl]
  have Td : Tracking d := (tracking_step_iff_guard c d G nz T D).2 (by
    intro bad
    rw [dl,dw] at bad
    omega)
  have Dp : fixedDepth c.rows=some dc := by
    have F := maximal_mu_depth_formula c G jl (len.symm ▸ ww)
      (by rw [len,lx,ep]; exact Max)
    dsimp only at F
    rw [len,ep,← LL,sp] at F
    exact F
  have oldR : s.stack.fullRefs=rs (p++[(pre++[u])++[v]]) (p.length+1) (pre++[u]).length := by
    simpa [refs,shape,i,j,List.append_assoc] using sr
  have SNu : NuRegularRows (p++[(pre++[u])++[v]]) := by simpa [shape,List.append_assoc] using G.1.1
  obtain ⟨_,enterR⟩ := nu_entry_general p (pre++[u]) v s sx.symm E Slt SNu oldR
  have er : s.enter.fullRefs=rs d.rows i (j+1) := by
    simpa [dR,i,j,r,m,List.append_assoc,Nat.add_assoc] using enterR
  have En : s.enter.fullRefs≠[] := by simp [State.enter,Stack.fullRefs,Stack.refs]
  have Ez : z.stack.fullRefs≠[] := shz.symm ▸ En
  have μP := (mu_principal_pos s E Slt).1
  have m1 := (mu_principal_pos s E Slt).2
  have de : lastEnd d.rows i=m := by simpa [dR,i,lastEnd,rowAt,List.getLastD_eq_getLast?] using tEnd_of_principal μP.1 μP.2
  have Ex : endpoint d.rows i (j+1)=s.x := by
    simpa [dR,i,j,r,endpoint,nth,entryAt] using sx.symm
  have Dw : fixedDepth d.rows=some dd := by
    have F := maximal_mu_depth_formula d Gd (by omega : 1≤j+1) (dl.symm ▸ dw)
      (by rw [dl,de,Ex]; exact (mu_data s E Slt).1.symm)
    dsimp only at F
    rw [dl,Ex,← er] at F
    have Md : ¬ IsLimitUpsilonRoot s.x := by
      rintro ⟨k,_,K⟩
      exact nr ⟨k,K.symm.trans sx⟩
    rw [globalLambda,dif_neg Md,(mu_data s E Slt).2.1,← shz,show z.stack.cap=z.x by rw [shz,xz],
      tracking_pair_from_state z Ez] at F
    exact F
  have Vx : (trackingPair refs x).1=eval (refs++[x]) := by
    exact (head_scope_code S (epsP₁₉ eps) (base.symm ▸ up.le) Cx.le (.inr ⟨base.symm ▸ up,eps⟩)).2
  have μcap : x ≤ S.stack.μ := by
    rw [stack_mu S.legal (S.refs.symm ▸ Rn),base]
    exact Max.le
  have νx : fixedOps.nu refs x=eval (refs++[x]) := fixed_nu_principal Rn S μcap (epsP₁₉ eps) (one_lt_of_eps eps)
  have Tail : tailValue fixedOps c.rows i (j+1)=eval (refs++[x]) := by
    unfold tailValue evalArgument
    rw [if_neg (by omega : j+1≠1),ers_row_entry _ il jl,endpoint,vEq]
    exact νx
  have oldEnd : tEnd (value fixedOps c.rows)=tailValue fixedOps c.rows i (j+1) := by
    have P : IsAddPrincipal (nth c.rows i (j+1)) := by rw [vEq,vx]; exact epsP₁₉ eps
    have P1 : 1 < nth c.rows i (j+1) := by rw [vEq,vx]; exact one_lt_of_eps eps
    have H := evaluated_principal_nu_end c G T nz il ih jl jh P P1
    have Eqv : indexValue fixedOps c.rows i (j+1)=tailValue fixedOps c.rows i (j+1) := by
      unfold indexValue tailValue endpoint
      rw [tEnd_of_principal P.1 P.2]
    unfold value
    rw [len,ww,H,Eqv]
  have rsStable : rs d.rows i j=refs := by
    rw [dR,show refs=rs c.rows i j from rfl,cR]
    exact rs_wide_append_stable p r m (by simp [r]) jl (by rw [rl]; omega)
  have tailSame : tailValue fixedOps d.rows i (j+1)=tailValue fixedOps c.rows i (j+1) := by
    unfold tailValue evalArgument
    rw [if_neg (by omega : j+1≠1),ers_row_entry _ il jl,ers_row_entry _ il jl,rsStable,Ex,sx,endpoint,vEq,if_neg (by omega : j+1≠1)]
  let S' : Scope s.enter.fullRefs := ⟨C,s.enter,s.enter_legal E Slt,rfl⟩
  have νm : fixedOps.nu s.enter.fullRefs m=n := fixed_nu_principal En S' le_rfl μP m1
  let old := value fixedOps c.rows
  let ht := tailValue fixedOps c.rows i (j+1)
  have O0 : old≠0 := (evaluation_row_handoff c G nz (i:=p.length) (by rw [len]; simp [i])).bot_lt.ne'
    |> fun h => by
      have h' : 0 < valueAt fixedOps c.rows i 1 := h.bot_lt
      have M := evaluation_row_mono c G T nz il ih (j:=1) le_rfl (by rw [ww]; omega) le_rfl
      exact (h'.trans_le M).ne' ∘ (by intro e; simpa [old,value,len] using e)
  have htN : ht<n := by
    have Ev : ht=eval s.enter.fullRefs := by
      change tailValue fixedOps c.rows i (j+1)=_
      rw [← tailSame,er]
      exact nonfinal_tail_is_eval d Gd Td dn il dl.ge (by omega) (by rw [dw]; omega)
    rw [Ev,← νm]
    exact operator_nu_strict_base ⟨S',En,le_rfl⟩ μP.2
  have valD : value fixedOps d.rows=old+(n-ht) := by
    have Q := value_last_nu_replacement fixedOps p r m (by simp [r])
    rw [← dR,← cR,rl,← er,νm,tailSame] at Q
    exact Q
  have sumD : dc=ht+(n+dd) := by
    have Ef := congrArg Prod.snd (fixed_epsilon (fun t h => (globalFix t (h.trans C.small)).2) s E Slt)
    have E' : (localCountableFix s).2=n+dd := Ef
    have H : (localCountableFix s).1=ht := by rw [← sp,Vx]; exact Tail.symm
    change (localCountableFix s).1+(localCountableFix s).2=_
    rw [H,E']
  let prev := (lastSplit old).1
  have dec : old=prev+ht := (lastSplit_spec O0).1.trans (congrArg (fun y => prev+y) oldEnd)
  have np : IsAddPrincipal n := Wilken2021W25Evaluator.evalO_isAddPrincipal _
  refine ⟨dc,dd,Dp,Dw,?_⟩
  change value fixedOps d.rows+dd=old+dc
  rw [valD,dec,add_assoc prev ht,Ordinal.add_sub_cancel_of_le htN.le,sumD,
    add_assoc prev ht]
  calc
    prev+n+dd = prev+(n+dd) := add_assoc _ _ _
    _ = prev+(ht+(n+dd)) := by rw [← add_assoc ht n dd,np.1.add_eq_right htN]
    _ = prev+(ht+(ht+(n+dd))) := by
      have ABS : ht+(n+dd)=n+dd := by rw [← add_assoc ht n dd,np.1.add_eq_right htN]
      exact congrArg (fun a => prev+(ht+a)) ABS.symm

#print axioms evaluated_principal_nu_end
#print axioms maximal_mu_depth_formula
#print axioms maximal_mu_nu_conservation
end
end LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
