import LogicUnity.CrossRepo.Wilken2021W191NuTerminalFactor
namespace LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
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
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W191NuTerminalFactor
noncomputable section
theorem submaximal_nu_exact_loss (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      dc=(trackingPair (rs c.rows (p.length+1) (pre.length+1)) (tEnd v)).total+
        ((1-chiExt (baseΩ (tEnd u)) (tEnd v) : ℕ):O)*tailValue fixedOps c.rows (p.length+1) (pre.length+1) ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+(trackingPair (rs c.rows (p.length+1) (pre.length+1)) (tEnd v)).2 ∧
      value fixedOps d.rows+dd+
        ((1-chiExt (baseΩ (tEnd u)) (tEnd v) : ℕ):O) * tailValue fixedOps c.rows (p.length+1) (pre.length+1)
        =value fixedOps c.rows+dc := by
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
  have Cap : x ≤ S.stack.cap := by
    rw [cap,ceiling,if_neg (one_lt_of_eps ae).ne']
    exact epsilon_below_globalLambda ae eps up Sub.le md
  have inside : x < infOp S.stack.base := by
    refine (Cap.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro E
    apply nr
    exact ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
      ((S.stack.shared_inf S.legal).symm.trans E.symm)⟩
  obtain ⟨C,s,sx,sb,sr,sp⟩ := above_base_actual_state S (base.trans_lt up) Cap inside
  have E : IsEps s.x := sx.symm ▸ eps
  have Slt : s.stack.base < s.x := by rw [sb,base,sx]; exact up
  let z := (epsilonCall s E Slt).dst
  let m := s.enter.μ
  let n := nuPrincipal s.enter.fullRefs m
  let dd := (localCountableFix z).total
  let localD := (localCountableFix s).total
  let gap := ((1-chiExt (baseΩ a) x : ℕ):O)*tailValue fixedOps c.rows i j
  let dc := localD+gap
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
  have rho : rhoExt (baseΩ a) x=x :=
    rho_epsilon_exact ae eps up (inside.trans_eq (congrArg infOp base))
  have Dp : fixedDepth c.rows=some dc := by
    unfold fixedDepth chainDepth
    rw [len]
    dsimp only
    rw [ww,if_neg (by omega : ¬j+1≤1),mb,guardedMu,if_pos ⟨ae,md⟩]
    dsimp only
    rw [lx,if_pos Sub,Nat.add_sub_cancel]
    change some (nuDepth a x (tailValue fixedOps c.rows i j) (fun y => (trackingPair refs y).1) (fun y => (trackingPair refs y).2))=_
    rw [nuDepth,rho,sp]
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
    exact (head_scope_code S (epsP₁₉ eps) (base.symm ▸ up.le) Cap (.inr ⟨base.symm ▸ up,eps⟩)).2
  have μcap : x ≤ S.stack.μ := by
    rw [stack_mu S.legal (S.refs.symm ▸ Rn),base]
    exact Sub.le
  have νx : fixedOps.nu refs x=eval (refs++[x]) := fixed_nu_principal Rn S μcap (epsP₁₉ eps) (one_lt_of_eps eps)
  have Tail : tailValue fixedOps c.rows i (j+1)=eval (refs++[x]) := by
    unfold tailValue evalArgument
    rw [if_neg (by omega : j+1≠1),ers_row_entry _ il jl,endpoint,vEq]
    exact νx
  have oldEnd : tEnd (value fixedOps c.rows)=tailValue fixedOps c.rows i (j+1) := by
    unfold value
    rw [len,ww]
    exact actual_nu_terminal_factor c G T nz il ih jl jh (by rw [endpoint,vEq]; exact one_lt_of_eps eps)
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
  have Ef := congrArg Prod.snd (fixed_epsilon (fun t h => (globalFix t (h.trans C.small)).2) s E Slt)
  have E' : (localCountableFix s).2=n+dd := Ef
  have sumD : localD=ht+(n+dd) := by
    have H : (localCountableFix s).1=ht := by rw [← sp,Vx]; exact Tail.symm
    change (localCountableFix s).1+(localCountableFix s).2=_
    rw [H,E']
  let prev := (lastSplit old).1
  have dec : old=prev+ht := (lastSplit_spec O0).1.trans (congrArg (fun y => prev+y) oldEnd)
  have np : IsAddPrincipal n := Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have Q : value fixedOps d.rows+dd=old+localD := by
    rw [valD,dec,add_assoc prev ht,Ordinal.add_sub_cancel_of_le htN.le,sumD,
      add_assoc prev ht]
    calc
      prev+n+dd = prev+(n+dd) := add_assoc _ _ _
      _ = prev+(ht+(n+dd)) := by rw [← add_assoc ht n dd,np.1.add_eq_right htN]
      _ = prev+(ht+(ht+(n+dd))) := by
        have ABS : ht+(n+dd)=n+dd := by rw [← add_assoc ht n dd,np.1.add_eq_right htN]
        exact congrArg (fun a => prev+(ht+a)) ABS.symm
  have Q2 : value fixedOps d.rows+dd=old+(localCountableFix s).2 := by
    rw [valD,dec,add_assoc prev ht,Ordinal.add_sub_cancel_of_le htN.le,E']
    rw [add_assoc prev ht,← add_assoc ht n dd,np.1.add_eq_right htN,add_assoc prev n dd]
  refine ⟨dc,dd,Dp,Dw,?_,?_,?_⟩
  · change localD+gap=(trackingPair refs x).total+gap
    rw [sp]
  · rw [Q2]
    change old+(localCountableFix s).2=old+(trackingPair refs x).2
    rw [sp]
  · change value fixedOps d.rows+dd+gap=old+(localD+gap)
    rw [Q,add_assoc]

theorem submaximal_nu_chi_one_conserves (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows)
    (chi : chiExt (baseΩ (tEnd u)) (tEnd v)=1) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  obtain ⟨dc,dd,C,E,_,_,H⟩ := submaximal_nu_exact_loss c d G T nz p pre u v y shape Sub N D
  exact ⟨dc,dd,C,E,by simpa [chi] using H⟩

theorem submaximal_nu_chi_zero_strict (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows)
    (chi : chiExt (baseΩ (tEnd u)) (tEnd v)=0) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd<value fixedOps c.rows+dc := by
  obtain ⟨dc,dd,C,E,_,_,H⟩ := submaximal_nu_exact_loss c d G T nz p pre u v y shape Sub N D
  let i := p.length+1
  let j := pre.length+1
  have I : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by simp [i,shape]
  have ht := nonfinal_tail_is_eval c G T nz I ih (j:=j) (by simp [j]) (by simp [i,j,shape,rowAt])
  have P : 0 < tailValue fixedOps c.rows i j := ht.symm ▸ (Wilken2021W25Evaluator.evalO_isAddPrincipal _).2.bot_lt
  have F : value fixedOps d.rows+dd+tailValue fixedOps c.rows i j=value fixedOps c.rows+dc := by simpa [chi,i,j] using H
  exact ⟨dc,dd,C,E,(lt_add_of_pos_right _ P).trans_eq F⟩

#print axioms submaximal_nu_exact_loss
#print axioms submaximal_nu_chi_one_conserves
#print axioms submaximal_nu_chi_zero_strict
end
end LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
