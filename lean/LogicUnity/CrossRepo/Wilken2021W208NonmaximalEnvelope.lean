import LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
namespace LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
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
noncomputable section
theorem nonmaximal_mu_nu_exact_separator (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Gd : GuardedRegular d) (Td : Tracking d)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Max : tEnd v=segmentMu (tEnd u))
    (up : tEnd u < tEnd v) (eps : IsEps (tEnd v)) (below : tEnd v < globalLambda (tEnd u))
    (yEq : y=segmentMu (tEnd v)) (D : d.rows=p++[(pre++[u,v])++[y]]) :
    ∃ dd : O, fixedDepth d.rows=some dd ∧
      value fixedOps (c.rows++[[tEnd v+1]])=(value fixedOps d.rows+dd)+1 := by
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
  have capEq : S.stack.cap=globalLambda a := by
    rw [cap,ceiling,if_neg (one_lt_of_eps ae).ne']
  have Cx : x < S.stack.cap := below.trans_eq capEq.symm
  have inside : x < infOp S.stack.base := Cx.trans_le (stack_cap_le_inf S.legal)
  have nr : x ∉ range upsilon := by
    rintro ⟨k,kx⟩
    exact inside.not_ge (base ▸ kx ▸ infinity_below_root (.inr ae) (up.trans_eq kx.symm))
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
  have dR : d.rows=p++[r++[m]] := by rw [← mEq]; exact D
  have dn : d.rows≠[[0]] := by
    intro D0
    have Q := congrArg List.getLast? (dR.symm.trans D0)
    simp [r] at Q
    have E0 := congrArg List.length Q
    simp at E0
  have dl : d.rows.length=i := by simp [dR,i]
  have rl : r.length=j+1 := by simp [r,j,Nat.add_assoc]
  have dw : (rowAt d.rows i).length=(j+1)+1 := by simp [dR,i,rowAt,rl]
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
  have totalEq : value fixedOps d.rows+dd=old+dc := by
    rw [valD,dec,add_assoc prev ht,Ordinal.add_sub_cancel_of_le htN.le,sumD,
      add_assoc prev ht]
    calc
      prev+n+dd = prev+(n+dd) := add_assoc _ _ _
      _ = prev+(ht+(n+dd)) := by rw [← add_assoc ht n dd,np.1.add_eq_right htN]
      _ = prev+(ht+(ht+(n+dd))) := by
        have ABS : ht+(n+dd)=n+dd := by rw [← add_assoc ht n dd,np.1.add_eq_right htN]
        exact congrArg (fun a => prev+(ht+a)) ABS.symm

  have x1cap : x+1≤S.stack.cap := Order.add_one_le_iff.2 Cx
  have x1in : x+1 < infOp S.stack.base := by
    have L : IsSuccLimit (infOp S.stack.base) :=
      isSuccLimit_of_isPrincipal_add (one_lt_of_eps (opow_infOp (S.stack.baseE S.legal)))
        (epsP₁₉ (opow_infOp (S.stack.baseE S.legal))).1
    simpa [Order.succ_eq_add_one] using L.succ_lt inside
  have exactκ : fixedOps.kappa refs (x+1)=dc+1 := by
    rw [scope_kappa_succ_exact S (epsP₁₉ eps).2 x1cap x1in,sp]
  let k := c.rows++[[x+1]]
  have eR : ers k (c.rows.length+1) 1=refs := by
    have W : 1 < (rowAt c.rows c.rows.length).length := by rw [len,ww]; omega
    rw [appended_head_after_wide c.nonempty [x+1] W,len,ww,Nat.add_sub_cancel]
  have vk : value fixedOps k=old+fixedOps.kappa refs (x+1) := by
    have kl : k.length=c.rows.length+1 := by simp [k]
    have kw : (rowAt k (c.rows.length+1)).length=1 := by simp [k,rowAt]
    have nxt : nth k (c.rows.length+1) 1=x+1 := by simp [k,nth,entryAt]
    unfold value
    rw [kl,kw]
    change valueAt fixedOps k (c.rows.length+1) 1=_
    rw [valueAt,show indexValue fixedOps k (c.rows.length+1) 1=fixedOps.kappa refs (x+1) by
        rw [indexValue,evalArgument,if_pos rfl,eR,nxt]]
    congr 1
    have LL : rowAt k c.rows.length=rowAt c.rows c.rows.length :=
      rowAt_append [[x+1]] (List.length_pos_iff.2 c.nonempty) le_rfl
    rw [LL]
    exact valueAt_append_rows fixedOps c.nonempty [[x+1]] le_rfl _
  refine ⟨dd,Dw,?_⟩
  change value fixedOps k=_
  rw [vk,exactκ,totalEq,add_assoc old dc 1]


open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair (appended_kappa_value_depth)

theorem public_kappa_successor_exact {r : List O} {x : O}
    (N : x≠0) (V : ValidKappa r (x+1)) :
    fixedOps.kappa r (x+1)=(trackingPair r x).total+1 := by
  rcases V with ⟨rfl,ct⟩ | ⟨S,ne,⟨cap,ins⟩|⟨roof,U⟩⟩
  · have ct' : x<ω₁ := (lt_add_one x).trans ct
    let s := rootState (x+1) ct
    let t := s.cut x (lt_add_one x).le
    have R := local_kappa_succ_exact x s t rfl rfl rfl N
    have top : trackingPair [] (x+1)=localCountableFix s := by
      rw [trackingPair,if_pos rfl,dif_pos ct,globalFix_unfold ct (lt_add_one x).bot_lt.ne']
    have bot : trackingPair [] x=localCountableFix t := by
      rw [trackingPair,if_pos rfl,dif_pos ct']
      exact (virtual_state_is_global t rfl ct').symm
    change (trackingPair [] (x+1)).1=_
    rw [top,bot]
    exact R
  · exact scope_kappa_succ_exact S N cap ins
  · have E := opow_infOp (S.stack.baseE S.legal)
    have L : IsSuccLimit (infOp S.stack.base) :=
      isSuccLimit_of_isPrincipal_add (one_lt_of_eps E) (epsP₁₉ E).1
    exact (not_isSuccLimit_add_one x (roof.symm ▸ L)).elim

private theorem literal_kappa_append_value (c : IndexChain) (x : O) :
    let k := c.rows++[[x]]
    value fixedOps k=value fixedOps c.rows+
      fixedOps.kappa (ers k (c.rows.length+1) 1) x := by
  let k := c.rows++[[x]]
  have kl : k.length=c.rows.length+1 := by simp [k]
  have kw : (rowAt k (c.rows.length+1)).length=1 := by simp [k,rowAt]
  have nxt : nth k (c.rows.length+1) 1=x := by simp [k,nth,entryAt]
  change value fixedOps k=value fixedOps c.rows+fixedOps.kappa (ers k (c.rows.length+1) 1) x
  unfold value
  rw [kl,kw]
  rw [valueAt,show indexValue fixedOps k (c.rows.length+1) 1=
      fixedOps.kappa (ers k (c.rows.length+1) 1) x by
    rw [indexValue,evalArgument,if_pos rfl,nxt]]
  congr 1
  have LL : rowAt k c.rows.length=rowAt c.rows c.rows.length :=
    rowAt_append [[x]] (List.length_pos_iff.2 c.nonempty) le_rfl
  rw [LL]
  exact valueAt_append_rows fixedOps c.nonempty [[x]] le_rfl _

theorem kappa_incremented_sibling (c d : IndexChain) (G : GuardedRegular d) (T : Tracking d)
    {y : O} (N : y≠0) (D : d.rows=c.rows++[[y]])
    (supported : ValidKappa (ers d.rows (c.rows.length+1) 1) (y+1)) :
    ∃ dd : O, fixedDepth d.rows=some dd ∧
      value fixedOps (c.rows++[[y+1]])=(value fixedOps d.rows+dd)+1 := by
  obtain ⟨dd,depth,eq⟩ := appended_kappa_value_depth c d G T N D
  have E : ers (c.rows++[[y+1]]) (c.rows.length+1) 1=ers d.rows (c.rows.length+1) 1 := by
    rw [D,appended_head_ers c.nonempty,appended_head_ers c.nonempty]
  refine ⟨dd,depth,?_⟩
  rw [literal_kappa_append_value c (y+1),E,public_kappa_successor_exact N supported,eq,add_assoc (value fixedOps c.rows) (trackingPair (ers d.rows (c.rows.length+1) 1) y).total 1]

theorem guarded_kappa_incremented_sibling (c d e : IndexChain) (G : GuardedRegular d)
    (T : Tracking d) (H : GuardedRegular e) {y : O} (N : y≠0)
    (D : d.rows=c.rows++[[y]]) (E : e.rows=c.rows++[[y+1]]) :
    ∃ dd : O, fixedDepth d.rows=some dd ∧
      value fixedOps e.rows=(value fixedOps d.rows+dd)+1 := by
  have lev : c.rows.length+1≤e.rows.length := by simp [E]
  have nxt : nth e.rows (c.rows.length+1) 1=y+1 := by simp [E,nth,entryAt]
  have refEq : ers e.rows (c.rows.length+1) 1=ers d.rows (c.rows.length+1) 1 := by
    rw [D,E,appended_head_ers c.nonempty,appended_head_ers c.nonempty]
  have valid := valid_head H.1 H.2.1 (countable_operands e H)
    (by omega : 1 ≤ c.rows.length+1) lev (le_rfl : nth e.rows (c.rows.length+1) 1 ≤ _)
  rw [nxt,refEq] at valid
  rw [E]
  exact kappa_incremented_sibling c d G T N D valid

theorem nu_incremented_sibling (p : Grid) (pre : List O) (u y : O) (d : IndexChain)
    (G : GuardedRegular d) (T : Tracking d) (D : d.rows=p++[pre++[u,y]])
    (Sub : tEnd y < segmentMu (tEnd u)) :
    ∃ dd : O, fixedDepth d.rows=some dd ∧
      value fixedOps (p++[pre++[u,y+1]])=value fixedOps d.rows+dd := by
  have nz : d.rows≠[[0]] := by
    intro h
    have R := congrArg List.getLast? (D.symm.trans h)
    have L := congrArg List.length (Option.some.inj (by simpa using R :
      some (pre++[u,y])=some [0]))
    simp at L
  obtain ⟨dd,H,Q⟩ := grid_depth_successor d G T nz p pre u y D Sub
  exact ⟨dd,H,by simpa [setLast,D] using Q⟩


open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
    (floorBase floorBase_IsE1 floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit (rho_epsilon_exact)
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa (local_kappa_positive)
open LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure (intrinsic_cut)
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation (public_pair_from_any_state)

theorem globalLambda_epsilon_mu_tail {a x : O} (A : IsEps a) (MD : ¬IsLimitUpsilonRoot a)
    (Ax : a < x) (X : IsEps x) (Mu : x=segmentMu a) (Below : x<globalLambda a) :
    ∃ z : O, 0 < z ∧ z < a ∧ globalLambda a=x+z := by
  have AR : a ∉ range upsilon := by
    intro rt
    obtain ⟨k,rfl⟩ := eps_root_is_successor A MD rt
    have eq : x=globalLambda (upsilon (k+1)) := by
      rw [Mu,segmentMu_endpoint,globalLambda_successor]
    exact Below.ne eq
  let t := floorBase a
  have tau : t<a := max_lt ((upsilonSeg_spec a).2.1.lt_of_ne
    (fun E => AR ⟨_,E⟩)) (one_lt_of_eps A)
  have E := floorBase_IsE1 a
  have T := evalTheta E (epsP₁₉ A) tau.le (floorBase_cover a)
  have off := epsilon_delta_ne_zero E A tau T
  have nr : ¬∃ k,a=upsilon (k+1) := fun ⟨k,h⟩ => AR ⟨k+1,h.symm⟩
  have m : segmentMu a=muOp (baseΩ t) (baseΩ a) a := by rw [segmentMu,dif_neg nr]; rfl
  have l : globalLambda a=lambdaOp (baseΩ t) (baseΩ a) a := by
    rw [globalLambda_nonroot (fun ⟨k,h⟩ => AR ⟨k,h.symm⟩),segmentLambda,if_neg nr]
  have I := (lemma_3_7_bounds (baseLadder E) (baseLadder (.inr A)) (baseΩ_zero a) T off).2
  rw [← m,← Mu] at I
  have Ro : rhoOp (baseΩ a) x=x := by
    rw [← rhoExt_of_ne I.ne]
    exact rho_epsilon_exact A X Ax I
  let z := zetaDeg (baseΩ t) a
  have zlt : z<a := (zetaDeg_le_argE _).trans_lt (argE_lt_self (baseLadder E) T)
  have eq : globalLambda a=x+z := by
    rw [l,(lemma_3_14a (baseLadder E) (baseLadder (.inr A)) (baseΩ_zero a) T off).2,← m,← Mu,Ro]
  exact ⟨z,by simpa [eq] using Below, zlt,eq⟩

theorem local_kappa_epsilon_sum {r : List O} (S : Scope r) {x z : O} (X : IsEps x)
    (z0 : 0<z) (zx : z<x) (cap : x+z≤S.stack.cap) (inside : x+z < infOp S.stack.base) :
    (trackingPair r x).total + 1 ≤ fixedOps.kappa r (x+z) := by
  let s : State S.block := ⟨S.stack,x+z,S.legal,cap,inside⟩
  have xx : x < x+z := lt_add_of_pos_right _ z0
  have np : ¬IsAddPrincipal s.x := by
    intro P
    exact (lt_irrefl (x+z)) (P.1 xx (zx.trans xx))
  let K := chosenCut s xx.bot_lt.ne' np
  have L := intrinsic_cut s xx.bot_lt.ne' np
  have lg : log ω (x+z)=x := by
    apply (log_eq_iff one_lt_omega0 xx.bot_lt.ne' _).2
    refine ⟨X.trans_le xx.le,?_⟩
    rw [opow_add,opow_one,X]
    have p : (1:O)+1 < ω := by simpa only [Nat.cast_succ,Nat.cast_zero,zero_add] using natCast_lt_omega0 2
    have eq : x*(1+1)=x+x := by rw [mul_add,mul_one]
    exact ((add_lt_add_iff_left x).2 zx).trans (eq.symm.trans_lt (mul_lt_mul_of_pos_left p (one_lt_of_eps X).bot_lt))
  have Kg : K.g=x := by rw [L.1,show s.x=x+z from rfl,lg,X]
  have Kd : K.d=z := by
    have F : K.d=s.x-ω ^ log ω s.x := L.2
    change K.d=(x+z)-ω ^ log ω (x+z) at F
    rw [lg,X,Ordinal.add_sub_cancel] at F
    exact F
  let g := s.cut K.g K.gle
  let d := s.cut K.d K.dle
  have Q := congrArg Prod.fst (fixed_sum (fun y h => (globalFix y (h.trans S.block.small)).2) s xx.bot_lt.ne' np)
  change (localCountableFix s).1=(localCountableFix g).total+(localCountableFix d).1 at Q
  have pg := public_pair_from_any_state g
  have ps := public_pair_from_any_state s
  change trackingPair S.stack.fullRefs K.g=localCountableFix g at pg
  change trackingPair S.stack.fullRefs (x+z)=localCountableFix s at ps
  rw [S.refs,Kg] at pg
  rw [S.refs] at ps
  change _ ≤ (trackingPair r (x+z)).1
  rw [ps,Q,pg]
  have nz : d.x≠0 := Kd.trans_ne z0.ne'
  exact add_le_add_right (one_le_iff_pos.2 (local_kappa_positive d nz)) _

theorem nonmaximal_mu_nu_full_380_5a (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Gd : GuardedRegular d) (Td : Tracking d) (nz : c.rows≠[[0]])
    (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Max : tEnd v=segmentMu (tEnd u))
    (up : tEnd u < tEnd v) (eps : IsEps (tEnd v)) (below : tEnd v < globalLambda (tEnd u))
    (yEq : y=segmentMu (tEnd v)) (D : d.rows=p++[(pre++[u,v])++[y]]) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd < value fixedOps (c.rows++[[tEnd v+1]]) ∧
      value fixedOps (c.rows++[[tEnd v+1]]) ≤ value fixedOps c.rows+dc := by
  obtain ⟨dd,Dd,sep⟩ := nonmaximal_mu_nu_exact_separator c d G T Gd Td nz p pre u v y shape Max up eps below yEq D
  let a := tEnd u
  let x := tEnd v
  let i := c.rows.length
  let j := pre.length+1
  let r := rs c.rows i j
  have len : i=p.length+1 := by simp [i,shape]
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have jl : 1 ≤ j := by simp [j]
  have W : (rowAt c.rows i).length=j+1 := by simp [len,shape,j,rowAt,Nat.add_assoc]
  have jh : j<(rowAt c.rows i).length := by rw [W]; omega
  have ep : endpoint c.rows i j=a := by simp [shape,len,j,a,endpoint,nth,entryAt]
  have last : lastEnd c.rows i=x := by simp [shape,len,x,lastEnd,rowAt]
  have A := (edge_current G.1.1 il le_rfl jl jh).1
  have MD := G.2.1 i j il le_rfl jl jh
  rw [ep] at A MD
  obtain ⟨z,z0,za,lz⟩ := globalLambda_epsilon_mu_tail A MD up eps Max below
  have Dc := maximal_mu_depth_formula c G jl W (by rw [ep,last]; exact Max)
  dsimp only at Dc
  let dc := (trackingPair r (globalLambda a)).total
  have Dcc : fixedDepth c.rows=some dc := by
    change fixedDepth c.rows=some ((trackingPair r (globalLambda (endpoint c.rows i j))).total) at Dc
    rwa [ep] at Dc
  have U : nth c.rows i j=u := by simp [shape,len,j,nth,entryAt]
  have uc := countable_operands c G i j il le_rfl jl jh.le
  rw [U] at uc
  have un := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il le_rfl)) _
    (actual_operand_mem c il le_rfl jl jh.le)
  rw [U] at un
  have ac := (tEnd_le un).trans_lt uc
  obtain ⟨l,L,Anc⟩ := (refs_admissibility c G.1 G.2.1 i il le_rfl).2 j jl jh
  rw [ep] at Anc
  obtain ⟨S,base,SC⟩ := Scope.ofAnchor L Anc ac
  have C : S.stack.cap=globalLambda a := by rw [SC,ceiling,if_neg (one_lt_of_eps A).ne']
  have ar : a∉range upsilon := by
    intro rt
    obtain ⟨n,F⟩ := eps_root_is_successor A MD rt
    have H : x=segmentMu a := Max
    rw [F,segmentMu_endpoint] at H
    have eq : x=globalLambda a := by rw [F,globalLambda_successor]; exact H
    exact below.ne eq
  have inside : globalLambda a < infOp S.stack.base := by
    rw [base,globalLambda_nonroot (fun ⟨k,h⟩ => ar ⟨k,h.symm⟩)]
    exact (interior_mu_lambda_lt A ar).2
  change globalLambda a=x+z at lz
  let k := c.rows++[[x+1]]
  have E : ers k (i+1) 1=r := by
    rw [appended_head_after_wide c.nonempty [x+1] (W.symm ▸ (by omega : 1<j+1)),W,Nat.add_sub_cancel]
  have good : x+1≤globalLambda a := Order.add_one_le_iff.2 below
  have Z : fixedOps.kappa r (x+1)≤dc := by
    rw [scope_kappa_succ_exact S (epsP₁₉ eps).2 (good.trans_eq C.symm) (good.trans_lt inside)]
    have B : (trackingPair r x).total + 1 ≤ fixedOps.kappa r (x+z) :=
      local_kappa_epsilon_sum S eps z0 (za.trans up) (lz.symm.trans_le (C.symm.le)) (lz.symm.trans_lt inside)
    rw [← lz] at B
    exact B.trans (le_self_add : _ ≤ dc)
  refine ⟨dc,dd,Dcc,Dd,lt_of_lt_of_eq (lt_add_one _) sep.symm,?_⟩
  change value fixedOps k≤_
  rw [literal_kappa_append_value c (x+1),E]
  exact add_le_add_right Z _
#print axioms globalLambda_epsilon_mu_tail
#print axioms local_kappa_epsilon_sum
#print axioms nonmaximal_mu_nu_full_380_5a

#print axioms nonmaximal_mu_nu_exact_separator
#print axioms public_kappa_successor_exact
#print axioms guarded_kappa_incremented_sibling
#print axioms nu_incremented_sibling
end
end LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
