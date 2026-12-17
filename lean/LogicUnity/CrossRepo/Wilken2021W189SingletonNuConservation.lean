import LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
namespace LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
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
noncomputable section
theorem above_base_actual_state {r : List O} (S : Scope r) {x : O}
    (up : S.stack.base < x) (cap : x ≤ S.stack.cap) (ins : x < infOp S.stack.base) :
    ∃ C : Block, ∃ s : State C, s.x=x ∧ s.stack.base=S.stack.base ∧
      s.stack.fullRefs=r ∧ trackingPair r x=localCountableFix s := by
  by_cases N : r=[]
  · have ct := ins.trans (infOp_lt_omega1 (S.stack.baseE S.legal) (S.stack.countable_base S.legal))
    have x0 := ((S.stack.base_one_le S.legal).trans_lt up).bot_lt.ne'
    let t := rootState x ct
    have Z := S.refs.trans N
    have un : S.stack=.unit := by
      cases h : S.stack with
      | unit => rfl
      | push p a => simp [h,Stack.fullRefs,Stack.refs] at Z
    have w : S.block.width=0 := by
      have z : segPrefix S.block.limit S.block.width=[] := (List.append_eq_nil_iff.1 Z).1
      have H := congrArg List.length z
      simpa [Wilken2021.segPrefix_length] using H
    have F : S.stack.base=max (upsilon S.block.limit) 1 := by
      rw [un]
      change S.block.floor=_
      simp [Block.floor,w]
    have zz : upsilonSeg x=(S.block.limit,0) := by
      apply upsilonSeg_unique S.block.valid
      · simpa using (le_max_left _ _ : upsilon S.block.limit ≤ max (upsilon S.block.limit) 1).trans
          (F.symm.trans_le up.le)
      · rw [F,← upsilon_add_one] at ins
        simpa using ins
    refine ⟨_,t,rfl,?_,?_,?_⟩
    · change (blockOf x ct).floor=S.stack.base
      simp [Block.floor,blockOf,zz,F]
    · change segPrefix (upsilonSeg x).1 (upsilonSeg x).2++[]=r
      simp [zz,N,segPrefix]
    · rw [trackingPair,if_pos N,dif_pos ct,globalFix_unfold ct x0]
  · let s : State S.block := ⟨S.stack,x,S.legal,cap,ins⟩
    have P := tracking_pair_from_state s (S.refs.symm ▸ N)
    change trackingPair S.stack.fullRefs x=localCountableFix s at P
    rw [S.refs] at P
    exact ⟨_,s,rfl,rfl,S.refs,P⟩

theorem singleton_nu_conservation (c d : IndexChain) (G : GuardedRegular c) (T : Wilken2021W52TrackingChain.Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (u y : O) (shape : c.rows=p++[[u]])
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  let i := p.length+1
  let x := tEnd u
  let a := (unit c.rows i).value
  have len : c.rows.length=i := by simp [shape,i]
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := len.ge
  have endU : endpoint c.rows i 1=x := by simp [shape,i,x,endpoint,nth,entryAt]
  have Pick : choose 1 a x=some (.nu y) := by
    have N' : indexOf c=choose 1 a x := by
      change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_
      rw [len]
      have rr : rowAt c.rows i=[u] := by simp [shape,i,rowAt]
      change choose (rowAt c.rows i).length (baseAt c.rows i (rowAt c.rows i).length).value (tEnd ((rowAt c.rows i).getLastD 0))=_
      rw [rr]
      rfl
    exact N'.symm.trans N
  obtain ⟨up,eps,nr,yEq⟩ := choose_nu_data Pick
  have nU := (good_regular c G.1 nz).pos [u] (by simp [shape]) u (by simp)
  have ct : x < ω₁ := (tEnd_le nU).trans_lt (G.2.2 [u] (by simp [shape]) u (by simp))
  obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i il ih).1
  obtain ⟨S,B,C⟩ := Scope.ofAnchor L A (up.trans ct)
  have Cap : x ≤ S.stack.cap := endU.symm ▸ cap.trans_eq C.symm
  have Inside : x < infOp S.stack.base := by
    refine (Cap.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro E
    exact nr ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
      ((S.stack.shared_inf S.legal).symm.trans E.symm)⟩
  obtain ⟨Cb,s,sx,sb,sr,sp⟩ := above_base_actual_state S (B.trans_lt up) Cap Inside
  rw [B] at sb
  have eu : tEnd u=s.x := sx.symm
  have e : IsEps s.x := sx.symm ▸ eps
  have uP : s.stack.base<s.x := by rw [sb,sx]; exact up
  let m := s.enter.μ
  let z := (epsilonCall s e uP).dst
  have shz : z.stack=s.enter := (epsilonCall_shape s e uP).1
  have xz : z.x=s.enter.cap := (epsilonCall_shape s e uP).2
  have mEq : y=m := yEq.trans (sx ▸ (mu_data s e uP).1)
  have Dshape : d.rows=p++[[u,m]] := by
    have r := (Option.some.inj ((by rw [ec,N]; rfl : ec c=some (append c.rows (.nu y))).symm.trans D)).symm
    rw [shape,mEq,append_nu_form] at r
    exact r
  have Gd := guarded_step_closure c d G nz D
  have dn : d.rows≠[[0]] := by
    intro D0
    have Q := congrArg List.getLast? (Dshape.symm.trans D0)
    simp at Q
  have dl : d.rows.length=i := by simp [Dshape,i]
  have w : (rowAt d.rows i).length=2 := by simp [Dshape,i,rowAt]
  have Td : Wilken2021W52TrackingChain.Tracking d := (tracking_step_iff_guard c d G nz T D).2 (by
    intro bad
    rw [dl,w] at bad
    omega)
  have sr' : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0 := by rw [← shape]; exact sr
  obtain ⟨_,enterR⟩ := nu_entry_general p [] u s eu e uP (shape ▸ G.1.1) sr'
  have er : s.enter.fullRefs=rs d.rows i 1 := by simpa [Dshape,i,m] using enterR
  have En : s.enter.fullRefs≠[] := by simp [State.enter,Stack.fullRefs,Stack.refs]
  have Ez : z.stack.fullRefs≠[] := shz.symm ▸ En
  let dd := (localCountableFix z).total
  let n := nuPrincipal s.enter.fullRefs m
  let dc := n+dd
  have Dp : fixedDepth c.rows=some dc := by
    have E' := congrArg Prod.snd (fixed_epsilon (fun t h => (globalFix t (h.trans Cb.small)).2) s e uP)
    have EF : (localCountableFix s).2=dc := E'
    unfold fixedDepth chainDepth
    rw [len]
    dsimp only
    rw [show (rowAt c.rows i).length=1 by simp [shape,i,rowAt],if_pos le_rfl]
    change some (trackingPair (rs c.rows i 0) (lastEnd c.rows i)).2=_
    rw [show lastEnd c.rows i=x by simp [shape,i,x,lastEnd,rowAt],sp,EF]
  have μP := (mu_principal_pos s e uP).1
  have m1 := (mu_principal_pos s e uP).2
  have DB : (maxBase d.rows i).value=s.x := by
    change (baseAt d.rows i (rowAt d.rows i).length).value=_
    rw [base_previous_column _ _ _ (w.symm ▸ (by decide : 1 < (2:ℕ))),w]
    simpa [Dshape,i,endpoint,nth,entryAt] using eu
  have de : lastEnd d.rows i=m := by simpa [Dshape,i,lastEnd,rowAt] using tEnd_of_principal μP.1 μP.2
  have MD : ¬ IsLimitUpsilonRoot s.x := by
    rintro ⟨j,_,J⟩
    exact (interior_not_root s uP) ⟨j,J.symm⟩
  have Λ : globalLambda s.x=s.enter.cap := by
    rw [globalLambda,dif_neg MD]
    exact (mu_data s e uP).2.1
  have Dw : fixedDepth d.rows=some dd := by
    unfold fixedDepth chainDepth
    rw [dl]
    dsimp only
    rw [w,if_neg (by decide : ¬(2:ℕ)≤1),DB,guardedMu,if_pos ⟨e,MD⟩]
    dsimp only
    rw [de,(mu_data s e uP).1,if_neg (lt_irrefl _),if_pos rfl,Λ,← er,← shz]
    rw [show z.stack.cap=z.x by rw [shz,xz]]
    change some ((trackingPair z.stack.fullRefs z.x).1 + (trackingPair z.stack.fullRefs z.x).2)=_
    rw [tracking_pair_from_state z Ez]
  let S' : Scope s.enter.fullRefs := ⟨Cb,s.enter,s.enter_legal e uP,rfl⟩
  have valN : fixedOps.nu s.enter.fullRefs m=n := fixed_nu_principal En S' le_rfl μP m1
  have H' : rs d.rows i 0=rs c.rows i 0 := by
    rw [Dshape,shape]
    exact same_head_refs p (by simp : ([u,m] : List O)≠[]) (by simp : ([u] : List O)≠[]) rfl
  have head_eq : tailValue fixedOps d.rows i 1=tailValue fixedOps c.rows i 1 := by
    rw [actual_head_kappa d Gd Td dn (i:=p.length) (by rw [dl]; simp [i]),
      actual_head_kappa c G T nz (i:=p.length) (by rw [len]; simp [i])]
    change fixedOps.kappa (rs d.rows i 0) (endpoint d.rows i 1)=fixedOps.kappa (rs c.rows i 0) (endpoint c.rows i 1)
    rw [H',endU]
    congr 1
    simp [Dshape,i,x,endpoint,nth,entryAt]
  let old := value fixedOps c.rows
  let ht := tailValue fixedOps c.rows i 1
  have R0 : old≠0 := by
    have K := evaluation_row_handoff c G nz (i:=p.length) (by rw [len]; simp [i])
    have E : old=valueAt fixedOps c.rows i 1 := by unfold old value; rw [len]; simp [shape,i,rowAt]
    exact (K.bot_lt.trans_eq E.symm).ne'
  have last : tEnd old=ht := by
    change tEnd (value fixedOps c.rows)=tailValue fixedOps c.rows i 1
    unfold value
    rw [len,show (rowAt c.rows i).length=1 by simp [shape,i,rowAt]]
    exact actual_head_value_terminal c G nz il ih
  have htN : ht<n := by
    have E : ht=eval s.enter.fullRefs := by
      change tailValue fixedOps c.rows i 1 = _
      rw [← head_eq,er]
      exact nonfinal_tail_is_eval d Gd Td dn il dl.ge le_rfl (by rw [w]; decide)
    rw [E,← valN]
    exact operator_nu_strict_base ⟨S',En,le_rfl⟩ μP.2
  have valD : value fixedOps d.rows=old+(n-ht) := by
    have Q := value_last_nu_replacement fixedOps p [u] m (by simp)
    change value fixedOps (p++[[u,m]]) =
      value fixedOps (p++[[u]])+
        (fixedOps.nu (rs (p++[[u,m]]) i 1) m-tailValue fixedOps (p++[[u,m]]) i 1) at Q
    rwa [← Dshape,← shape,← er,valN,head_eq] at Q
  let prev := (lastSplit old).1
  have dec : old=prev+ht := (lastSplit_spec R0).1.trans (congrArg (fun y => prev+y) last)
  have np : IsAddPrincipal n := Wilken2021W25Evaluator.evalO_isAddPrincipal _
  refine ⟨dc,dd,Dp,Dw,?_⟩
  change value fixedOps d.rows+dd=old+dc
  rw [valD,dec,add_assoc prev ht,Ordinal.add_sub_cancel_of_le htN.le]
  change prev+n+dd=prev+ht+(n+dd)
  rw [add_assoc prev ht,← add_assoc ht n dd,np.1.add_eq_right htN]
  exact add_assoc prev n dd

#print axioms above_base_actual_state
#print axioms singleton_nu_conservation
end
end LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
