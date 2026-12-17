import LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
namespace LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking)
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure (fullrefs_order)
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W195TerminalDepthNormalization
open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning (headArg)
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth (chainDepth)
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability (rowAt_append)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
noncomputable section
theorem public_pair_from_any_state {C : Block} (s : State C) :
    trackingPair s.stack.fullRefs s.x=localCountableFix s := by
  by_cases N : s.stack.fullRefs=[]
  · have U : s.stack=.unit := by
      cases H : s.stack with
      | unit => rfl
      | push p a => simp [H,Stack.fullRefs,Stack.refs] at N
    have ct := s.inside.trans (infOp_lt_omega1 (s.stack.baseE s.legal) (s.stack.countable_base s.legal))
    rw [trackingPair,if_pos N,dif_pos ct]
    exact (virtual_state_is_global s U ct).symm
  · exact tracking_pair_from_state s N

theorem singleton_kappa_conservation (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (p : Grid) (u y : O)
    (shape : c.rows=p++[[u]]) (N : indexOf c=some (.kappa y)) (D : ec c=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  let i := p.length+1
  let x := tEnd u
  let a := (unit c.rows i).value
  let refs := rs c.rows i 0
  have len : c.rows.length=i := by simp [i,shape]
  have W : (rowAt c.rows i).length=1 := by simp [i,shape,rowAt]
  have last : lastEnd c.rows i=x := by simp [shape,i,x,lastEnd,rowAt]
  have X : endpoint c.rows i 1=x := by simp [shape,i,x,endpoint,nth,entryAt]
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [W]; rfl
  have N' : choose 1 a x=some (.kappa y) := by
    change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_ at N
    rwa [len,W,mb,last] at N
  have lea : a≤x := by
    change (unit c.rows (p.length+1)).value≤tEnd u
    rw [shape]
    exact unit_le_initial_singleton p u (shape ▸ good_regular c G.1 nz)
  have up : a < x := by
    refine lea.lt_of_ne ?_
    intro E
    have bad := (choose_none_iff 1 a x).2 (.inr (.inl ⟨rfl,E⟩))
    rw [bad] at N'
    contradiction
  have nr : x∉range upsilon := by
    intro H
    have bad := (choose_none_iff 1 a x).2 (.inl ⟨up,H⟩)
    rw [bad] at N'
    contradiction
  have ne : ¬ IsEps x := by
    intro e
    simp [choose,nr,up,up.ne,e] at N'
  have Q : y=log ω (x/a) := by
    rcases choose_kappa_data N' with L|R
    · exact L.2.2
    · exact (R.1 rfl).elim
  have nU := (good_regular c G.1 nz).pos [u] (by simp [shape]) u (by simp)
  have xp : IsAddPrincipal x := tEnd_spec nU
  have ct : x < ω₁ := (tEnd_le nU).trans_lt (G.2.2 [u] (by simp [shape]) u (by simp))
  have il : 1 ≤ i := by simp [i]
  obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i il len.ge).1
  obtain ⟨S,B,C⟩ := Scope.ofAnchor L A (up.trans ct)
  change S.stack.base=a at B
  have Cap : x ≤ S.stack.cap := X.symm ▸ cap.trans_eq C.symm
  have Ins : x < infOp S.stack.base := by
    refine (Cap.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro E
    exact nr ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
      ((S.stack.shared_inf S.legal).symm.trans E.symm)⟩
  obtain ⟨Cb,s,sx,sb,sr,sp⟩ := above_base_actual_state S (B.trans_lt up) Cap Ins
  rw [B] at sb
  have U : s.stack.base < s.x := by rw [sb,sx]; exact up
  have P : IsAddPrincipal s.x := sx.symm ▸ xp
  have E : ¬ IsEps s.x := sx.symm ▸ ne
  have L := current_quotient_guard
    (LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) U s.inside P E
  have yE : log ω (s.x/s.stack.base)=y := by rw [sx,sb,← Q]
  let t := s.cut (log ω (s.x/s.stack.base)) L.1
  have R : t.stack.fullRefs=refs := sr
  have tX : t.x=y := yE
  have Hd := congrArg Prod.snd (fixed_log (fun z h => (globalFix z (h.trans Cb.small)).2) s P U E)
  have Hd' : (localCountableFix s).2=(localCountableFix t).total := Hd
  have V := public_pair_from_any_state t
  rw [R,tX] at V
  have callEq : (trackingPair refs x).2=(trackingPair refs y).total := by rw [sp,Hd',V]
  have below : y≤endpoint c.rows i 1 := by rw [X,← sx,← yE]; exact L.1
  have compare : trackingPair (ers c.rows i 1) y=trackingPair refs y :=
    selected_head_pair_below c G T nz (i:=p.length) (by rw [len]; simp [i]) below
  let dc := (trackingPair refs y).total
  have dep : fixedDepth c.rows=some dc := by
    unfold fixedDepth chainDepth
    rw [len]
    dsimp only
    rw [W,if_pos le_rfl,last,callEq]
  have Dshape : d.rows=c.rows++[[y]] := Option.some.inj (D.symm.trans (by rw [ec,N]; rfl))
  have er : ers d.rows (c.rows.length+1) 1=ers c.rows i 1 := by
    rw [Dshape,appended_head_ers c.nonempty [y],len,W]
  obtain ⟨dd,depth,eq⟩ := maximal_kappa_value_depth c d G nz Td N D
  rw [er,compare] at eq
  exact ⟨dc,dd,dep,depth,eq⟩

theorem maximal_mu_kappa_conservation (c d : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Max : tEnd v=segmentMu (tEnd u))
    (N : indexOf c=some (.kappa y)) (D : ec c=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  let i := p.length+1
  let j := pre.length+1
  let a := tEnd u
  let x := tEnd v
  let refs := rs c.rows i j
  have len : c.rows.length=i := by simp [shape,i]
  have il : 1 ≤ i := by simp [i]
  have jl : 1 ≤ j := by simp [j]
  have W : (rowAt c.rows i).length=j+1 := by simp [shape,i,j,rowAt,Nat.add_assoc]
  have X : endpoint c.rows i j=a := by simp [shape,i,j,a,endpoint,nth,entryAt]
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (W.symm ▸ (by omega : 1 < j+1)),W,Nat.add_sub_cancel,X]
  have last : lastEnd c.rows i=x := by simp [shape,i,x,lastEnd,rowAt]
  have N' : choose (j+1) a x=some (.kappa y) := by
    change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_ at N
    rwa [len,W,mb,last] at N
  have Y : y=segmentLambda a := by
    rcases choose_kappa_data N' with h | ⟨_,_,h|⟨bad,_⟩⟩
    · omega
    · exact h
    · rw [show x=segmentMu a from Max] at bad
      exact (lt_irrefl _ bad).elim
  have md : ¬ IsLimitUpsilonRoot a := X ▸ G.2.1 i j il len.ge jl (W.symm ▸ Nat.lt_succ_self j)
  have yy : y=globalLambda a := Y.trans (show globalLambda a=segmentLambda a by rw [globalLambda,dif_neg md]).symm
  let dc := (trackingPair refs y).total
  have dep : fixedDepth c.rows=some dc := by
    have H := maximal_mu_depth_formula c G jl (len.symm ▸ W) (by rw [len,last,X]; exact Max)
    dsimp only at H
    rwa [len,X,← yy] at H
  have Dshape : d.rows=c.rows++[[y]] := Option.some.inj (D.symm.trans (by rw [ec,N]; rfl))
  have er : ers d.rows (c.rows.length+1) 1=refs := by
    rw [Dshape,appended_head_after_wide c.nonempty [y] (by rw [len,W]; omega),len,W,Nat.add_sub_cancel]
  obtain ⟨dd,depth,eq⟩ := maximal_kappa_value_depth c d G nz Td N D
  rw [er] at eq
  exact ⟨dc,dd,dep,depth,eq⟩

theorem full_380_4c (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (D : ec c=some d.rows)
    (shape : (∃ (p : Grid) (u : O), c.rows=p++[[u]]) ∨
      ∃ (p : Grid) (pre : List O) (u v : O), c.rows=p++[pre++[u,v]] ∧ tEnd v=segmentMu (tEnd u)) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  cases N : indexOf c with
  | none => simp [ec,N] at D
  | some step =>
    rcases shape with ⟨p,u,P⟩|⟨p,pre,u,v,P,M⟩
    · cases step with
      | kappa y => exact singleton_kappa_conservation c d G T nz Td p u y P N D
      | nu y => exact singleton_nu_conservation c d G T nz p u y P N D
    · cases step with
      | kappa y => exact maximal_mu_kappa_conservation c d G nz Td p pre u v y P M N D
      | nu y => exact maximal_mu_nu_conservation c d G T nz p pre u v y P M N D

#print axioms public_pair_from_any_state
#print axioms singleton_kappa_conservation
#print axioms maximal_mu_kappa_conservation
#print axioms full_380_4c
end
end LogicUnity.CrossRepo.Wilken2021W199KappaConservation
