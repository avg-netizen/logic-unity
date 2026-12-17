import LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays
namespace LogicUnity.CrossRepo.Wilken2021W212WideKappaParentBound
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
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure (fullrefs_order)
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

open LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure (intrinsic_cut)
open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair (valid_kappa_smaller)
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation (public_pair_from_any_state)
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa (tracking_kappa_positive)
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail (global_nat scope_nat)

open LogicUnity.CrossRepo.Wilken2021W210KappaSibling
open LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail (global_nat scope_nat)
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure (fullrefs_order)
noncomputable section

private theorem zero_pair {r : List O} (V : ValidKappa r 0) : trackingPair r 0=(0,0) := by
  rcases V with ⟨rfl,c⟩ | ⟨S,ne,⟨_,_⟩|⟨H,_⟩⟩
  · rw [trackingPair,if_pos rfl,dif_pos c]
    exact global_nat 0 c
  · rw [trackingPair,if_neg ne]
    split
    · exact scope_nat _ 0
    · rfl
  · exact ((one_lt_of_eps (opow_infOp (S.stack.baseE S.legal))).bot_lt.ne' H.symm).elim

theorem principal_addend_kappa_upper {r : List O} (p a : O)
    (A : IsAddPrincipal a) (V : ValidKappa r (p+a)) :
    fixedOps.kappa r (p+a) ≤ (trackingPair r p).total+fixedOps.kappa r a := by
  induction p using Ordinal.lt_wf.induction with
  | h p ih =>
    by_cases pt : p<a
    · rw [A.1.add_eq_right pt]
      exact le_add_self
    have ap : a≤p := le_of_not_gt pt
    have p0 : p≠0 := (A.2.bot_lt.trans_le ap).ne'
    let g := ω^log ω p
    have GP : IsAddPrincipal g := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
    have gle : g≤p := opow_log_le_self _ p0
    have ga : a≤g := by
      obtain ⟨n,E⟩ := principal_eq_opow A.1 A.2
      have h := log_mono_right ω ap
      rw [← E,log_opow one_lt_omega0] at h
      exact E ▸ opow_le_opow_right omega0_pos h
    have pow : g*ω=ω^(log ω p+1) := by rw [opow_add,opow_one]
    have plt : p<g*ω := pow.symm ▸ (by
      simpa only [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 p)
    have principalRoof : IsAddPrincipal (g*ω) := by
      rw [pow]
      exact ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
    have whole : p+a<g*ω := principalRoof.1 plt (ap.trans_lt plt)
    by_cases eq : g=p
    · have H := public_same_principal_band_sum (eq ▸ GP) A.2.bot_lt (eq ▸ whole) V
      exact (congrArg Prod.fst H).le
    · let z := p-g
      have gL := gle.lt_of_ne eq
      have zp : 0<z := pos_iff_ne_zero.2 (fun n => gL.not_ge (Ordinal.sub_eq_zero_iff_le.1 n))
      have pe : g+z=p := Ordinal.add_sub_cancel_of_le gle
      have zp' : z<p := by
        have le : z≤p := pe ▸ le_add_self
        refine le.lt_of_ne ?_
        intro h
        exact plt.not_ge (Ordinal.add_eq_right_iff_mul_omega0_le.1 (h ▸ pe))
      have ea : p+a=g+(z+a) := by rw [← add_assoc,pe]
      have za : 0<z+a := (lt_of_lt_of_le zp le_self_add)
      have rz : fixedOps.kappa r (z+a)≤(trackingPair r z).total+fixedOps.kappa r a :=
        ih z zp' (valid_kappa_smaller V (ea.symm ▸ le_add_self))
      have S := public_same_principal_band_sum GP zp (pe.symm ▸ plt)
        (valid_kappa_smaller V (pe.symm ▸ (le_self_add : p≤p+a)))
      have T := public_same_principal_band_sum GP za (ea ▸ whole) (ea ▸ V)
      rw [pe] at S
      have K := congrArg Prod.fst T
      change fixedOps.kappa r (g+(z+a))=(trackingPair r g).total + fixedOps.kappa r (z+a) at K
      rw [← ea] at K
      rw [K,S]
      simp only [Pair.total,add_assoc]
      simpa only [Pair.total,add_assoc] using add_le_add_right rz (trackingPair r g).total

theorem scope_epsilon_base_value {r : List O} (S : Scope r) (R : r≠[])
    (A : IsEps S.stack.base) :
    fixedOps.kappa r S.stack.base=eval r := by
  let a := S.stack.base
  change IsEps a at A
  let s : State S.block := ⟨S.stack,a,S.legal,stack_base_cap S.legal,lt_infOp (.inr A)⟩
  have H := congrArg Prod.fst (public_pair_from_any_state s)
  change fixedOps.kappa S.stack.fullRefs a=(localCountableFix s).1 at H
  rw [S.refs] at H
  rw [H,repaired_principal_cut s (epsP₁₉ A)]
  by_cases U : S.stack=.unit
  · rw [← repaired_principal_cut s (epsP₁₉ A),virtual_kappa_principal_global s U (epsP₁₉ A)]
    have F : r=segPrefix S.block.limit S.block.width := by
      exact S.refs.symm.trans (by rw [U]; simp [Stack.fullRefs,Stack.refs])
    have w0 : S.block.width≠0 := by
      intro z
      apply R
      rw [F,z,segPrefix]
    obtain ⟨n,N⟩ := Nat.exists_eq_succ_of_ne_zero w0
    have root : a=upsilon (S.block.limit+(n:O)+1) := by
      change S.stack.base=_
      rw [U]
      change max (upsilon (S.block.limit+(S.block.width:O))) 1=_
      rw [N,Nat.cast_succ,← add_assoc,max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le]
    have Tc := (thm_3_36_root S.block.valid n).1
    have tE : tsExt a=r := (congrArg tsExt root).trans (Tc.trans ((congrArg (segPrefix S.block.limit) N).symm.trans F.symm))
    have k : paperGlobalPrincipal a=a := by
      unfold paperGlobalPrincipal
      exact if_pos ⟨_,root.symm⟩
    rw [k]
    exact ((congrArg eval tE).symm.trans (Wilken2021W25Evaluator.repaired_thm336.2.2.1 _ (epsP₁₉ A))).symm
  · have lo : S.block.floor<a := by
      cases z : S.stack with
      | unit => exact (U z).elim
      | push p b =>
        have T : S.block.floor<b := by
          have T := S.legal
          rw [z] at T
          exact (p.floor_le T.1).trans_lt T.2.2.1
        exact T.trans_eq (by change b=S.stack.base; rw [z]; rfl)
    have L := stack_last_full S.stack (S.refs.symm ▸ R)
    have Rlast : S.stack.fullRefs=S.stack.fullRefs.dropLast++[a] := by
      have P : S.stack.fullRefs≠[] := S.refs.symm ▸ R
      have c := Option.some.inj ((List.getLast?_eq_some_getLast P).symm.trans L)
      exact (List.dropLast_append_getLast P).symm.trans (congrArg (fun y => S.stack.fullRefs.dropLast++[y]) c)
    have P : S.stack.fullRefs.Pairwise (· < ·) := fullrefs_order S.legal
    have Q : S.stack.fullRefs.filter (fun b => decide (b<a))=S.stack.fullRefs.dropLast := by
      conv_lhs => arg 2; rw [Rlast]
      simp only [List.filter_append,List.filter_cons,decide_eq_false (lt_irrefl a),Bool.false_eq_true,if_false,List.filter_nil,List.append_nil]
      apply List.filter_eq_self.2
      conv at P => arg 2; rw [Rlast]
      intro b Hb
      exact decide_eq_true ((List.pairwise_append.1 P).2.2 _ Hb _ (by simp))
    have mnf : mnfFactors a=[a] := by
      apply mnf_unique (mnf_normal a)
      · exact ⟨by simp,by simp [epsMult₁₉ A,epsP₁₉ A]⟩
      · simpa using mnf_prod (epsP₁₉ A)
    change evalCut (activeCut S.stack a) a=_
    rw [activeCut,if_pos lo,Q,evalCut,mnf]
    simp only [List.length_singleton,lt_self_iff_false,and_false,if_false]
    rw [← Rlast,S.refs]


def wideDepthData (r : List O) (a x : O) : O :=
  if x<segmentMu a then
    (trackingPair r (rhoExt (baseΩ a) x)).total+
      ((1-chiExt (baseΩ a) x : ℕ):O)*eval r
  else (trackingPair r (globalLambda a)).total

theorem wide_critical_kappa_upper {r : List O} {a x b : O} (A : IsEps a)
    (MD : ¬IsLimitUpsilonRoot a) (_X : x≤segmentMu a)
    (cap : ValidKappa r (globalLambda a)) (G : PrincipalGaps r (globalLambda a))
    (base : fixedOps.kappa r a=eval r) (B : b<tailCritical a x) :
    fixedOps.kappa r b≤wideDepthData r a x := by
  have M := (kappa_strict_iff_principal_gaps cap).2 G
  have mono {u v : O} (H : u≤v) (F : v≤globalLambda a) :
      fixedOps.kappa r u≤fixedOps.kappa r v :=
    H.lt_or_eq.elim (fun e => (M u v e F).le) (fun e => e ▸ le_rfl)
  have C := tailCritical_global (z:=x) A MD
  let L := globalLambda a
  let rho := rhoExt (baseΩ a) x
  by_cases sub : x<segmentMu a
  · rw [wideDepthData,if_pos sub]
    change fixedOps.kappa r b ≤ (trackingPair r rho).total+((1-chiExt (baseΩ a) x:ℕ):O)*eval r
    rw [tailCritical,if_pos sub] at C B
    by_cases ch : chiExt (baseΩ a) x=0
    · rw [if_pos ch] at C B
      have lim := isSuccLimit_add rho (isSuccLimit_of_isPrincipal_add (one_lt_of_eps A) (epsP₁₉ A).1)
      have less : rho+a < L+1 := C.lt_of_ne (fun e => not_isSuccLimit_add_one L (e ▸ lim))
      have ok : rho+a≤L := Order.lt_add_one_iff.1 less
      have p := principal_addend_kappa_upper rho a (epsP₁₉ A)
        (valid_kappa_smaller cap ok)
      rw [ch,Nat.sub_zero,Nat.cast_one,one_mul,← base]
      exact (mono B.le ok).trans p
    · rw [if_neg ch] at C B
      have k : rho≤L := Order.lt_add_one_iff.1 ((lt_add_one rho).trans_le C)
      have le : b≤rho := Order.lt_add_one_iff.1 B
      have inside : x < infOp a := sub.trans_le (segmentMu_le_inf A MD)
      have H : chiExt (baseΩ a) x≤1 := by
        rw [chiExt_of_ne inside.ne]
        exact chi_le_one (Ω := baseΩ a) x
      have ch1 : chiExt (baseΩ a) x=1 := by omega
      rw [ch1,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
      exact (mono le k).trans le_self_add
  · rw [wideDepthData,if_neg sub]
    rw [tailCritical,if_neg sub,← show L=segmentLambda a from dif_neg MD] at B
    exact (mono (Order.lt_add_one_iff.1 B) le_rfl).trans le_self_add

theorem wide_parent_kappa_380_5b_of_gaps (c d : IndexChain)
    (G : GuardedRegular c) (T : Tracking c) (Gd : GuardedRegular d) (Td : Tracking d)
    (nz : c.rows≠[[0]]) (W : 1 < (rowAt c.rows c.rows.length).length)
    {y : O} (Y : y≠0) (D : d.rows=c.rows++[[y]])
    (outside : value fixedOps c.rows∉range upsilon) (nonmax : ec c≠some d.rows)
    (gap : PrincipalGaps (rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1))
      (globalLambda (maxBase c.rows c.rows.length).value)) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd < value fixedOps (c.rows++[[y+1]]) ∧
      value fixedOps (c.rows++[[y+1]]) ≤ value fixedOps c.rows+dc := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  let j := w-1
  let a := (maxBase g i).value
  let x := lastEnd g i
  let r := rs g i j
  let dc := wideDepthData r a x
  change PrincipalGaps r (globalLambda a) at gap
  change 1<w at W
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have jl : 1 ≤ j := by dsimp [j]; omega
  have jh : j<w := by dsimp [j]; omega
  have R := row_lookup (g := g) il (show i≤g.length from le_rfl)
  have J : j+1=w := by dsimp [j]; omega
  have b : a=endpoint g i j := by
    change (baseAt g i w).value=_
    rw [base_previous_column _ _ _ W]
  have M : ¬IsLimitUpsilonRoot a := b ▸ G.2.1 i j il le_rfl jl jh
  have A : IsEps a := b ▸ (edge_current G.1.1 il le_rfl jl jh).1
  have q : x=endpoint g i (j+1) := by
    change tEnd ((rowAt g i).getLastD 0)=endpoint g i (j+1)
    rw [endpoint,nth_current il le_rfl (by omega) J.le]
    have ne := c.nonemptyRow _ (List.mem_of_getElem? R)
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne]
    simp [List.getLast_eq_getElem,J,w]
  have nt (k : ℕ) (kl : 1≤k) (kh : k≤w) : nth g i k≠0 :=
    (good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ (actual_operand_mem c il le_rfl kl kh)
  have xBound : x≤segmentMu a := q.trans_le ((tEnd_le (nt _ (by omega) J.le)).trans
    (b ▸ (edge_current G.1.1 il le_rfl jl jh).2))
  have ac : a<ω₁ := b.trans_lt ((tEnd_le (nt j jl jh.le)).trans_lt
    (countable_operands c G i j il le_rfl jl jh.le))
  obtain ⟨l,L,An⟩ := (refs_admissibility c G.1 G.2.1 i il le_rfl).2 j jl jh
  rw [← b] at An
  obtain ⟨S,base,sc⟩ := Scope.ofAnchor L An ac
  change Scope r at S
  have C : S.stack.cap=globalLambda a := by rw [sc,ceiling,if_neg (one_lt_of_eps A).ne']
  have ne : r≠[] := by change rs g i j≠[]; rw [rs_append il jl jh.le]; simp
  have cap : ValidKappa r (globalLambda a) := by
    have H := C.symm.trans_le (stack_cap_le_inf S.legal)
    rcases H.lt_or_eq with lt|eq
    · exact .inr ⟨S,ne,.inl ⟨C.ge,lt⟩⟩
    · have U : S.stack=.unit := by
        by_contra N
        exact (C.symm.trans_lt (S.stack.cap_lt S.legal N)).ne eq
      exact .inr ⟨S,ne,.inr ⟨eq,U⟩⟩
  have kv : fixedOps.kappa r a=eval r := base ▸ scope_epsilon_base_value S ne (base.symm ▸ A)
  have Dc : fixedDepth c.rows=some dc := by
    unfold fixedDepth chainDepth
    change (if w≤1 then _ else _) = _
    rw [if_neg W.not_ge,guardedMu,if_pos ⟨A,M⟩]
    dsimp only
    change (if x<segmentMu a then _ else _) = _
    by_cases sub : x<segmentMu a
    · have tv := nonfinal_tail_is_eval c G T nz il le_rfl jl jh
      rw [if_pos sub,show dc=(wideDepthData r a x) from rfl,wideDepthData,if_pos sub]
      rw [nuDepth,tv]
      rfl
    · have eq : x=segmentMu a := xBound.antisymm (le_of_not_gt sub)
      rw [if_neg sub,if_pos eq,show dc=(wideDepthData r a x) from rfl,wideDepthData,if_neg sub]
      rfl
  obtain ⟨e,E,_,_,dd,Dd,sep⟩ := nonmaximal_kappa_has_sibling c d G T Gd Td Y D outside nonmax
  have yBound := nonmaximal_kappa_successor_below_critical c d G Gd Y D outside nonmax
  change y+1 < (if w≤1 then _ else tailCritical a x) at yBound
  rw [if_neg W.not_ge] at yBound
  have evalB : fixedOps.kappa r (y+1)≤dc := wide_critical_kappa_upper A M xBound cap gap kv yBound
  let k := g++[[y+1]]
  have eref : ers k (i+1) 1=r := by rw [appended_head_after_wide c.nonempty [y+1] W]
  have vk : value fixedOps k=value fixedOps g+fixedOps.kappa r (y+1) := by
    have kl : k.length=i+1 := by simp [k,i]
    have kw : (rowAt k (i+1)).length=1 := by simp [k,i,rowAt]
    have YK : nth k (i+1) 1=y+1 := by simp [k,i,nth,entryAt]
    unfold value
    rw [kl,kw,valueAt,show indexValue fixedOps k (i+1) 1=fixedOps.kappa r (y+1) by
      rw [indexValue,evalArgument,if_pos rfl,eref,YK]]
    change valueAt fixedOps k i (rowAt k i).length+_ = _
    rw [rowAt_append [[y+1]] il le_rfl,valueAt_append_rows fixedOps c.nonempty [[y+1]] le_rfl]
  refine ⟨dc,dd,Dc,Dd,?_,?_⟩
  · rw [E] at sep
    rw [sep]
    exact lt_add_one _
  · change value fixedOps k≤_
    rw [vk]
    exact add_le_add_right evalB _

#print axioms wide_critical_kappa_upper
#print axioms wide_parent_kappa_380_5b_of_gaps

#print axioms principal_addend_kappa_upper
#print axioms scope_epsilon_base_value
end
end LogicUnity.CrossRepo.Wilken2021W212WideKappaParentBound
