import LogicUnity.CrossRepo.DotWilkenBridgeNuOrder
import LogicUnity.CrossRepo.Wilken2021W215EpsilonBaseRay
import LogicUnity.CrossRepo.DotWilkenBridgeDepthCone

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstMultiplicationCone
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W26PrincipalComponents (eval nuPrincipal nu_fiber)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W211KappaPrincipalRays
open Wilken2021W215EpsilonBaseRay (scope_principal_base_factor)
open DotWilkenBridgeEpsilonGridIdentity
noncomputable section
set_option maxHeartbeats 600000

private theorem factor_le_prod {l : List O} (h : InMNF l) {x : O} (m : x∈l) :
    x ≤ l.prod := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    have R : InMNF l := ⟨(List.pairwise_cons.1 h.1).2,
      fun z hz=>h.2 z (List.mem_cons_of_mem _ hz)⟩
    rw [List.prod_cons]
    rcases List.mem_cons.1 m with rfl|M
    · exact Ordinal.le_mul_left _ (mnf_prod_principal R).2.bot_lt
    · have yp : 1 ≤ y := (h.2 y (by simp)).1.2.le
      have T : l.prod ≤ y*l.prod := by
        simpa only [one_mul] using mul_le_mul_left yp l.prod
      exact (ih R M).trans T

theorem mnf_entries_le_epsilon_of_lt_ωpower {a b : O} (A : IsEps a)
    (P : IsAddPrincipal b) (L : b < a^ω) : ∀ y∈mnfFactors b, y ≤ a := by
  intro y Y
  by_contra! E
  have Q := (mnf_normal b).2 y Y
  have p := mult_ge_powOmega A Q.1 E
  exact L.not_ge (p.trans ((factor_le_prod (mnf_normal b) Y).trans_eq (mnf_prod P)))

theorem repaired_nu_principal_inside_first_multiplication_cone {a b : O}
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (P : IsAddPrincipal b)
    (B : 1 < b) (M : b ≤ muBase 1 a) (L : b < a^ω) (S : Scope [a])
    (SM : S.stack.μ=muBase 1 a) :
    fixedOps.nu [a] b=a*b := by
  have ai := eps_first_sector_bho_inf H
  let g := mnfFactors b
  have gp : g.prod=b := mnf_prod P
  have gn : g≠[] := by
    intro h
    rw [h,List.prod_nil] at gp
    exact B.ne gp
  have ts : tsBase 1 a=[a] := by
    have E := first_sector_epsilon_own_index A H
    have Z := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
    simpa [tsExt,Z,upsilon_zero,tsBase] using E
  have C := case2_join_base (.inl rfl : IsE1 (1:O))
    (epsP₁₉ A) (one_lt_of_eps A) ai (c:=[]) ts A (one_lt_of_eps A)
    (one_lt_of_eps A) ai g gn (mnf_normal b)
    (mnf_entries_le_epsilon_of_lt_ωpower A P L) (gp ▸ M)
  have tAB : tsBase 1 (a*b)=[a,b] := by
    simpa only [gp,ts,List.cons_append,List.nil_append] using C
  have bc := M.trans_lt (evalMuBounds (.inl rfl : IsE1 (1:O)) A (one_lt_of_eps A) ai).2
  have bi : b < infOp 1 :=
    bc.trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr A) (one_lt_of_eps A).le ai)
  have AB : a*b < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 ai bi
  have Z := upsilonSeg_eq_zero_iff.2 (AB.trans_eq upsilon_one.symm)
  have E : tsExt (a*b)=[a,b] := by
    simpa [tsExt,Z,upsilon_zero,tsBase] using tAB
  rw [fixed_nu_principal (by simp) S (SM.symm ▸ M) P B]
  exact ((nu_fiber (r:=[a]) (b:=b) (eval_mul_principal (epsP₁₉ A) P)).1 E).2.symm

theorem epsilon_pow_omega_lt_next (a : O) (A : IsEps a) :
    a^ω < HeightStopsTerminalCaps.nextEps a := by
  have N := NativeMuFirstLevel.nextEps_spec a
  have ne := N.2.1
  have W : (ω:O) < HeightStopsTerminalCaps.nextEps a :=
    ((opow_one (ω:O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2
      (one_lt_of_eps ne))).trans_eq ne
  rw [←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,A]]
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 ((epsMult₁₉ ne).1 N.1 W)).trans_eq ne

theorem epsilon_own_scope_top_power {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (M : a^ω ≤ muBase 1 a)
    (S : Scope [a]) (SM : S.stack.μ=muBase 1 a) :
    fixedOps.nu [a] (a^ω)=a^ω := by
  let b : O := a^ω
  have a1 := one_lt_of_eps A
  have aI := eps_first_sector_bho_inf H
  have ts : tsBase 1 a=[a] := by
    have E := first_sector_epsilon_own_index A H
    have Z := upsilonSeg_eq_zero_iff.2 (aI.trans_eq upsilon_one.symm)
    simpa [tsExt,Z,upsilon_zero,tsBase] using E
  have bI : b < infOp 1 := by
    have U := (evalMuBounds (.inl rfl : IsE1 (1:O)) A a1 aI).2
    exact (M.trans_lt U).trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr A) a1.le aI)
  have L : a < b := by
    conv_lhs => rw [←opow_one a]
    exact (opow_lt_opow_iff_right a1).2 one_lt_omega0
  have Q : b=(ω:O)^(ω^(a+1)) := by rw [opow_add_one,A,opow_mul,A]
  have pb : IsAddPrincipal b := ⟨Q.symm ▸ isPrincipal_add_omega0_opow _,
    Q.symm ▸ opow_ne_zero _ omega0_pos.ne'⟩
  have mb : IsMultPrincipal b := ⟨Q.symm ▸ isPrincipal_mul_omega0_opow_opow _,a1.trans L⟩
  obtain ⟨v,vne,E,_⟩ := tsBase_prefix_of_mu (.inl rfl : IsE1 (1:O)) A a1 b L pb mb bI M
  rw [ts] at E
  obtain ⟨r,z,Z,pr,prop⟩ := (lemma_3_21_full (.inl rfl : IsE1 (1:O)) pb
    (a1.trans L).le bI).2.2.2.1
  have last := ((lemma_3_21_full (.inl rfl : IsE1 (1:O)) pb (a1.trans L).le bI).2.1 mb).1
  rw [Z] at last
  simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] at last
  subst z
  have R : r=[a] := by
    cases r with
    | nil => simp at Z; have f := congrArg List.head? (Z.symm.trans E); simp at f; exact (L.ne f.symm).elim
    | cons x r =>
      have f := congrArg List.head? (Z.symm.trans E)
      simp only [List.cons_append,List.head?_cons,Option.some.injEq] at f
      subst x
      cases r with
      | nil => rfl
      | cons y r =>
        have xy := (List.pairwise_cons.1 pr).1 y (by simp)
        have J := prop y (by simp)
        exact ((HeightStopsTerminalCaps.nextEps_le_of_lt_eps xy J.1).trans_lt J.2.2).not_ge
          (epsilon_pow_omega_lt_next a A).le |>.elim
  have seg := upsilonSeg_eq_zero_iff.2 (bI.trans_eq upsilon_one.symm)
  have z : tsExt b=[a,b] := by
    simpa [tsExt,seg,upsilon_zero,tsBase] using (Z.trans (by rw [R]; rfl))
  rw [fixed_nu_principal (by simp) S (SM.symm ▸ M) pb (a1.trans L)]
  exact ((nu_fiber (r:=[a]) (b:=b) pb).1 z).2.symm

theorem repaired_nu_principal_at_or_below_first_multiplication_cone {a b : O}
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (P : IsAddPrincipal b)
    (B : 1 < b) (M : b ≤ muBase 1 a) (L : b ≤ a^ω) (S : Scope [a])
    (SM : S.stack.μ=muBase 1 a) :
    fixedOps.nu [a] b=a*b := by
  rcases L.lt_or_eq with L|rfl
  · exact repaired_nu_principal_inside_first_multiplication_cone A H P B M L S SM
  · rw [epsilon_own_scope_top_power A H M S SM]
    rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]

open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open DotWilkenBridgeDepthCone (local_kappa_depth_below)

private theorem prod_lt_epsilon {a : O} (A : IsEps a) {s : List O}
    (H : ∀ x∈s, x < a) : s.prod < a := by
  induction s with
  | nil => simpa using one_lt_of_eps A
  | cons x s IH =>
    change x*s.prod < a
    exact (epsMult₁₉ A).1 (H x (by simp)) (IH (fun y Y => H y (by simp [Y])))

theorem principal_mnf_head_in_first_cone {a x : O} (A : IsEps a)
    (P : IsAddPrincipal x) (L : a < x) (X : x < a^ω) :
    mnfHead x=a ∧ 1 < (mnfFactors x).length := by
  have fs := mnf_entries_le_epsilon_of_lt_ωpower A P X
  have prod := mnf_prod P
  cases E : mnfFactors x with
  | nil =>
    rw [E,List.prod_nil] at prod
    exact ((one_lt_of_eps A).trans L).ne' prod.symm |>.elim
  | cons b r =>
    have ba := fs b (by simp [E])
    have Q : b=a := by
      by_contra n
      have lt := ba.lt_of_ne n
      have order := (mnf_normal x).1
      rw [E] at order
      have H : ∀ y∈mnfFactors x, y < a := by
        intro y Y
        rw [E] at Y
        rcases List.mem_cons.1 Y with rfl|Y
        · exact lt
        · exact ((List.pairwise_cons.1 order).1 _ Y).trans_lt lt
      exact L.not_ge (show x ≤ a from prod ▸ (prod_lt_epsilon A H).le)
    constructor
    · simp [mnfHead,E,Q]
    · cases r with
      | nil => simp [E,Q] at prod; exact (L.ne prod).elim
      | cons y r => simp [E]

private theorem scope_singleton_refs {C : Block} (l : C.limit=0) (w : C.width=0)
    (a : O) : (Stack.push (Stack.unit : Stack C) a).fullRefs=[a] := by
  simp [Stack.fullRefs,Stack.refs,w,l,segPrefix]

private theorem epsilon_scope_local_principal_eq {C : Block} {s : State C} {a : O}
    (l : C.limit=0) (w : C.width=0) (S : s.stack=.push .unit a)
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (P : IsAddPrincipal s.x) (L : a < s.x) (X : s.x < a^ω) :
    (localCountableFix s).1=s.x := by
  have B : s.stack.base=a := by rw [S]; rfl
  have F : s.stack.fullRefs=[a] := S ▸ scope_singleton_refs l w a
  let Sc : Scope [a] := ⟨C,s.stack,s.legal,F⟩
  obtain ⟨m,mn⟩ := principal_mnf_head_in_first_cone A P L X
  have eq := scope_principal_base_factor Sc (by simp) P
    (show Sc.stack.base < s.x by change s.stack.base < s.x; rwa [B])
    s.cap s.inside (show mnfHead s.x=Sc.stack.base by change mnfHead s.x=s.stack.base; rwa [B]) mn
  have K := congrArg Prod.fst (tracking_pair_from_state s (by rw [F]; simp))
  change fixedOps.kappa s.stack.fullRefs s.x=(localCountableFix s).1 at K
  rw [F,eq] at K
  have V : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A)
      (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H)
  rw [V,←m,mnf_split P] at K
  exact K.symm

theorem local_singleton_total_below_additive_cut {C : Block} {a d : O}
    (l : C.limit=0) (w : C.width=0) (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (aD : a < d) (D : IsAddPrincipal d) (dω : d ≤ a^ω)
    (s : State C) (S : s.stack=.push .unit a) (X : s.x < d) :
    (localCountableFix s).total < d := by
  have floor : C.floor=1 := by simp [Block.floor,l,w,upsilon_zero]
  induction s using wfCalls.induction with
  | h s IH =>
    have base : s.stack.base=a := by rw [S]; rfl
    by_cases low : s.x < a
    · let u : State C := ⟨.unit,s.x,trivial,
          by change s.x ≤ infOp C.floor; rw [floor]; exact (low.trans (eps_first_sector_bho_inf H)).le,
          by change s.x < infOp C.floor; rw [floor]; exact low.trans (eps_first_sector_bho_inf H)⟩
      have E := repaired_erase_above s.x s u a rfl rfl S low
      have ub : u.stack.base < a := by change C.floor < a; rw [floor]; exact one_lt_of_eps A
      obtain ⟨k,dp⟩ := local_kappa_depth_below floor A H u low ub
      rw [E]
      exact ((principal_of_eps A) k dp).trans aD
    · have ax : a ≤ s.x := le_of_not_gt low
      by_cases p : IsAddPrincipal s.x
      · by_cases hit : s.x=a
        · have SB : s.x=s.stack.base := hit.trans base.symm
          have v : (localCountableFix s).1=a := by
            let v : State C := ⟨s.stack,s.stack.base,s.legal,stack_base_cap s.legal,lt_infOp (s.stack.baseE s.legal)⟩
            have ext : s=v := by
              obtain ⟨stack,x,legal,cap,inside⟩ := s
              change x=stack.base at SB
              subst x
              rfl
            have F : s.stack.fullRefs=[a] := S ▸ scope_singleton_refs l w a
            have E := local_kappa_at_stack_base s.stack s.legal (by rw [F]; simp) (base.symm ▸ A)
            change (localCountableFix v).1=eval s.stack.fullRefs at E
            rw [←ext,F] at E
            exact E.trans ((DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval
              (epsP₁₉ A) (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H))
          have z : (localCountableFix s).2=0 := by
            rw [localCountableFix,localFix_unfold,repairedBody,body]
            simp [selectPlan,hit,(one_lt_of_eps A).pos.ne',epsP₁₉ A,base]
          simpa [Pair.total,v,z] using aD
        · have u : a < s.x := ax.lt_of_ne (Ne.symm hit)
          have up : s.stack.base < s.x := base ▸ u
          have ee : ¬IsEps s.x := by
            intro e
            have m : IsMultPrincipal s.x := by
              have hh := isPrincipal_mul_omega0_opow_opow s.x
              unfold IsEps at e
              rw [e,e] at hh
              exact ⟨hh,(one_lt_of_eps A).trans u⟩
            exact (X.trans_le dω).not_ge (mult_ge_powOmega A m u)
          let Q := Wilken2021W44CanonicalCallGuards.current_quotient_guard
            (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
            (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside p ee
          let c := cutCall s _ Q.1 Q.2
          have dt := IH c.dst c.smaller S (Q.1.trans_lt X)
          have k := epsilon_scope_local_principal_eq l w S A H p u (X.trans_le dω)
          rw [Pair.total,k,localCountableFix,fixed_log _ s p up ee]
          exact D.1 X dt
      · have x0 : s.x≠0 := ((one_lt_of_eps A).pos.trans_le ax).ne'
        let K := chosenCut s x0 p
        let g := cutCall s K.g K.gle K.g_smaller
        let r := cutCall s K.d K.dle K.d_smaller
        have gB := IH g.dst g.smaller S (K.gle.trans_lt X)
        have rB := IH r.dst r.smaller S (K.dle.trans_lt X)
        rw [Pair.total,localCountableFix,fixed_sum _ s x0 p,add_assoc]
        exact D.1 gB rB

open Wilken2021W37FullLocalNu (queried depthOffset)
open Wilken2021W85ReferenceStackRealization (nu_query_scope)
open DotWilkenBridgeNuRayReduction (fixedOffset public_nu_finite_principal_ray)
open DotWilkenBridgeNuOrder (ν_strict_of_principal_double_comparison)

private def firstBlock : Block :=
  ⟨0,0,.inl rfl,by simpa [upsilon_zero] using (one_lt_omega0.trans omega0_lt_omega_one)⟩

private def firstSingleton (a : O) (A : IsEps a) (ai : a < infOp 1) : Scope [a] where
  block := firstBlock
  stack := .push .unit a
  legal := by
    have F : firstBlock.floor=1 := by simp [firstBlock,Block.floor,upsilon_zero]
    exact ⟨trivial,A,by change firstBlock.floor < a; rw [F]; exact one_lt_of_eps A,
      by change a < infOp firstBlock.floor; rwa [F],
      by change a ≤ infOp firstBlock.floor; rw [F]; exact ai.le,
      by change a ≤ infOp firstBlock.floor; rw [F]; exact ai.le⟩
  refs := scope_singleton_refs rfl rfl a

private theorem first_singleton_mu {a : O} (A : IsEps a) (ai : a < infOp 1) :
    (firstSingleton a A ai).stack.μ=muBase 1 a := by
  change muBase firstBlock.floor a = _
  simp [firstBlock,Block.floor,upsilon_zero]

private theorem first_singleton_inf {a : O} (A : IsEps a) (ai : a < infOp 1) :
    (firstSingleton a A ai).stack.μ < oneInf (baseΩ a) := by
  rw [first_singleton_mu]
  have E := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ A) (one_lt_of_eps A).le ai
  rw [baseΩ_one] at E
  have D := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) A
    (one_lt_of_eps A) (by simpa only [baseΩ_one] using E)
  rw [baseΩ_one] at D
  simpa only [muBase,baseΩ_one] using
    (lemma_3_7_bounds stdLadder (baseLadder (.inr A)) (baseΩ_zero a) E D).2

theorem repaired_principal_double_comparison_first_cone {a q : O}
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (Q : IsAddPrincipal q) (q1 : 1 < q) (M : q*ω ≤ muBase 1 a) (L : q*ω ≤ a^ω) :
    fixedOps.nu [a] (q*2) < fixedOps.nu [a] (q*ω) := by
  have ai := eps_first_sector_bho_inf H
  let S := firstSingleton a A ai
  have SM : S.stack.μ=muBase 1 a := first_singleton_mu A ai
  let d := a*(q*ω)
  have qt : q < q*ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 Q.2.bot_lt
  have zw := eval_mul_principal Q ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
  have D : IsAddPrincipal d := eval_mul_principal (epsP₁₉ A) zw
  have aD : a < d := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (q1.trans qt) (one_lt_of_eps A).pos
  have dω : d ≤ a^ω := by
    have eq : a*a^ω=a^ω := by
      rw [←show a^((1:O)+ω)=a*a^ω by rw [opow_add,opow_one],one_add_omega0]
    exact (mul_le_mul_right L a).trans_eq eq
  have qi : q < oneInf (baseΩ a) := ((qt.trans_le M).trans (SM ▸ first_singleton_inf A ai))
  have qle : logend q ≤ q := by
    have eq := opow_logend_of_principal Q.1 Q.2
    exact (right_le_opow _ one_lt_omega0).trans_eq eq
  have qB : queried a q < d := by
    have mul : a*logend q < d := mul_lt_mul_of_pos_left (qle.trans_lt qt) (one_lt_of_eps A).pos
    rw [queried,rhoExt_of_ne qi.ne]
    exact ((baseΩ_zero a) ▸ (lemma_3_12 (Ω:=baseΩ a) q)).trans_lt mul
  have Qm : q < S.stack.μ := SM.symm ▸ qt.trans_le M
  obtain ⟨p,pi⟩ := nu_query_scope S.legal Qm
  let s : State S.block := ⟨S.stack,queried a q,S.legal,p,pi⟩
  have total := local_singleton_total_below_additive_cut rfl rfl A H aD D dω s rfl qB
  have pair := tracking_pair_from_state s (by change ([a] : List O)≠[]; simp)
  change trackingPair [a] (queried a q)=localCountableFix s at pair
  have offset : fixedOffset a q < d := by
    change (trackingPair [a] (queried a q)).total < d
    rwa [pair]
  have m := repaired_nu_principal_at_or_below_first_multiplication_cone A H Q q1
    (qt.le.trans M) (qt.le.trans L) S SM
  have mp := repaired_nu_principal_at_or_below_first_multiplication_cone A H zw (q1.trans qt) M L S SM
  have E := public_nu_finite_principal_ray A ai S Q q1 M 1
  rw [Nat.cast_one,one_add_one_eq_two,mul_one,m] at E
  rw [E,mp]
  have qd : a*q < d := mul_lt_mul_of_pos_left qt (one_lt_of_eps A).pos
  exact D.1 (D.1 qd offset) qd

/-- This includes the endpoint a^ω, rather than just all proper finite
restart stages. It is not a monotonicity claim for larger μ-domains. -/
theorem repaired_nu_strict_first_cone {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (cap : muBase 1 a ≤ a^ω) :
    ∀ x y, x < y → y ≤ muBase 1 a → fixedOps.nu [a] x < fixedOps.nu [a] y := by
  let S := firstSingleton a A (eps_first_sector_bho_inf H)
  have SM : S.stack.μ=muBase 1 a := first_singleton_mu A (eps_first_sector_bho_inf H)
  have strict := ν_strict_of_principal_double_comparison A (eps_first_sector_bho_inf H) S rfl SM
    (first_singleton_inf A (eps_first_sector_bho_inf H))
    (fun q P Q M => (repaired_principal_double_comparison_first_cone A H P Q
      (SM ▸ M) ((SM ▸ M).trans cap)).le)
  rwa [SM] at strict

theorem mu_first_cone_through_ternary_limit {a : O} (A : IsEps a)
    (L : a ≤ RnTernaryVeblen.phiOmega00) : muBase 1 a ≤ a^ω := by
  rcases L.lt_or_eq with L|rfl
  · by_contra! k
    have E : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,A]
    exact L.not_ge (DotWilkenBridgeTernaryArithMinimal.wilken_first_epsilon_at_cycle_limit.2
      ⟨A,E.trans_le k.le⟩)
  · exact DotWilkenBridgeTernaryLimit.ternary_limit_wilken_mu.le

theorem repaired_nu_strict_through_ternary_limit {a : O} (A : IsEps a)
    (L : a ≤ RnTernaryVeblen.phiOmega00) :
    ∀ x y, x < y → y ≤ muBase 1 a → fixedOps.nu [a] x < fixedOps.nu [a] y :=
  repaired_nu_strict_first_cone A
    (L.trans DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le)
    (mu_first_cone_through_ternary_limit A L)

#print axioms repaired_nu_strict_through_ternary_limit
#print axioms repaired_principal_double_comparison_first_cone
#print axioms repaired_nu_strict_first_cone
#print axioms local_singleton_total_below_additive_cut
#print axioms repaired_nu_principal_at_or_below_first_multiplication_cone
#print axioms repaired_nu_principal_inside_first_multiplication_cone
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstMultiplicationCone
