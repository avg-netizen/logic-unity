import LogicUnity.CrossRepo.DotWilkenBridgeCycleKappa
import LogicUnity.CrossRepo.DotWilkenBridgeEvalCone
import LogicUnity.CrossRepo.Wilken2021W215EpsilonBaseRay
namespace LogicUnity.CrossRepo.DotWilkenBridgeNextEpsilonCone
open Ordinal Order
open Wilken2021 hiding EvalCall evalStep evalO evalPlan
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W25Evaluator (EvalCall evalStep evalO)
open Wilken2021W24Case42 (repairedFourth)
open Wilken2021W26PrincipalComponents (eval nuPrincipal nu_fiber)
open Wilken2021W86CanonicalTrackingOperators (Scope)
open Wilken2021W98RecursiveEmptyScopeKappa
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeEvalCone
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 900000

private abbrev PrincipalValue := {b : O // IsAddPrincipal b}

private def multiplier (s : List O) : O :=
  if IsAddPrincipal (evalStep s).2 then (evalStep s).2 else 1

private theorem multiplier_principal (s : List O) : IsAddPrincipal (multiplier s) := by
  unfold multiplier
  split
  · assumption
  · exact ⟨isPrincipal_add_one,one_ne_zero⟩

private def valueBody (s : List O) (rec : ∀ r, EvalCall r s → PrincipalValue) : PrincipalValue :=
  let b := multiplier s
  if e : ∃ r, EvalCall r s then
    let v := rec e.choose e.choose_spec
    ⟨v.val*b,eval_mul_principal v.property (multiplier_principal s)⟩
  else ⟨b,multiplier_principal s⟩

private def valueAcc (s : List O) (h : Acc EvalCall s) : PrincipalValue :=
  Acc.rec (motive := fun _ _ => PrincipalValue) (fun x _ ih => valueBody x ih) h

private theorem valueAcc_eq (s : List O) (h : Acc EvalCall s) :
    valueAcc s h=valueBody s (fun r e => valueAcc r (h.inv e)) := by cases h; rfl

private theorem eval_definitional (s : List O) :
    evalO s=(if h : Acc EvalCall s then (valueAcc s h).val else 1) := rfl

private theorem eval_stop {s : List O} {b : O} (P : IsAddPrincipal b)
    (E : evalStep s=(none,b)) : evalO s=b := by
  have no : ¬∃ r, EvalCall r s := by simp [EvalCall,E]
  have acc : Acc EvalCall s := .intro _ fun r R => (no ⟨r,R⟩).elim
  rw [eval_definitional,dif_pos acc,valueAcc_eq,valueBody,dif_neg no]
  simp [multiplier,E,P]

private theorem singleton_ts_root {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) : tsBase 1 a=[a] := by
  have I := eps_first_sector_bho_inf H
  have E := first_sector_epsilon_own_index A H
  have Z := upsilonSeg_eq_zero_iff.2 (I.trans_eq upsilon_one.symm)
  simpa [tsExt,Z,upsilon_zero,tsBase] using E

private theorem singleton_head_ts_base {a b : O} (A : IsEps a)
    (P : IsAddPrincipal b) (M : IsMultPrincipal b) (L : a < b)
    (I : b < infOp a) (B : b ≤ nextEps a) : tsBase a b=[b] := by
  have st := lemma_3_21_mult (.inr A) P M L I
  have f : ∀ (s : List O) (x : O), MultPath a s x → x=b → s=[b] := by
    intro s x H
    cases H with
    | first _ _ _ => rintro rfl; rfl
    | step prev e lt cover _ _ =>
      rintro rfl
      -- Extracting a<b' from the path, not from the width of the lexical list.
      have root : ∀ s x, MultPath a s x → a < x := by
        intro s x h
        induction h with
        | first lt => exact lt
        | step _ _ lt _ _ _ ih => exact ih.trans lt
      exact ((nextEps_le_of_lt_eps (root _ _ prev) e).trans_lt lt).not_ge B |>.elim
  exact f _ _ st rfl

private theorem evalBase_first_sector {a : O} (ai : a < infOp 1) : evalBase a=1 := by
  have Z := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
  simp [evalBase,evalRoot,Z,upsilon_zero]

private theorem head_le_operand {b : O} (P : IsAddPrincipal b) : mnfHead b ≤ b := by
  have tail : 1 ≤ mnfTail b := (mnfTail_principal b).2.bot_lt |> Order.one_le_iff_pos.2
  exact (le_mul_of_one_le_right zero_le tail).trans_eq (mnf_split P)

theorem repaired_eval_head_above_base {a b : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (P : IsAddPrincipal b) (L : a < mnfHead b)
    (I : b < infOp a) (B : b ≤ nextEps a) : eval [a,b]=b := by
  have ai := eps_first_sector_bho_inf H
  have b1 := (one_lt_of_eps A).trans (L.trans_le (head_le_operand P))
  have nonempty := mnf_nonempty P b1
  have head_mem : mnfHead b∈mnfFactors b := by
    unfold mnfHead
    cases e : mnfFactors b with
    | nil => exact (nonempty e).elim
    | cons q qs => simp
  obtain ⟨Q,QP⟩ := (mnf_normal b).2 _ head_mem
  have hb := head_le_operand P
  have ts := singleton_head_ts_base A QP Q L (hb.trans_lt I) (hb.trans B)
  have n2 : ¬EvalC2 [a] b := by
    simp [EvalC2,evalPrev,L.not_ge]
  have n3 : ¬EvalC3 [a] b := by
    intro h
    have bind : nextEps a ≤ mnfHead b := nextEps_le_of_lt_eps L h.2.1
    have Eq : mnfHead b=b := le_antisymm hb (B.trans bind)
    have eps : IsEps b := Eq ▸ h.2.1
    have k := h.2.2.1
    rw [mnf_single (epsMult₁₉ eps) P] at k
    simp at k
  have F : evalFinalBlock [a] b=[mnfHead b] := by
    have prev : evalPrev [a] b=a := rfl
    rw [evalFinalBlock,prev,if_neg (L.trans_le hb).not_ge,if_neg n3,ts]
  have root : evalRoot a=0 := by
    have Z := upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)
    simp [evalRoot,Z,upsilon_zero]
  have blocks : evalBlocks [a] b=[([],[a]),([a],[mnfHead b])] := by
    simp [evalBlocks,root,(one_lt_of_eps A).pos.ne',evalPrev,evalBase_first_sector ai,
      singleton_ts_root A H,F]
  have step : evalStep [a,b]=(none,b) := by
    change Wilken2021W25Evaluator.evalPlan [a] b=(none,b)
    rw [Wilken2021W25Evaluator.evalPlan,if_neg n2,if_neg n3]
    simp [repairedFourth,evalPivot,blocks]
  exact eval_stop P step

private theorem head_mem_mnf {b : O} (P : IsAddPrincipal b) (B : 1 < b) :
    mnfHead b∈mnfFactors b := by
  have nonempty := mnf_nonempty P B
  unfold mnfHead
  cases e : mnfFactors b with
  | nil => exact (nonempty e).elim
  | cons q qs => simp

private theorem mnf_head_greatest {b z : O} (Z : z∈mnfFactors b) : z ≤ mnfHead b := by
  have H := (mnf_normal b).1
  unfold mnfHead
  cases e : mnfFactors b with
  | nil => simp [e] at Z
  | cons q qs =>
    rw [e] at H Z
    change z ≤ q
    rcases List.mem_cons.1 Z with rfl|z
    · exact le_rfl
    · exact (List.pairwise_cons.1 H).1 _ z

private theorem prod_below_epsilon {a : O} (A : IsEps a) {s : List O}
    (H : ∀ x∈s, x < a) : s.prod < a := by
  induction s with
  | nil => simpa using one_lt_of_eps A
  | cons x s IH =>
    change x*s.prod < a
    exact (epsMult₁₉ A).1 (H x (by simp)) (IH (fun y Y => H y (by simp [Y])))

theorem repaired_principal_eval_next_epsilon {a b : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (P : IsAddPrincipal b) (b1 : 1 < b)
    (M : b ≤ muBase 1 a) (B : b ≤ nextEps a) : eval [a,b]=a*b := by
  have ai := eps_first_sector_bho_inf H
  have bi := M.trans_lt (evalMuBounds (.inl rfl : IsE1 (1:O)) A (one_lt_of_eps A) ai).2
  by_cases hb : mnfHead b ≤ a
  · have ts := singleton_ts_root A H
    let g := mnfFactors b
    have gp : g.prod=b := mnf_prod P
    have gn := mnf_nonempty P b1
    have C := case2_join_base (.inl rfl : IsE1 (1:O))
      (epsP₁₉ A) (one_lt_of_eps A) ai (c:=[]) ts A (one_lt_of_eps A)
      (one_lt_of_eps A) ai g gn (mnf_normal b)
      (fun z Z => (mnf_head_greatest Z).trans hb) (gp ▸ M)
    have tAB : tsBase 1 (a*b)=[a,b] := by
      simpa only [gp,ts,List.cons_append,List.nil_append] using C
    have B' : b < infOp 1 := bi.trans_eq
      (infOp_eq_of_mem_Ico (.inl rfl) (.inr A) (one_lt_of_eps A).le ai)
    have AB : a*b < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 ai B'
    have Z := upsilonSeg_eq_zero_iff.2 (AB.trans_eq upsilon_one.symm)
    have E : tsExt (a*b)=[a,b] := by simpa [tsExt,Z,upsilon_zero,tsBase] using tAB
    exact ((nu_fiber (r:=[a]) (b:=b) (eval_mul_principal (epsP₁₉ A) P)).1 E).2.symm
  · have lt := lt_of_not_ge hb
    rw [repaired_eval_head_above_base A H P lt bi B,←mnf_split P,←mul_assoc,
      mul_absorb ((mnf_normal b).2 _ (head_mem_mnf P b1)).1 (one_lt_of_eps A).pos lt]

theorem repaired_principal_nu_next_epsilon {a b : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (P : IsAddPrincipal b) (b1 : 1 < b)
    (M : b ≤ muBase 1 a) (B : b ≤ nextEps a) (S : Scope [a])
    (SM : S.stack.μ=muBase 1 a) : fixedOps.nu [a] b=a*b := by
  rw [fixed_nu_principal (by simp) S (SM.symm ▸ M) P b1]
  exact repaired_principal_eval_next_epsilon A H P b1 M B

open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (local_kappa_at_stack_base tracking_pair_from_state)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open Wilken2021W215EpsilonBaseRay (scope_principal_base_factor)
open Wilken2021W162PrincipalKappaPruning (repaired_principal_cut evalCut activeCut)
open DotWilkenBridgeDepthCone (local_kappa_depth_below)

private theorem scope_singleton_refs {C : Block} (l : C.limit=0) (w : C.width=0)
    (a : O) : (Stack.push (Stack.unit : Stack C) a).fullRefs=[a] := by
  simp [Stack.fullRefs,Stack.refs,w,l,segPrefix]

private theorem mnf_head_ge_epsilon {a x : O} (A : IsEps a)
    (P : IsAddPrincipal x) (L : a < x) : a ≤ mnfHead x := by
  by_contra! not
  have H : ∀ y∈mnfFactors x, y < a := fun y Y => (mnf_head_greatest Y).trans_lt not
  have prod := prod_below_epsilon A H
  rw [mnf_prod P] at prod
  exact L.not_ge prod.le

theorem epsilon_scope_local_principal_before_next {C : Block} {s : State C} {a : O}
    (l : C.limit=0) (w : C.width=0) (S : s.stack=.push .unit a)
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (P : IsAddPrincipal s.x) (L : a < s.x) (X : s.x < nextEps a) :
    (localCountableFix s).1=s.x := by
  have B : s.stack.base=a := by rw [S]; rfl
  have F : s.stack.fullRefs=[a] := S ▸ scope_singleton_refs l w a
  have floor : C.floor=1 := by simp [Block.floor,l,w,upsilon_zero]
  have up : C.floor < s.x := floor.symm ▸ (one_lt_of_eps A).trans L
  have I : s.x < infOp a := by simpa only [B] using s.inside
  have cut : activeCut s.stack s.x=[a] := by
    rw [activeCut,if_pos up,F]
    simp [L]
  rw [repaired_principal_cut s P,cut]
  by_cases head : mnfHead s.x=a
  · have len : 1 < (mnfFactors s.x).length := by
      have nonempty := mnf_nonempty P ((one_lt_of_eps A).trans L)
      cases E : mnfFactors s.x with
      | nil => exact (nonempty E).elim
      | cons b r =>
        cases r with
        | nil =>
          have e : s.x=b := by simpa [E] using (mnf_prod P).symm
          have f : b=a := by simpa [mnfHead,E] using head
          exact (L.ne' (e.trans f)).elim
        | cons c r => simp
    have Ev : eval [a]=a :=
      (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A)
        (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H)
    have e : [a]≠[] ∧ mnfHead s.x=evalLast [a] ∧ 1 < (mnfFactors s.x).length :=
      ⟨by simp,by simpa [evalLast] using head,len⟩
    rw [evalCut,if_pos e,Ev,←head,mnf_split P]
  · have mh := (mnf_head_ge_epsilon A P L).lt_of_ne (Ne.symm head)
    have e : ¬([a]≠[] ∧ mnfHead s.x=evalLast [a] ∧ 1 < (mnfFactors s.x).length) :=
      fun h => head (by simpa [evalLast] using h.2.1)
    rw [evalCut,if_neg e]
    exact repaired_eval_head_above_base A H P mh I X.le

theorem local_singleton_total_before_next_epsilon {C : Block} {a d : O}
    (l : C.limit=0) (w : C.width=0) (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (aD : a < d) (D : IsAddPrincipal d) (dω : d ≤ nextEps a)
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
            exact (X.trans_le dω).not_ge (nextEps_le_of_lt_eps u e)
          let Q := Wilken2021W44CanonicalCallGuards.current_quotient_guard
            (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
            (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside p ee
          let c := cutCall s _ Q.1 Q.2
          have dt := IH c.dst c.smaller S (Q.1.trans_lt X)
          have k := epsilon_scope_local_principal_before_next l w S A H p u (X.trans_le dω)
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
open DotWilkenBridgeLowKappaLinear (singletonScope singleton_scope_mu primaryBlock)

theorem mu_le_next_epsilon_through_BHO {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) : muBase 1 a ≤ nextEps a := by
  rcases H.lt_or_eq with L|E
  · exact (HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one A L).le
  · rw [E,HeightRichWilkenMuTowerExact.muBase_one_towerID_one]

theorem repaired_principal_double_comparison_through_BHO {a q : O}
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (Q : IsAddPrincipal q) (q1 : 1 < q) (M : q*ω ≤ muBase 1 a) :
    fixedOps.nu [a] (q*2) < fixedOps.nu [a] (q*ω) := by
  have ai := eps_first_sector_bho_inf H
  let S := singletonScope a A ai
  have SM : S.stack.μ=muBase 1 a := singleton_scope_mu A ai
  let d := a*(q*ω)
  have qt : q < q*ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 Q.2.bot_lt
  have zw := eval_mul_principal Q ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
  have D : IsAddPrincipal d := eval_mul_principal (epsP₁₉ A) zw
  have ap := (one_lt_of_eps A).pos
  have aD : a < d := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (q1.trans qt) ap
  have Cap := mu_le_next_epsilon_through_BHO A H
  have Dbound : d ≤ nextEps a := by
    have N := NativeMuFirstLevel.nextEps_spec a
    have eq := mul_absorb (epsMult₁₉ N.2.1) ap N.1
    exact (mul_le_mul_right (M.trans Cap) a).trans_eq eq
  have qi : q < oneInf (baseΩ a) := (qt.trans_le M).trans
    (evalMuBounds (.inl rfl : IsE1 (1:O)) A (one_lt_of_eps A) ai).2
  have qle : logend q ≤ q := by
    have eq := opow_logend_of_principal Q.1 Q.2
    exact (right_le_opow _ one_lt_omega0).trans_eq eq
  have qB : queried a q < d := by
    have mul : a*logend q < d := mul_lt_mul_of_pos_left (qle.trans_lt qt) ap
    rw [queried,rhoExt_of_ne qi.ne]
    exact ((baseΩ_zero a) ▸ (lemma_3_12 (Ω:=baseΩ a) q)).trans_lt mul
  have Qm : q < S.stack.μ := SM.symm ▸ qt.trans_le M
  obtain ⟨p,pi⟩ := nu_query_scope S.legal Qm
  let s : State S.block := ⟨S.stack,queried a q,S.legal,p,pi⟩
  have total := local_singleton_total_before_next_epsilon rfl rfl A H aD D Dbound s rfl qB
  have pair := tracking_pair_from_state s (by change ([a] : List O)≠[]; simp)
  change trackingPair [a] (queried a q)=localCountableFix s at pair
  have offset : fixedOffset a q < d := by
    change (trackingPair [a] (queried a q)).total < d
    rwa [pair]
  have m := repaired_principal_nu_next_epsilon A H Q q1
    (qt.le.trans M) ((qt.le.trans M).trans Cap) S SM
  have mp := repaired_principal_nu_next_epsilon A H zw (q1.trans qt) M (M.trans Cap) S SM
  have E := public_nu_finite_principal_ray A ai S Q q1 M 1
  rw [Nat.cast_one,one_add_one_eq_two,mul_one,m] at E
  rw [E,mp]
  have qd : a*q < d := mul_lt_mul_of_pos_left qt ap
  exact D.1 (D.1 qd offset) qd

theorem repaired_nu_strict_through_BHO {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) :
    ∀ x y, x < y → y ≤ muBase 1 a → fixedOps.nu [a] x < fixedOps.nu [a] y := by
  have ai := eps_first_sector_bho_inf H
  let S := singletonScope a A ai
  have SM : S.stack.μ=muBase 1 a := singleton_scope_mu A ai
  have inf : S.stack.μ < oneInf (baseΩ a) :=
    SM.symm ▸ (evalMuBounds (.inl rfl : IsE1 (1:O)) A (one_lt_of_eps A) ai).2
  have strict := ν_strict_of_principal_double_comparison A ai S rfl SM inf
    (fun q P Q M => (repaired_principal_double_comparison_through_BHO A H P Q
      (SM ▸ M)).le)
  rwa [SM] at strict

#print axioms repaired_principal_double_comparison_through_BHO
#print axioms repaired_nu_strict_through_BHO
#print axioms local_singleton_total_before_next_epsilon
#print axioms repaired_principal_nu_next_epsilon
#print axioms repaired_eval_head_above_base
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextEpsilonCone
