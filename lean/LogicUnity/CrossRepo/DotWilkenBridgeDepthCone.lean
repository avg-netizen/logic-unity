import LogicUnity.CrossRepo.DotWilkenBridgeEvalCone

namespace LogicUnity.CrossRepo.DotWilkenBridgeDepthCone
open Ordinal Order
open Wilken2021 hiding Tracking
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O IndexChain initialSegment entryAt)
open Wilken2021W54TrackingEvaluation (valueAt)
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W162PrincipalKappaPruning
open DotWilkenBridgeEvalCone DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgePaperEnumeration
noncomputable section
set_option maxHeartbeats 1000000

private theorem refs_le_base {C : Block} {r : Stack C} (S : r.Legal) :
    ∀ x∈r.refs, x ≤ r.base := by
  induction r with
  | unit => simp [Stack.refs]
  | push r x IH =>
    intro y Y
    change y∈r.refs++[x] at Y
    rcases List.mem_append.1 Y with M|M
    · exact (IH S.1 y M).trans S.2.2.1.le
    · have Y : y=x := by simpa using M
      exact Y.symm ▸ (le_rfl : x ≤ x)

private theorem core_block_zeros {C : Block} (Z : C.floor=1) :
    C.limit=0 ∧ C.width=0 := by
  have L : upsilon (C.limit+(C.width:O)) ≤ 1 := (le_max_left _ _).trans_eq Z
  have X : C.limit+(C.width:O)=0 := by
    by_contra N
    exact (one_lt_of_eps (upsilon_eps _ N)).not_ge L
  have l : C.limit=0 := le_antisymm ((le_self_add).trans_eq X) zero_le
  have w : C.width=0 := by simpa [l] using X
  exact ⟨l,w⟩

private theorem core_full_refs {C : Block} (Z : C.floor=1) (r : Stack C) :
    r.fullRefs=r.refs := by
  simp [Stack.fullRefs,(core_block_zeros Z).2,segPrefix]

private theorem active_cut_below {C : Block} {s : State C} {a : O}
    (Z : C.floor=1) (H : a ≤ DotWilkenHeight.towerID 1)
    (SX : s.x < a) (SB : s.stack.base < a) : Below a (activeCut s.stack s.x) := by
  unfold activeCut
  split
  · rw [core_full_refs Z]
    exact fun y Y => (refs_le_base s.legal y (List.mem_filter.1 Y).1).trans_lt SB
  · have h : upsilonSeg s.x=(0,0) :=
      upsilonSeg_eq_zero_iff.2 ((SX.trans (eps_first_sector_bho_inf H)).trans_eq upsilon_one.symm)
    simp [globalCut,h,Below]

theorem principal_local_coordinate_below {C : Block} {s : State C} {a : O}
    (Z : C.floor=1) (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (SX : s.x < a) (SB : s.stack.base < a) (P : IsAddPrincipal s.x) :
    (localCountableFix s).1 < a := by
  rw [repaired_principal_cut s P]
  unfold evalCut
  have Q := active_cut_below Z H SX SB
  split
  · exact (epsMult₁₉ A).1 (actual_eval_below_bho_epsilon A H Q)
      (mnf_selected_parts_below (one_lt_of_eps A) SX).2.2
  · apply actual_eval_below_bho_epsilon A H
    intro y Y
    rcases List.mem_append.1 Y with Y|Y
    · exact Q _ Y
    · simp at Y
      exact Y.symm ▸ SX

private theorem core_eps_child_below {C : Block} {s : State C} {a : O}
    (Z : C.floor=1) (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (SX : s.x < a) (e : IsEps s.x) (up : s.stack.base < s.x) :
    (epsilonCall s e up).dst.x < a ∧ (epsilonCall s e up).dst.stack.base < a ∧
      nuPrincipal s.enter.fullRefs s.enter.μ < a := by
  have pair := epsilonCall_shape s e up
  have C' := all_earlier_relative_caps_lt_epsilon_below_BHO (s.stack.baseE s.legal) e A up SX H
  refine ⟨pair.2.symm ▸ C'.2,?_,?_⟩
  · rw [pair.1]; exact SX
  · have F : Below a s.enter.fullRefs := by
      rw [core_full_refs Z]
      exact fun y Y => (refs_le_base (s.enter_legal e up) y Y).trans_lt SX
    apply actual_eval_below_bho_epsilon A H
    intro y Y
    rcases List.mem_append.1 Y with Y|Y
    · exact F _ Y
    · simp at Y
      exact Y.symm ▸ C'.1

private theorem parent_child_bounds {C : Block} (s : State C) {a : O}
    (B : C.floor ≤ s.x) (L : s.x < s.stack.base) (X : s.x < a) (U : s.stack.base < a) :
    (parentCall s B L).dst.x < a ∧ (parentCall s B L).dst.stack.base < a := by
  rcases s with ⟨r,x,ok,cap,inside⟩
  cases r with
  | unit => exact (L.not_ge B).elim
  | push r t =>
    have Q : r.base < a := ok.2.2.1.trans U
    exact ⟨X,Q⟩

/-- Below a BHO epsilon, the repaired local κ/depth recursion is
closed, not just its principal ν branch. -/
theorem local_kappa_depth_below {C : Block} {a : O} (Z : C.floor=1)
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (s : State C)
    (X : s.x < a) (B : s.stack.base < a) :
    (localCountableFix s).1 < a ∧ (localCountableFix s).2 < a := by
  induction s using wfCalls.induction with
  | h s IH =>
    by_cases x0 : s.x=0
    · rw [localCountableFix,localFix_unfold,repairedBody,body]
      simpa [selectPlan,x0,first,IsAddPrincipal] using (one_lt_of_eps A).pos
    by_cases p : IsAddPrincipal s.x
    · refine ⟨principal_local_coordinate_below Z A H X B p,?_⟩
      by_cases simple : s.x=1 ∨ s.x=s.stack.base
      · rw [localCountableFix,localFix_unfold,repairedBody,body]
        simpa [selectPlan,x0,p,simple] using (one_lt_of_eps A).pos
      by_cases lower : s.x < s.stack.base
      · have root : C.floor ≤ s.x := Z.symm ▸ one_le_iff_pos.2 (pos_iff_ne_zero.2 x0)
        let c := parentCall s root lower
        have ⟨cx,cb⟩ := parent_child_bounds s root lower X B
        have v := (IH c.dst c.smaller cx cb).2
        rw [localCountableFix,localFix_unfold,repairedBody,body]
        simpa [selectPlan,x0,p,simple,lower,root,c,localCountableFix] using v
      · have up : s.stack.base < s.x := (le_of_not_gt lower).lt_of_ne
          (fun eq => simple (.inr eq.symm))
        by_cases e : IsEps s.x
        · let c := epsilonCall s e up
          obtain ⟨cx,cb,n⟩ := core_eps_child_below Z A H X e up
          obtain ⟨k,d⟩ := IH c.dst c.smaller cx cb
          rw [localCountableFix,fixed_epsilon _ s e up]
          exact (principal_of_eps A) n ((principal_of_eps A) k d)
        · let Q := Wilken2021W44CanonicalCallGuards.current_quotient_guard
            (Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
            (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside p e
          let c := cutCall s _ Q.1 Q.2
          obtain ⟨k,d⟩ := IH c.dst c.smaller (Q.1.trans_lt X) B
          rw [localCountableFix,fixed_log _ s p up e]
          exact (principal_of_eps A) k d
    · let K := chosenCut s x0 p
      let g := cutCall s K.g K.gle K.g_smaller
      let d := cutCall s K.d K.dle K.d_smaller
      obtain ⟨gk,gd⟩ := IH g.dst g.smaller (K.gle.trans_lt X) B
      obtain ⟨dk,dd⟩ := IH d.dst d.smaller (K.dle.trans_lt X) B
      rw [localCountableFix,fixed_sum _ s x0 p]
      exact ⟨(principal_of_eps A) ((principal_of_eps A) gk gd) dk,dd⟩

open Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W85ReferenceStackRealization (nu_query_scope stack_mu)
open Wilken2021W126DestinationUnitIdentification (stack_last_full)
open Wilken2021W37FullLocalNu (queried depthOffset fullNu)
open DotWilkenBridgeNuRayReduction (fixedOffset)
open DotWilkenBridgePrincipalGridBound (fullNu_below_grid_of_depth
  strict_principal_suffix_bound strict_global_kappa_principal first_sector_fixed_kappa_eval)

private theorem core_singleton_scope {t : O} (e : IsEps t) (ti : t < infOp 1)
    (S : Scope [t]) : S.stack.base=t ∧ S.block.floor=1 ∧ S.stack.μ=muBase 1 t := by
  have N : S.stack.fullRefs≠[] := by rw [S.refs]; simp
  have last := stack_last_full S.stack N
  rw [S.refs] at last
  have B : S.stack.base=t := by simpa using last.symm
  have seg := upsilonSeg_eq_zero_iff.2 (ti.trans_eq upsilon_one.symm)
  have inCore : t < upsilon (S.block.limit+(S.block.width:O)+1) := by
    have up := (lt_infOp (S.stack.baseE S.legal)).trans_eq (S.stack.shared_inf S.legal)
    change S.stack.base < infOp (max (upsilon (S.block.limit+(S.block.width:O))) 1) at up
    rw [←upsilon_add_one _,B] at up
    exact up
  have low : upsilon (S.block.limit+(S.block.width:O)) ≤ t := by
    calc
      upsilon (S.block.limit+(S.block.width:O)) ≤ S.block.floor := le_max_left _ _
      _ ≤ S.stack.base := S.stack.floor_le S.legal
      _ = t := B
  have E := (upsilonSeg_unique S.block.valid low inCore).symm.trans seg
  have Z : S.block.floor=1 := by
    change max (upsilon (S.block.limit+(S.block.width:O))) 1 = 1
    have l : S.block.limit=0 := congrArg Prod.fst E
    have w : S.block.width=0 := congrArg Prod.snd E
    simp [l,w,upsilon_zero]
  have M := stack_mu S.legal N
  rw [B,segmentMu_one_of (one_lt_of_eps e) ti] at M
  exact ⟨B,Z,M⟩

private theorem core_nonunit_cap_below {C : Block} {r : Stack C} {a : O}
    (_Z : C.floor=1) (S : r.Legal) (N : r≠.unit) (A : IsEps a)
    (H : a≤DotWilkenHeight.towerID 1) (B : r.base < a) :
    r.cap < a := by
  cases r with
  | unit => exact (N rfl).elim
  | push p t =>
    exact (all_earlier_relative_caps_lt_epsilon_below_BHO (p.baseE S.1) S.2.1 A
      S.2.2.1 B H).2

theorem fixed_offset_below_earlier_bho_cut {t a g : O} (e : IsEps t) (A : IsEps a)
    (L : t < a) (H : a≤DotWilkenHeight.towerID 1) (S : Scope [t])
    (G : g < muBase 1 t) : fixedOffset t g < a := by
  have ti := L.trans (eps_first_sector_bho_inf H)
  obtain ⟨base,Z,M⟩ := core_singleton_scope e ti S
  have rne : S.stack≠.unit := by
    intro z
    have t1 : t=1 := base.symm.trans (by rw [z]; exact Z)
    exact (one_lt_of_eps e).ne' t1
  have b : S.stack.base < a := by rwa [base]
  have c := core_nonunit_cap_below Z S.legal rne A H b
  obtain ⟨q,qi⟩ := nu_query_scope S.legal (M.symm ▸ G)
  let s : State S.block := ⟨S.stack,queried S.stack.base g,S.legal,q,qi⟩
  have ⟨k,d⟩ := local_kappa_depth_below Z A H s (q.trans_lt c) b
  have ne : s.stack.fullRefs≠[] := by change S.stack.fullRefs≠[]; rw [S.refs]; simp
  have Eq := tracking_pair_from_state s ne
  have eQ : queried S.stack.base g=queried t g := congrArg (fun w => queried w g) base
  change trackingPair S.stack.fullRefs (queried S.stack.base g)=localCountableFix s at Eq
  rw [S.refs,eQ] at Eq
  change (trackingPair [t] (queried t g)).1+(trackingPair [t] (queried t g)).2 < a
  rw [Eq]
  exact (principal_of_eps A) k d

/-- A direct proof, with no imported principal-ray continuity. -/
theorem fixed_nu_below_earlier_bho_cut {t a b : O} (e : IsEps t) (A : IsEps a)
    (L : t < a) (H : a≤DotWilkenHeight.towerID 1) (S : Scope [t])
    (M : b ≤ muBase 1 t) : fixedOps.nu [t] b < a := by
  have ai := eps_first_sector_bho_inf H
  have ti := L.trans ai
  obtain ⟨base,_,cap⟩ := core_singleton_scope e ti S
  have K := first_sector_epsilon_grid_identity A H
  have Z := strict_global_kappa_principal (epsP₁₉ e) (epsP₁₉ A) ai L
  rw [first_sector_fixed_kappa_eval (epsP₁₉ e) ti,K] at Z
  have F : fixedOps.nu [t] b=fullNu [t] t (fun y => (trackingPair [t] y).1)
      (fun y => (trackingPair [t] y).2) b := by
    change trackingNu [t] b=_
    let N : [t]≠[] ∧ Nonempty (Scope [t]) := ⟨by simp,⟨S⟩⟩
    rw [trackingNu,dif_pos N]
    dsimp only
    rw [scope_unique N.1 (Classical.choice N.2) S,cap,if_pos M,base]
  rw [F]
  apply fullNu_below_grid_of_depth (epsP₁₉ A) Z _ _ b M
  · intro q Q pq qo
    exact K ▸ strict_principal_suffix_bound e (epsP₁₉ A) ai L pq qo Q
  · intro g G
    exact fixed_offset_below_earlier_bho_cut e A L H S G

open Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open Wilken2021W52TrackingChain (Tracking)
open Wilken2021W53EvaluationReferences
open Wilken2021W87CheckedTrackingOperands (ValidNu valid_tail_nu)
open Wilken2021W130CountableMaxplusExistence (GuardedRegular)
open Wilken2021W187ProperPrefixComparison (countable_operands)
open DotWilkenBridgeSmallUnitScope (small_unit_row_scope)
open DotWilkenBridgeUnitOneKappa (repaired_pair_nongrid_of_nu_bound)
open DotWilkenBridgeLaterRows (smaller_after_first_singleton unit_one_later_head_end_lt)

theorem two_cell_nongrid {c : IndexChain} {i : ℕ} {a x b : O}
    {rest : List O} (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (U : (unit c.rows i).value=1) (R : rowAt c.rows i=x::b::rest)
    (A : IsEps a) (bound : a ≤ DotWilkenHeight.towerID 1) (L : tEnd x < a) :
    ¬ a∣valueAt fixedOps c.rows i 2 := by
  have ai := eps_first_sector_bho_inf bound
  have lookup : c.rows[i-1]?=some (rowAt c.rows i) := by
    simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < c.rows.length)]
  have H := (G.1.1 _ (List.mem_of_getElem? lookup)).2
  rw [R,List.isChain_cons_cons] at H
  have X : IsEps (tEnd x) := H.1.1
  have D := H.1.2
  rw [segmentMu_one_of (one_lt_of_eps X) (L.trans ai)] at D
  have W : 1 < (rowAt c.rows i).length := by simp [R]
  have E := (small_unit_row_scope G.1.1 seg P I U R).1
  have j : nth c.rows i 2=b := by simp [nth,entryAt,lookup.trans (congrArg some R)]
  have V := valid_tail_nu G.1 G.2.1 (countable_operands c G) P I
    (by decide : 1 ≤ (1:ℕ)) W le_rfl
  change ValidNu (ers c.rows i 2) (nth c.rows i 2) at V
  rw [E,j] at V
  obtain ⟨S,_,_⟩ := V
  apply repaired_pair_nongrid_of_nu_bound G T nz P I W (epsP₁₉ A)
  change fixedOps.nu (ers c.rows i 2) (nth c.rows i 2) < _
  rw [E,j]
  exact fixed_nu_below_earlier_bho_cut X A L bound S D

private theorem tEnd_le_all (x : O) : tEnd x≤x := by
  by_cases N : x=0
  · subst x
    have no : ¬∃ p q, IsLastSplit p q (0:O) := by
      rintro ⟨p,q,h⟩
      have le : q ≤ p+q := le_add_self
      rw [←h.1] at le
      exact h.2.2.1 (le_antisymm le zero_le)
    simp [tEnd,lastSplit,no]
  · exact tEnd_le N

/-- Pure arithmetic exclusion of every later short unit-one row from
the initial grid through BHO. No ν-ray or row-two semantic premise. -/
theorem later_short_unit_one_nongrid {c : IndexChain} {a : O} {rs : List O}
    (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0)
    (R₀ : c.rows[0]?=some (a::rs)) (A : IsEps a) (bound : a ≤ DotWilkenHeight.towerID 1)
    {i : ℕ} (P : 1 < i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1)
    (W : (rowAt c.rows i).length ≤ 2) :
    ¬ a∣valueAt fixedOps c.rows i (rowAt c.rows i).length := by
  have lo := (show 1 ≤ i by omega)
  have lookup : c.rows[i-1]?=some (rowAt c.rows i) := by
    simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < c.rows.length)]
  obtain ⟨x,tail,R⟩ := List.exists_cons_of_ne_nil (c.nonemptyRow _ (List.mem_of_getElem? lookup))
  have n : nth c.rows i 1=x := by simp [nth,entryAt,lookup.trans (congrArg some R)]
  have X : endpoint c.rows i 1=tEnd x := congrArg tEnd n
  have ta : endpoint c.rows i 1 < a := by
    cases rs with
    | nil =>
      have D := smaller_after_first_singleton G.1.1 G.1.2.2 seg R₀ A bound i P I x (by simp [R])
      exact X.symm ▸ (tEnd_le_all x).trans_lt D
    | cons u rs =>
      exact unit_one_later_head_end_lt G.1.1 R₀ A (by simp) P U
  cases tail with
  | nil =>
    have H := DotWilkenBridgePrincipalGridBound.one_cell_suffix_below_grid G nz seg lo I U
      (epsP₁₉ A) (eps_first_sector_bho_inf bound) ta
    rw [first_sector_epsilon_grid_identity A bound] at H
    simpa [R] using H
  | cons b rest =>
    have rest0 : rest=[] := by
      cases rest with
      | nil => rfl
      | cons d ds => simp [R] at W
    have H := two_cell_nongrid G T nz seg lo I U R A bound (X ▸ ta)
    simpa [R,rest0] using H

theorem actual_later_short_unit_one_nongrid {c : IndexChain} {a : O} {rs : List O}
    (G : GuardedRegular c) (T : Tracking c) (R : c.rows[0]?=some (a::rs))
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (p : 1 < c.rows.length)
    (U : (unit c.rows c.rows.length).value=1)
    (W : (rowAt c.rows c.rows.length).length ≤ 2) :
    ¬ a∣Wilken2021W54TrackingEvaluation.value fixedOps c.rows := by
  have first : Wilken2021W48IndexSegmentation.firstVal c.rows=a := by
    unfold Wilken2021W48IndexSegmentation.firstVal Wilken2021W48IndexSegmentation.firstRow
      Wilken2021W48IndexSegmentation.headVal
    cases e : c.rows with
    | nil => simp [e] at R
    | cons l ls =>
      have L : l=a::rs := by simpa [e] using R
      simp [L]
  have seg : (initialSegment c.rows).1=0 := by
    change (upsilonSeg (Wilken2021W48IndexSegmentation.firstVal c.rows)).1=0
    rw [first,upsilonSeg_eq_zero_iff.2 ((eps_first_sector_bho_inf H).trans_eq upsilon_one.symm)]
  have nz : c.rows≠[[0]] := by
    intro eq
    have L : a=0 := by simpa [eq,Wilken2021W48IndexSegmentation.firstVal,
      Wilken2021W48IndexSegmentation.firstRow,Wilken2021W48IndexSegmentation.headVal] using first.symm
    exact (one_lt_of_eps A).pos.ne' L
  exact later_short_unit_one_nongrid G T nz seg R A H p le_rfl U W

#print axioms actual_later_short_unit_one_nongrid
#print axioms later_short_unit_one_nongrid
#print axioms fixed_offset_below_earlier_bho_cut
#print axioms fixed_nu_below_earlier_bho_cut
#print axioms local_kappa_depth_below
end
end LogicUnity.CrossRepo.DotWilkenBridgeDepthCone
