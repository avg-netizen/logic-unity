import LogicUnity.CrossRepo.DotWilkenBridgeTerminalGridBound
import LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays

namespace LogicUnity.CrossRepo.DotWilkenBridgeNuRayReduction
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation Wilken2021W54TrackingEvaluation
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W87CheckedTrackingOperands
open Wilken2021W86CanonicalTrackingOperators (Scope scope_unique)
open Wilken2021W99UniformFiniteKappaTail (scope_nat)
open Wilken2021W126DestinationUnitIdentification (stack_last_full)
open DotWilkenBridgePrincipalGridBound DotWilkenBridgePaperEnumeration
noncomputable section
set_option maxHeartbeats 800000

abbrev fixedOffset (t g : O) : O :=
  depthOffset t (fun y => (trackingPair [t] y).1) (fun y => (trackingPair [t] y).2) g

private theorem fixed_scope_zero {t : O} (S : Scope [t]) :
    trackingPair [t] 0=(0,0) := by
  let N : Nonempty (Scope [t]) := ⟨S⟩
  have ne : ([t] : List O)≠[] := by simp
  rw [trackingPair,if_neg ne,dif_pos N,scope_unique ne (Classical.choice N) S]
  simpa using scope_nat S 0

private theorem singleton_scope_data {t : O} (e : IsEps t) (ti : t < infOp 1)
    (S : Scope [t]) : S.stack.base=t ∧ S.stack.μ=muBase 1 t := by
  have N : S.stack.fullRefs≠[] := by rw [S.refs]; simp
  have last := stack_last_full S.stack N
  rw [S.refs] at last
  have B : S.stack.base=t := by simpa using last.symm
  have M := Wilken2021W85ReferenceStackRealization.stack_mu S.legal N
  rw [B,segmentMu_one_of (one_lt_of_eps e) ti] at M
  exact ⟨B,M⟩

private theorem fixed_nu_on_singleton {t b : O} (B : IsEps t) (ti : t < infOp 1)
    (S : Scope [t]) (M : b ≤ muBase 1 t) :
    fixedOps.nu [t] b=fullNu [t] t (fun y => (trackingPair [t] y).1)
      (fun y => (trackingPair [t] y).2) b := by
  have ⟨bt,mb⟩ := singleton_scope_data B ti S
  change trackingNu [t] b=_
  let N : [t]≠[] ∧ Nonempty (Scope [t]) := ⟨by simp,⟨S⟩⟩
  rw [trackingNu,dif_pos N]
  dsimp only
  rw [scope_unique N.1 (Classical.choice N.2) S,mb,if_pos M,bt]

private theorem principal_mul_omega_le {q m : O} (P : IsAddPrincipal q)
    (M : IsAddPrincipal m) (L : q < m) : q*ω ≤ m := by
  obtain ⟨e,E⟩ := principal_eq_opow P.1 P.2
  obtain ⟨f,F⟩ := principal_eq_opow M.1 M.2
  rw [← E,← F] at L ⊢
  rw [←opow_succ]
  exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.2 ((opow_lt_opow_iff_right one_lt_omega0).1 L))

private theorem query_below_inf_end_eq {t g : O} (g0 : g≠0)
    (gi : g < oneInf (baseΩ t)) :
    queried t g=queried t (tEnd g) := by
  unfold queried
  rw [rhoExt_of_ne gi.ne,rhoExt_of_ne ((tEnd_le g0).trans_lt gi).ne,rhoOp,rhoOp,
    Wilken2021W63TrackingDepth.logend_end_eq g0]

private theorem query_zero {t : O} (e : IsEps t) : queried t 0=0 := by
  have I : (0:O) < oneInf (baseΩ t) := (one_lt_of_eps e).pos.trans (lt_infOp (.inr e))
  rw [queried,rhoExt_of_ne I.ne,rhoOp_of_logend_eq_zero (by simp [logend])]

private theorem query_one {t : O} (e : IsEps t) : queried t 1=0 := by
  have I : (1:O) < oneInf (baseΩ t) := (one_lt_of_eps e).trans (lt_infOp (.inr e))
  rw [queried,rhoExt_of_ne I.ne,rhoOp_of_logend_eq_zero
    ((logend_eq_zero_iff_tEnd one_ne_zero).2 tEnd_one)]

/-- Only the upper inequality of Corollary 3.47(2) is needed,
and only at a single-base principal ω-ray. -/
def NuRayMajorizesOffsets (t : O) : Prop :=
  ∀ q, IsAddPrincipal q → 1 < q → q*ω ≤ muBase 1 t →
    fixedOffset t q ≤ fixedOps.nu [t] (q*ω)

theorem depth_bound_of_principal_nu_rays {t a : O} (e : IsEps t) (A : IsEps a)
    (L : t < a) (B : a ≤ DotWilkenHeight.towerID 1) (S : Scope [t])
    (R : NuRayMajorizesOffsets t) :
    ∀ g < muBase 1 t, fixedOffset t g < fixedOps.kappa [] a := by
  have ai : a < infOp 1 := by
    rw [infOp_one]
    exact B.trans_lt (DotWilkenHeight.towerID_lt_W 1)
  have ti := L.trans ai
  have K : IsAddPrincipal (fixedOps.kappa [] a) :=
    (first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have mi : muBase 1 t < oneInf (baseΩ t) := by
    exact ((all_earlier_arith_caps_lt_epsilon_below_BHO e A L B).1.trans ai).trans_eq
      (infOp_eq_of_mem_Ico (.inl rfl) (.inr e) (one_lt_of_eps e).le ti).symm
  have z := fixed_scope_zero S
  intro g G
  by_cases g0 : g=0
  · subst g
    simpa [fixedOffset,depthOffset,query_zero e,z] using K.2.bot_lt
  let q := tEnd g
  have Q : IsAddPrincipal q := tEnd_spec g0
  have eq : fixedOffset t g=fixedOffset t q := by
    simp only [fixedOffset,depthOffset]
    rw [query_below_inf_end_eq g0 (G.trans mi)]
  rw [eq]
  rcases (one_le_iff_pos.2 Q.2.bot_lt).eq_or_lt with q1|q1
  · rw [←q1]
    simpa [fixedOffset,depthOffset,query_one e,z] using K.2.bot_lt
  · have m := principal_mul_omega_le Q (Wilken2021.muBase_principal 1 t) ((tEnd_le g0).trans_lt G)
    have qm := Wilken2021.eval_mul_principal Q
      ⟨isPrincipal_add_omega0,omega0_ne_zero⟩
    have b1 : 1 < q*ω := q1.trans_le (le_mul_of_one_le_right bot_le one_lt_omega0.le)
    have mS := (singleton_scope_data e ti S).2.symm ▸ m
    have ray := R q Q q1 m
    rw [fixed_nu_principal (by simp) S mS qm b1] at ray
    exact ray.trans_lt (strict_principal_suffix_bound e (epsP₁₉ A) ai L qm b1 m)

theorem ν_below_grid_of_principal_nu_rays {t a b : O} (e : IsEps t) (A : IsEps a)
    (L : t < a) (B : a ≤ DotWilkenHeight.towerID 1) (S : Scope [t])
    (R : NuRayMajorizesOffsets t) (M : b ≤ muBase 1 t) :
    fixedOps.nu [t] b < fixedOps.kappa [] a := by
  have ai : a < infOp 1 := by rw [infOp_one]; exact B.trans_lt (DotWilkenHeight.towerID_lt_W 1)
  have ti := L.trans ai
  have K : IsAddPrincipal (fixedOps.kappa [] a) :=
    (first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have Z := strict_global_kappa_principal (epsP₁₉ e) (epsP₁₉ A) ai L
  rw [first_sector_fixed_kappa_eval (epsP₁₉ e) ti] at Z
  rw [fixed_nu_on_singleton e ti S M]
  exact fullNu_below_grid_of_depth K Z
    (fun q Q pq qo => strict_principal_suffix_bound e (epsP₁₉ A) ai L pq qo Q)
    (depth_bound_of_principal_nu_rays e A L B S R) b M

/-- The ω-ray identity from the paper is a sufficient import. This
lemma does not assert that identity for the repaired operators. -/
theorem ray_majorization_of_wilken_identity {t : O}
    (H : ∀ q, IsAddPrincipal q → 1 < q → q*ω ≤ muBase 1 t →
      fixedOps.nu [t] (q*ω)=(fixedOps.nu [t] q+fixedOffset t q)*ω) :
    NuRayMajorizesOffsets t := by
  intro q P Q M
  rw [H q P Q M]
  exact le_add_self.trans (le_mul_of_one_le_right zero_le one_lt_omega0.le)

open Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open Wilken2021W52TrackingChain (Tracking)
open Wilken2021W53EvaluationReferences
open Wilken2021W130CountableMaxplusExistence (GuardedRegular)
open Wilken2021W187ProperPrefixComparison (countable_operands)
open DotWilkenBridgeSmallUnitScope (small_unit_row_scope)
open DotWilkenBridgeUnitOneKappa (repaired_pair_nongrid_of_nu_bound)

theorem two_cell_nongrid_of_singleton_ray {c : IndexChain} {i : ℕ} {a x b : O}
    {rest : List O} (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (U : (unit c.rows i).value=1) (R : rowAt c.rows i=x::b::rest)
    (A : IsEps a) (bound : a ≤ DotWilkenHeight.towerID 1) (L : tEnd x < a)
    (ray : NuRayMajorizesOffsets (tEnd x)) :
    ¬ (fixedOps.kappa [] a)∣valueAt fixedOps c.rows i 2 := by
  have ai : a < infOp 1 := by
    rw [infOp_one]
    exact bound.trans_lt (DotWilkenHeight.towerID_lt_W 1)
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
  apply repaired_pair_nongrid_of_nu_bound G T nz P I W
    ((first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _)
  change fixedOps.nu (ers c.rows i 2) (nth c.rows i 2) < _
  rw [E,j]
  exact ν_below_grid_of_principal_nu_rays X A L bound S ray D

theorem public_nu_finite_principal_ray {t q : O} (te : IsEps t)
    (ti : t < infOp 1) (S : Scope [t]) (Q : IsAddPrincipal q) (q1 : 1 < q)
    (M : q*ω ≤ muBase 1 t) (n : ℕ) :
    fixedOps.nu [t] (q*((n:O)+1))=
      (fixedOps.nu [t] q+fixedOffset t q)*(n:O)+fixedOps.nu [t] q := by
  have H (n : ℕ) : q*((n:O)+1) < q*ω :=
    mul_lt_mul_of_pos_left (by simpa only [Nat.cast_succ] using natCast_lt_omega0 n.succ) Q.2.bot_lt
  have qM : q ≤ muBase 1 t := (le_mul_of_one_le_right zero_le one_lt_omega0.le).trans M
  have ni : muBase 1 t < oneInf (baseΩ t) := by
    have H := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ te) (one_lt_of_eps te).le ti
    rw [baseΩ_one] at H
    have D := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) te
      (one_lt_of_eps te) (by simpa only [baseΩ_one] using H)
    rw [baseΩ_one] at D
    simpa only [muBase,baseΩ_one] using (lemma_3_7_bounds stdLadder (baseLadder (.inr te)) (baseΩ_zero t) H D).2
  induction n with
  | zero => simp
  | succ n ih =>
    let g := q*((n:O)+1)
    have gp : 0 < g := mul_pos Q.2.bot_lt (lt_add_one _).bot_lt
    have eq : q*((n.succ:O)+1)=g+q := by rw [Nat.cast_succ,mul_add_one]
    have lam : IsSuccLimit (g+q) :=
      isSuccLimit_add g (isSuccLimit_of_isPrincipal_add q1 Q.1)
    have an : IsLastSplit g q (g+q) := ⟨rfl,Q.1,Q.2,dvd_mul_right _ _⟩
    have endg : tEnd g=q := tEnd_eq Q.1 Q.2 rfl
    have off : fixedOffset t g=fixedOffset t q := by
      simp only [fixedOffset,depthOffset]
      rw [query_below_inf_end_eq gp.ne' (((H n).trans_le M).trans ni),endg]
    have gM : g ≤ muBase 1 t := (H n).le.trans M
    have mnew : g+q ≤ muBase 1 t := eq ▸ ((H n.succ).le.trans M)
    rw [eq,fixed_nu_on_singleton te ti S mnew,fullNu_lim _ _ _ _ lam an gp.ne']
    change fullNu [t] t _ _ g+fixedOffset t g+fullNu [t] t _ _ q=_
    rw [←fixed_nu_on_singleton te ti S gM,←fixed_nu_on_singleton te ti S qM,off,ih,
      Nat.cast_succ,mul_add_one]
    simp only [add_assoc]

theorem nu_finite_principal_ray_sup {t q : O} (te : IsEps t) (ti : t < infOp 1)
    (S : Scope [t]) (Q : IsAddPrincipal q) (q1 : 1 < q) (M : q*ω ≤ muBase 1 t) :
    (⨆ n : ℕ, fixedOps.nu [t] (q*((n:O)+1)))=
      (fixedOps.nu [t] q+fixedOffset t q)*ω := by
  simp only [public_nu_finite_principal_ray te ti S Q q1 M]
  let v := fixedOps.nu [t] q
  let o := fixedOffset t q
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    calc
      (v+o)*(n:O)+v ≤ (v+o)*(n:O)+(v+o) := add_le_add_right le_self_add _
      _ = (v+o)*((n:O)+1) := (mul_add_one _ _).symm
      _ ≤ (v+o)*ω := mul_le_mul_right (by simpa only [Nat.cast_succ] using (natCast_lt_omega0 n.succ).le) _
  · rw [←iSup_natCast,Ordinal.mul_iSup]
    exact Ordinal.iSup_le (fun n => le_self_add.trans (Ordinal.le_iSup
      (fun n : ℕ => (v+o)*(n:O)+v) n))

theorem corollary_347_nu_iff_finite_ray_continuity {t q : O} (te : IsEps t)
    (ti : t < infOp 1) (S : Scope [t]) (Q : IsAddPrincipal q) (q1 : 1 < q)
    (M : q*ω ≤ muBase 1 t) :
    fixedOps.nu [t] (q*ω)=(fixedOps.nu [t] q+fixedOffset t q)*ω ↔
      fixedOps.nu [t] (q*ω)=(⨆ n : ℕ, fixedOps.nu [t] (q*((n:O)+1))) := by
  rw [nu_finite_principal_ray_sup te ti S Q q1 M]

theorem ray_majorization_of_double_point_comparison {t : O} (te : IsEps t)
    (ti : t < infOp 1) (S : Scope [t])
    (H : ∀ q, IsAddPrincipal q → 1 < q → q*ω ≤ muBase 1 t →
      fixedOps.nu [t] (q*2) ≤ fixedOps.nu [t] (q*ω)) :
    NuRayMajorizesOffsets t := by
  intro q Q B M
  have E := public_nu_finite_principal_ray te ti S Q B M 1
  have U : fixedOffset t q ≤ fixedOps.nu [t] (q*2) := by
    have EE : (1:O)+1=2 := one_add_one_eq_two
    rw [Nat.cast_one,EE,mul_one] at E
    rw [E]
    exact le_add_self.trans le_self_add
  exact U.trans (H q Q B M)

#print axioms corollary_347_nu_iff_finite_ray_continuity
#print axioms ray_majorization_of_double_point_comparison
#print axioms nu_finite_principal_ray_sup
#print axioms two_cell_nongrid_of_singleton_ray
#print axioms ν_below_grid_of_principal_nu_rays
#print axioms ray_majorization_of_wilken_identity
#print axioms depth_bound_of_principal_nu_rays
end
end LogicUnity.CrossRepo.DotWilkenBridgeNuRayReduction
