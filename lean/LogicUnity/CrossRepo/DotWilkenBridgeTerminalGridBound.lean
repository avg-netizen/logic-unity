import LogicUnity.CrossRepo.DotWilkenBridgePrincipalGridBound
namespace LogicUnity.CrossRepo.DotWilkenBridgeTerminalGridBound
open Ordinal Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open Wilken2021W26PrincipalComponents (eval nuPrincipal)
open Wilken2021W53EvaluationReferences Wilken2021W54TrackingEvaluation
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W87CheckedTrackingOperands
open Wilken2021W130CountableMaxplusExistence (GuardedRegular)
open Wilken2021W187ProperPrefixComparison (countable_operands)
open Wilken2021W52TrackingChain (Tracking)
open Wilken2021W86CanonicalTrackingOperators
open Wilken2021W191NuTerminalFactor (actual_nu_terminal_factor)
open DotWilkenBridgeUnitOneKappa DotWilkenBridgeSmallUnitScope DotWilkenBridgePrincipalGridBound
noncomputable section

private theorem row_lookup {g : Grid} {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    g[i-1]?=some (rowAt g i) := by
  simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < g.length)]

/-- There is no need to bound the entire ν value. If its operand ends
in a principal d>1, the terminal summand alone is below the grid. -/
theorem two_cell_nongrid_of_terminal_gt_one {c : IndexChain} {i : ℕ} {a x b : O}
    {rest : List O} (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (U : (unit c.rows i).value=1) (R : rowAt c.rows i=x::b::rest)
    (A : IsAddPrincipal a) (core : a < infOp 1) (L : tEnd x < a)
    (b1 : 1 < tEnd b) :
    ¬ (fixedOps.kappa [] a)∣valueAt fixedOps c.rows i 2 := by
  have lookup := row_lookup P I
  have H := (G.1.1 _ (List.mem_of_getElem? lookup)).2
  rw [R,List.isChain_cons_cons] at H
  have X : IsEps (tEnd x) := H.1.1
  have D := H.1.2
  rw [segmentMu_one_of (one_lt_of_eps X) (L.trans core)] at D
  have W : 1 < (rowAt c.rows i).length := by simp [R]
  have E := (small_unit_row_scope G.1.1 seg P I U R).1
  have rowQ : c.rows[i-1]?=some (x::b::rest) := lookup.trans (congrArg some R)
  have j : nth c.rows i 2=b := by simp [nth,entryAt,rowQ]
  have v := actual_nu_terminal_factor c G T nz P I (by decide : 1 ≤ (1:ℕ)) W
  have EE : endpoint c.rows i 2=tEnd b := congrArg tEnd j
  have fac := v (EE.symm ▸ b1)
  have bn := (Wilken2021W125MaximalHistoryInvariant.good_regular c G.1 nz).pos _ (List.mem_of_getElem? lookup) _
    (Wilken2021W187ProperPrefixComparison.actual_operand_mem c P I (j:=2) (by decide) (by omega))
  rw [j] at bn
  have V := valid_tail_nu G.1 G.2.1 (countable_operands c G) P I
    (by decide : 1 ≤ (1:ℕ)) W (show tEnd b ≤ nth c.rows i 2 by rw [j]; exact tEnd_le bn)
  change ValidNu (ers c.rows i 2) (tEnd b) at V
  rw [E] at V
  obtain ⟨S,sne,sm⟩ := V
  have B := tEnd_spec bn
  have F : tailValue fixedOps c.rows i 2=nuPrincipal [tEnd x] (tEnd b) := by
    simp only [tailValue,evalArgument,show (2:ℕ)≠1 by decide,if_false,E,EE]
    exact fixed_nu_principal sne S sm B b1
  change tEnd (valueAt fixedOps c.rows i 2)=tailValue fixedOps c.rows i 2 at fac
  rw [F] at fac
  have Z : 0 < nuPrincipal [tEnd x] (tEnd b) := (Wilken2021W25Evaluator.evalO_isAddPrincipal _).2.bot_lt
  have W0 : valueAt fixedOps c.rows i 2≠0 := by
    intro e
    rw [e] at fac
    have t0 : tEnd (0:O)=0 := by
      have no : ¬∃ a b, IsLastSplit a b (0:O) := by
        rintro ⟨a,b,h⟩
        have le : b ≤ a+b := le_add_self
        rw [←h.1] at le
        exact h.2.2.1 (le_antisymm le zero_le)
      simp [tEnd,lastSplit,no]
    exact Z.ne' (fac.symm.trans t0)
  obtain ⟨d,dE⟩ := exists_eq_tEnd_mul W0
  have Q := strict_principal_suffix_bound X A core L B b1 ((tEnd_le bn).trans D)
  have AP : IsAddPrincipal (fixedOps.kappa [] a) :=
    (first_sector_fixed_kappa_eval A core).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have val : valueAt fixedOps c.rows i 2 =
      nuPrincipal [tEnd x] (tEnd b)*d+nuPrincipal [tEnd x] (tEnd b) := by
    rw [dE,mul_add,mul_one,fac]
  rw [val]
  exact DotWilkenBridgePaperEnumeration.nongrid_of_positive_small_suffix AP.1 AP.2.bot_lt Z Q

theorem singleton_nu_keeps_base_if_dual_one {t g : O}
    (V : ValidNu [t] (g+1)) (dual : dualAt t g=1) :
    ∃ p, fixedOps.nu [t] (g+1)=p+eval [t] := by
  obtain ⟨S,N,H⟩ := V
  have last := Wilken2021W126DestinationUnitIdentification.stack_last_full S.stack
    (S.refs.symm ▸ N)
  rw [S.refs] at last
  have E : S.stack.base=t := by simpa using last.symm
  have L : fixedOps.nu [t] (g+1)=fullNu [t] S.stack.base
      (fun y => (trackingPair [t] y).1) (fun y => (trackingPair [t] y).2) (g+1) := by
    change trackingNu [t] (g+1)=_
    let B : [t]≠[] ∧ Nonempty (Scope [t]) := ⟨N,⟨S⟩⟩
    rw [trackingNu,dif_pos B]
    dsimp only
    rw [scope_unique N (Classical.choice B.2) S,if_pos H]
  rw [L,fullNu_successor,E,dual]
  refine ⟨fullNu [t] t (fun y => (trackingPair [t] y).1) (fun y => (trackingPair [t] y).2) g +
    depthOffset t (fun y => (trackingPair [t] y).1) (fun y => (trackingPair [t] y).2) g,?_⟩
  rw [Nat.cast_one,one_mul]

theorem two_cell_nongrid_if_dual_one {c : IndexChain} {i : ℕ} {a x g : O}
    {rest : List O} (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (U : (unit c.rows i).value=1) (R : rowAt c.rows i=x::(g+1)::rest)
    (A : IsAddPrincipal a) (core : a < infOp 1) (L : tEnd x < a)
    (dual : dualAt (tEnd x) g=1) :
    ¬ (fixedOps.kappa [] a)∣valueAt fixedOps c.rows i 2 := by
  have lookup := row_lookup P I
  have H := (G.1.1 _ (List.mem_of_getElem? lookup)).2
  rw [R,List.isChain_cons_cons] at H
  have X : IsEps (tEnd x) := H.1.1
  have W : 1 < (rowAt c.rows i).length := by simp [R]
  have E := (small_unit_row_scope G.1.1 seg P I U R).1
  have rowQ : c.rows[i-1]?=some (x::(g+1)::rest) := lookup.trans (congrArg some R)
  have j : nth c.rows i 2=g+1 := by simp [nth,entryAt,rowQ]
  have V := valid_tail_nu G.1 G.2.1 (countable_operands c G) P I
    (by decide : 1 ≤ (1:ℕ)) W le_rfl
  change ValidNu (ers c.rows i 2) (nth c.rows i 2) at V
  rw [E,j] at V
  obtain ⟨p,Q,-⟩ := repaired_pair_nu_suffix G T nz P I W
  have eq : indexValue fixedOps c.rows i 2=fixedOps.nu [tEnd x] (g+1) := by
    simp [indexValue,evalArgument,E,j]
  obtain ⟨q,H⟩ := singleton_nu_keeps_base_if_dual_one V dual
  rw [eq,H,←add_assoc] at Q
  have K := strict_global_kappa_principal (epsP₁₉ X) A core L
  rw [first_sector_fixed_kappa_eval (epsP₁₉ X) (L.trans core)] at K
  have AP : IsAddPrincipal (fixedOps.kappa [] a) :=
    (first_sector_fixed_kappa_eval A core).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  rw [Q]
  exact DotWilkenBridgePaperEnumeration.nongrid_of_positive_small_suffix AP.1 AP.2.bot_lt
    (Wilken2021W25Evaluator.evalO_isAddPrincipal _).2.bot_lt K

/-- The only remaining two-cell grid candidates are actual successors
at a χ-one restart, not generic nonprincipal limits. -/
theorem two_cell_grid_forces_critical_successor {c : IndexChain} {i : ℕ} {a x b : O}
    {rest : List O} (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (U : (unit c.rows i).value=1) (R : rowAt c.rows i=x::b::rest)
    (A : IsAddPrincipal a) (core : a < infOp 1) (L : tEnd x < a)
    (grid : (fixedOps.kappa [] a)∣valueAt fixedOps c.rows i 2) :
    ∃ g, b=g+1 ∧ dualAt (tEnd x) g=0 := by
  have small : tEnd b ≤ 1 := le_of_not_gt (fun gt =>
    two_cell_nongrid_of_terminal_gt_one G T nz seg P I U R A core L gt grid)
  have look := row_lookup P I
  have W : 2 ≤ (rowAt c.rows i).length := by simp [R]
  have bn := (Wilken2021W125MaximalHistoryInvariant.good_regular c G.1 nz).pos _
    (List.mem_of_getElem? look) _
    (Wilken2021W187ProperPrefixComparison.actual_operand_mem c P I (j:=2) (by decide) W)
  have j : nth c.rows i 2=b := by simp [nth,entryAt,look.trans (congrArg some R)]
  rw [j] at bn
  have end1 := le_antisymm small (Order.one_le_iff_pos.2 (tEnd_spec bn).2.bot_lt)
  obtain ⟨g,B⟩ := exists_eq_tEnd_mul bn
  rw [end1,one_mul] at B
  refine ⟨g,B,?_⟩
  by_contra Z
  have d : dualAt (tEnd x) g=1 := by
    unfold dualAt at Z ⊢
    omega
  exact two_cell_nongrid_if_dual_one G T nz seg P I U (B ▸ R) A core L d grid

#print axioms two_cell_grid_forces_critical_successor
#print axioms two_cell_nongrid_if_dual_one
#print axioms two_cell_nongrid_of_terminal_gt_one
end
end LogicUnity.CrossRepo.DotWilkenBridgeTerminalGridBound
