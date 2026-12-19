import LogicUnity.CrossRepo.DotWilkenBridgeUnitOneKappa

namespace LogicUnity.CrossRepo.DotWilkenBridgePrincipalGridBound
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open Wilken2021W26PrincipalComponents (eval nuPrincipal kappa_equals_segment_eval principal_segment_ts)
open Wilken2021W53EvaluationReferences Wilken2021W54TrackingEvaluation
open Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W25Evaluator (repaired_thm336)
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W87CheckedTrackingOperands
open Wilken2021W130CountableMaxplusExistence (GuardedRegular)
open Wilken2021W187ProperPrefixComparison (countable_operands)
open Wilken2021W52TrackingChain (Tracking)
open Wilken2021W86CanonicalTrackingOperators (Scope)
open DotWilkenBridgeUnitOneKappa
open DotWilkenBridgeSmallUnitScope
noncomputable section
set_option maxHeartbeats 700000

private theorem no_root_in_core {x : O} (P : 0 < x) (I : x < infOp 1) :
    x ∉ Set.range upsilon := by
  rintro ⟨i,rfl⟩
  have k : 1 ≤ i := one_le_iff_pos.2 (by
    by_contra! H
    have E := le_antisymm H (zero_le : (0:O) ≤ i)
    simpa [E,upsilon_zero] using P)
  exact I.not_ge (upsilon_one ▸ upsilon_strictMono.monotone k)

theorem first_sector_fixed_kappa_eval {x : O} (P : IsAddPrincipal x) (I : x < infOp 1) :
    fixedOps.kappa [] x=eval [x] := by
  have C := I.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have Z := upsilonSeg_eq_zero_iff.2 (I.trans_eq upsilon_one.symm)
  rw [fixed_kappa_global x C P,paperGlobalPrincipal,if_neg (no_root_in_core P.2.bot_lt I),Z]
  simpa [segPrefix,upsilon_zero] using
    kappa_equals_segment_eval (l:=0) (m:=0) (Or.inl rfl) P
      (by simpa [upsilon_zero] using P.2.bot_lt)
      (by simpa [upsilon_one] using I.le)

private theorem core_one_ts {x : O} (P : IsAddPrincipal x) (I : x < infOp 1) :
    IsExtTS [x] := by
  have low : upsilon 0 < x := by simpa [upsilon_zero] using P.2.bot_lt
  have hi : x ≤ upsilon (0+(1:O)) := by simpa [upsilon_one] using I.le
  have H := principal_segment_ts (l:=0) (m:=0)
    (Or.inl rfl) P (by simpa using low) (by simpa using hi)
  exact ⟨0,by simpa [segPrefix] using H⟩

private theorem core_two_ts {t b : O} (te : IsEps t) (I : t < infOp 1)
    (P : IsAddPrincipal b) (B : 1 < b) (M : b ≤ muBase 1 t) : IsExtTS [t,b] := by
  have R : IsLamRS 0 [t] := by
    refine ⟨.inl rfl,0,[t],rfl,.inr ⟨t,?_⟩⟩
    simpa [upsilon_zero] using (RefEnd.first (one_lt_of_eps te) te I)
  have C : b ≤ segmentMu t := (segmentMu_one_of (one_lt_of_eps te) I).symm ▸ M
  exact ⟨0,.inl rfl,b,P,.inr ⟨[],t,rfl,R,B,C⟩⟩

theorem strict_principal_suffix_bound {t b a : O} (te : IsEps t)
    (A : IsAddPrincipal a) (I : a < infOp 1) (ta : t < a)
    (P : IsAddPrincipal b) (B : 1 < b) (M : b ≤ muBase 1 t) :
    nuPrincipal [t] b < fixedOps.kappa [] a := by
  rw [first_sector_fixed_kappa_eval A I]
  exact (repaired_thm336.2.2.2.1 _ _ (core_two_ts te (ta.trans I) P B M)
    (core_one_ts A I)).1 (SeqLexLT.mid [] ta [b] [])

theorem strict_global_kappa_principal {t a : O} (T : IsAddPrincipal t)
    (A : IsAddPrincipal a) (I : a < infOp 1) (ta : t < a) :
    fixedOps.kappa [] t < fixedOps.kappa [] a := by
  rw [first_sector_fixed_kappa_eval T (ta.trans I),first_sector_fixed_kappa_eval A I]
  exact (repaired_thm336.2.2.2.1 _ _ (core_one_ts T (ta.trans I)) (core_one_ts A I)).1
    (SeqLexLT.mid [] ta [] [])

/-- Once the scheduled depth offsets are below the cut, the full ν
recursion stays strictly below that cut, including nonprincipal limits. -/
theorem fullNu_below_grid_of_depth {r : List O} {t a M : O} {κ dp : O→O}
    (A : IsAddPrincipal a) (Z : eval r < a)
    (P : ∀ b ≤ M, IsAddPrincipal b → 1 < b → nuPrincipal r b < a)
    (H : ∀ g < M, depthOffset t κ dp g < a) : ∀ b ≤ M, fullNu r t κ dp b < a := by
  have D (g : O) : (dualAt t g : O)*eval r < a := by
    have k : dualAt t g=0 ∨ dualAt t g=1 := by
      unfold dualAt
      omega
    rcases k with k|k
    · simpa [k] using (A.2.bot_lt : 0 < a)
    · simpa [k] using Z
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b IH =>
    intro B
    rw [fullNu.eq_def]
    split
    · exact Z
    split
    · rename_i p
      exact P b B p.1 p.2
    split
    · rename_i h
      have lt := (lt_add_one h.choose).trans_eq h.choose_spec.symm
      exact A.1 (A.1 (IH _ lt (lt.le.trans B)) (H _ (lt.trans_le B))) (D _)
    dsimp only
    split
    · rename_i h
      exact A.1 (A.1 (IH _ h.1 (h.1.le.trans B)) (H _ (h.1.trans_le B)))
        (IH _ h.2 (h.2.le.trans B))
    · exact Z

private theorem row_lookup {g : Grid} {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    g[i-1]?=some (rowAt g i) := by
  simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < g.length)]

theorem one_cell_suffix_below_grid {c : IndexChain} {i : ℕ} {a : O}
    (G : GuardedRegular c) (nz : c.rows≠[[0]]) (seg : (initialSegment c.rows).1=0)
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1)
    (A : IsAddPrincipal a) (core : a < infOp 1) (L : endpoint c.rows i 1 < a) :
    ¬ (fixedOps.kappa [] a)∣valueAt fixedOps c.rows i 1 := by
  have R := List.mem_of_getElem? (row_lookup P I)
  have J := List.length_pos_iff.2 (c.nonemptyRow _ R)
  have X := (Wilken2021W125MaximalHistoryInvariant.good_regular c G.1 nz).pos _ R _
    (Wilken2021W187ProperPrefixComparison.actual_operand_mem c P I le_rfl J)
  have T : IsAddPrincipal (endpoint c.rows i 1) := tEnd_spec X
  have E := strict_global_kappa_principal T A core L
  obtain ⟨p,W⟩ := repaired_unit_one_head_suffix G nz seg P I U
  have A' : IsAddPrincipal (fixedOps.kappa [] a) :=
    (first_sector_fixed_kappa_eval A core).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have T' : IsAddPrincipal (fixedOps.kappa [] (endpoint c.rows i 1)) :=
    (first_sector_fixed_kappa_eval T (L.trans core)).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _
  rw [W]
  exact DotWilkenBridgePaperEnumeration.nongrid_of_positive_small_suffix A'.1 A'.2.bot_lt T'.2.bot_lt E

theorem two_cell_principal_suffix_below_grid {c : IndexChain} {i : ℕ} {a x b : O}
    {rest : List O} (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]])
    (seg : (initialSegment c.rows).1=0) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (U : (unit c.rows i).value=1) (R : rowAt c.rows i=x::b::rest)
    (A : IsAddPrincipal a) (core : a < infOp 1) (L : tEnd x < a)
    (B : IsAddPrincipal b) (b1 : 1 < b) :
    ¬ (fixedOps.kappa [] a)∣valueAt fixedOps c.rows i 2 := by
  have look := row_lookup P I
  have M := List.mem_of_getElem? look
  have H := (G.1.1 _ M).2
  rw [R,List.isChain_cons_cons] at H
  have X : IsEps (tEnd x) := H.1.1
  have D := H.1.2
  rw [segmentMu_one_of (one_lt_of_eps X) (L.trans core)] at D
  have W : 1 < (rowAt c.rows i).length := by simp [R]
  have E := (small_unit_row_scope G.1.1 seg P I U R).1
  have rowQ : c.rows[i-1]?=some (x::b::rest) := look.trans (congrArg some R)
  have j : nth c.rows i 2=b := by simp [nth,entryAt,rowQ]
  have V := valid_tail_nu G.1 G.2.1 (countable_operands c G) P I
    (by decide : 1 ≤ (1:ℕ)) W le_rfl
  change ValidNu (ers c.rows i 2) (nth c.rows i 2) at V
  rw [E,j] at V
  obtain ⟨S,sne,sm⟩ := V
  have F : indexValue fixedOps c.rows i 2=nuPrincipal [tEnd x] b := by
    simp only [indexValue,evalArgument,show (2:ℕ)≠1 by decide,if_false,E,j]
    exact fixed_nu_principal sne S sm B b1
  apply repaired_pair_nongrid_of_nu_bound G T nz P I W
    ((first_sector_fixed_kappa_eval A core).symm ▸ Wilken2021W25Evaluator.evalO_isAddPrincipal _)
  rw [F]
  exact strict_principal_suffix_bound X A core L B b1 D

#print axioms one_cell_suffix_below_grid
#print axioms two_cell_principal_suffix_below_grid
#print axioms first_sector_fixed_kappa_eval
#print axioms strict_principal_suffix_bound
#print axioms strict_global_kappa_principal
#print axioms fullNu_below_grid_of_depth
end
end LogicUnity.CrossRepo.DotWilkenBridgePrincipalGridBound
