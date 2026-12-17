import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
namespace LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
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
noncomputable section

theorem valid_kappa_smaller {r : List O} {x y : O} (V : ValidKappa r x) (H : y≤x) : ValidKappa r y := by
  rcases V with ⟨rfl,ct⟩ | ⟨S,N,⟨cap,ins⟩|⟨closed,U⟩⟩
  · exact .inl ⟨rfl,H.trans_lt ct⟩
  · exact .inr ⟨S,N,.inl ⟨H.trans cap,H.trans_lt ins⟩⟩
  · refine .inr ⟨S,N,?_⟩
    rcases H.lt_or_eq with lt|eq
    · have F : S.stack.cap=infOp S.stack.base := by rw [U]; rfl
      exact .inl ⟨H.trans_eq (closed.trans F.symm),lt.trans_eq closed⟩
    · exact .inr ⟨eq.trans closed,U⟩

theorem selected_head_effective_refs_below (c : IndexChain) (G : GuardedRegular c)
    {i : ℕ} (I : i<c.rows.length) {w : O} (W : w≤endpoint c.rows (i+1) 1) :
    effectiveRefs (ers c.rows (i+1) 1) w=effectiveRefs (rs c.rows (i+1) 0) w := by
  let x := endpoint c.rows (i+1) 1
  have il : 1 ≤ i+1 := by omega
  have ih : i+1 ≤ c.rows.length := by omega
  have raw := c.nonemptyRow _ (List.mem_of_getElem? (row_lookup il ih))
  have V := valid_head G.1 G.2.1 (countable_operands c G) il ih le_rfl
  have order : (ers c.rows (i+1) 1).Pairwise (· < ·) := by
    rcases V with ⟨Z,_⟩ | ⟨S,_,_⟩
    · simp [Z]
    · rw [← S.refs]
      exact fullrefs_order S.legal
  have P := head_selected_view c G.1.1 I order
  have HA : headArg c.rows i=x := by
    have R : c.rows[i]?=some (rowAt c.rows (i+1)) := by simpa using row_lookup il ih
    change tEnd (headVal (rowAt c.rows (i+1)))=_
    simp [x,endpoint,nth,entryAt,R,headVal,List.head?_eq_getElem?]
  change (rs c.rows (i+1) 0 = (ers c.rows (i+1) 1).filter (fun a => decide (a≤headArg c.rows i))) ∨ _ at P
  rw [HA] at P
  rcases P with E|⟨Roots,For⟩
  · rw [E,effectiveRefs,effectiveRefs,List.filter_filter]
    apply List.filter_congr
    intro a H
    by_cases z : a≤w
    · have ax : a≤x := z.trans W
      simp [z,ax]
    · simp [z]
  · have A : effectiveRefs (ers c.rows (i+1) 1) w=[] := by
      apply List.filter_eq_nil_iff.2
      intro a A
      by_cases z : a≤w
      · simp [z,For a A (z.trans W)]
      · simp [z]
    have B : effectiveRefs (rs c.rows (i+1) 0) w=[] := by
      apply List.filter_eq_nil_iff.2
      intro a H
      simp [Roots a H]
    exact A.trans B.symm

theorem selected_head_pair_below (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i : ℕ} (I : i<c.rows.length) {w : O} (W : w≤endpoint c.rows (i+1) 1) :
    trackingPair (ers c.rows (i+1) 1) w=trackingPair (rs c.rows (i+1) 0) w := by
  have il : 1 ≤ i+1 := by omega
  have ih : i+1 ≤ c.rows.length := by omega
  have U := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il ih)) _
    (actual_operand_mem c il ih le_rfl (List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? (row_lookup il ih)))))
  have L : w≤nth c.rows (i+1) 1 := W.trans (tEnd_le U)
  exact public_pair_agrees_on_effective_refs (valid_head G.1 G.2.1 (countable_operands c G) il ih L)
    (valid_kappa_smaller (selected_head_valid c G T nz I).1 W) (selected_head_effective_refs_below c G I W)

theorem appended_kappa_value_depth (c d : IndexChain) (G : GuardedRegular d) (T : Tracking d)
    {y : O} (Y : y≠0) (D : d.rows=c.rows++[[y]]) :
    ∃ dd : O, fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd =
        value fixedOps c.rows+(trackingPair (ers d.rows (c.rows.length+1) 1) y).total := by
  let i := c.rows.length+1
  let r := ers d.rows i 1
  let s := rs d.rows i 0
  have len : d.rows.length=i := by simp [D,i]
  have il : 1 ≤ i := by simp [i]
  have W : (rowAt d.rows i).length=1 := by simp [D,i,rowAt]
  have v : nth d.rows i 1=y := by simp [D,i,nth,entryAt]
  have t : lastEnd d.rows i=tEnd y := by simp [D,i,lastEnd,rowAt]
  have E : endpoint d.rows i 1=tEnd y := congrArg tEnd v
  have nz : d.rows≠[[0]] := by
    intro Z
    have E := congrArg List.getLast? (D.symm.trans Z)
    simp at E
    exact Y E
  have V : ValidKappa r y := by
    apply valid_head G.1 G.2.1 (countable_operands d G) il (by omega)
    rw [v]
  have eq : trackingPair r (tEnd y)=trackingPair s (tEnd y) := by
    have H : c.rows.length<d.rows.length := by rw [len]; simp [i]
    exact selected_head_pair_below d G T nz H (by rw [show c.rows.length+1=i from rfl,E])
  have dp : (trackingPair s (tEnd y)).2=(trackingPair r y).2 := by
    rw [← eq,← public_depth_terminal V Y]
  have dd : fixedDepth d.rows=some (trackingPair r y).2 := by
    unfold fixedDepth chainDepth
    rw [len]
    dsimp only
    rw [W,if_pos le_rfl,t]
    exact congrArg some dp
  have val : value fixedOps d.rows=value fixedOps c.rows+fixedOps.kappa r y := by
    unfold value
    rw [len,W]
    change valueAt fixedOps d.rows (c.rows.length+1) 1=_
    rw [valueAt]
    have L : rowAt d.rows c.rows.length=rowAt c.rows c.rows.length := rowAt_append [[y]]
      (List.length_pos_iff.2 c.nonempty) le_rfl |> (D.symm ▸ ·)
    rw [L,show indexValue fixedOps d.rows i 1=fixedOps.kappa r y by
      unfold indexValue evalArgument; rw [if_pos rfl,v]]
    congr 1
    rw [D]
    exact valueAt_append_rows fixedOps c.nonempty [[y]] le_rfl _
  exact ⟨_,dd,by rw [val,add_assoc]; rfl⟩

theorem maximal_kappa_value_depth (c d : IndexChain) (G : GuardedRegular c) (nz : c.rows≠[[0]])
    (T : Tracking d) {y : O} (N : indexOf c=some (.kappa y)) (D : ec c=some d.rows) :
    ∃ dd : O, fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd =
        value fixedOps c.rows+(trackingPair (ers d.rows (c.rows.length+1) 1) y).total := by
  have E : ec c=some (c.rows++[[y]]) := by rw [ec,N]; rfl
  exact appended_kappa_value_depth c d (guarded_step_closure c d G nz D) T
    (kappa_positive_countable c G nz N).1 (Option.some.inj (D.symm.trans E))

#print axioms selected_head_pair_below
#print axioms appended_kappa_value_depth
#print axioms maximal_kappa_value_depth
end
end LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
