import LogicUnity.CrossRepo.DeepTermMixedStemClosure

/-! # A literal call entering the mixed-stem fragment

The copy move out of the published successor-tail witness lowers the last stem
from ω+1 to ω, behind an unchanged ω+1 marker. It preserves rank, leaves InS,
and is now read by nfM. The proof uses the actual syntax and a generic closure law.
-/
namespace LogicUnity.CrossRepo.DeepTermMixedStemCompare

open Ordinal Order
open LogicUnity.TrackA (Delta)
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root TermCall)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC InU)
open LogicUnity.CrossRepo.DeepTermCompare7
open LogicUnity.CrossRepo.DeepTermMixedStem
open LogicUnity.CrossRepo.DeepTermSuccessorStemCompare
open LogicUnity.CrossRepo.DeepCalibration (lit lit_zero deepStem_lit)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (plus power eval_zero)
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-- The inner head has positive limit stem ω, before the final bare copy raises it. -/
theorem inner_ch :
    ∃ g, (nfV (Term.copy .nil DeepTermCompare6.k1 : Body)).ch =
      some (g,0,.zero) ∧ g ≠ .zero := by
  obtain ⟨g,h | h⟩ := copy_ch (b := .nil) (k := DeepTermCompare6.k1) rfl rfl
  · exact ⟨g,h⟩
  · exfalso
    have := chain_val h (fun g hg => by
      change LogicUnity.CrossRepo.DeepStem.deepStem DeepTermCompare6.k1.eval.val Delta 0 g = _
      rw [← lit_zero,deepStem_lit _ _ hg,k1_val,zero_add,opow_one])
    rw [eval_zero,zero_add,Nat.cast_one] at this
    exact absurd this (ne_of_lt one_lt_omega0)

/-- The new syntax lies in the fragment by the copy-move closure theorem. -/
theorem mixed_inM : InM mixedCall = true := by
  obtain ⟨g,hg,h0⟩ := inner_ch
  have gg := ((nfV_spec (Term.copy .nil DeepTermCompare6.k1 : Body)).2.1 _ _ _ hg).1
  have g0 : stemC g 0 ≠ .zero := code_ne_zero (stemC_spec gg 0).1 (by
    rw [(stemC_spec gg 0).2,Nat.cast_zero,add_zero]
    exact val_ne_zero gg h0)
  have g1 : stemC g 1 ≠ .zero := code_ne_zero (stemC_spec gg 1).1 (by
    rw [(stemC_spec gg 1).2,Nat.cast_one]
    exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne')
  have hc : (nfV C₁).ch = some (g,1,.zero) := copy_nil_ch hg
  have hp := mst_first hc g1
  obtain ⟨L,A,hA⟩ := mst_mark_of_le hc g1 hp le_rfl
  exact copy_move_inM rfl hg g0 hA

theorem root_mixed_inM : InM (root mixedCall) = true := root_inM mixed_inM

/-- The old same-stem and successor-tail readers both reject this mixed forest. -/
theorem mixed_not_inS : InS mixedCall = false := by
  obtain ⟨g,hg,h0⟩ := inner_ch
  have hc : (nfV C₁).ch = some (g,1,.zero) := copy_nil_ch hg
  have hn : (nfV (Term.node (Term.copy .nil DeepTermCompare6.k1) .nil : Body)).ch =
      some (g,0,plus .zero (power .zero)) := by
    change (match (nfV (Term.copy .nil DeepTermCompare6.k1 : Body)).ch,
        some (.zero : TC) with
      | some (a,n,v),some x => some (a,n,plus v (power x))
      | _,_ => none) = _
    rw [hg]
  have mc1 : (nfV (Term.mark .nil C₁ : Forest)).mc =
      some (g,1,power .zero,1,.zero) := by simp [nfV,markMc,isNil,hc]
  have mc : (nfV (Term.mark (Term.mark .nil C₁)
      (Term.node (Term.copy .nil DeepTermCompare6.k1) .nil) : Forest)).mc = none := by
    change markMc false (nfV (Term.mark .nil C₁ : Forest)).mc
      (nfV (Term.node (Term.copy .nil DeepTermCompare6.k1) .nil : Body)).ch = none
    rw [mc1,hn]
    simp [markMc]
  have hu : InU mixedCall = false := by decide
  have hv : (nfV mixedCall).val = none := unit_val_none hu mc
  have hw : wst (Term.mark (Term.mark .nil C₁)
      (Term.node (Term.copy .nil DeepTermCompare6.k1) .nil) : Forest) = none := by
    rw [wst,hn]
    simp [wst,hc,isNil]
  have nw : nfW mixedCall = none := by
    change nfW (Term.unit .nil (.mark (.mark .nil C₁)
      (.node (.copy .nil DeepTermCompare6.k1) .nil))) = none
    rw [nfW,if_neg (by simpa [InV,mixedCall] using hv),hw]
  have iw : InW mixedCall = false := by simp [InW,nw]
  have ns : nfS mixedCall = none := by
    change InW (Term.unit .nil (.mark (.mark .nil C₁)
      (.node (.copy .nil DeepTermCompare6.k1) .nil))) = false at iw
    change nfS (Term.unit .nil (.mark (.mark .nil C₁)
      (.node (.copy .nil DeepTermCompare6.k1) .nil))) = none
    simp only [nfS,iw,Bool.false_eq_true,if_false]
    unfold readTail
    rw [hn]
    cases (nfV (Term.mark .nil C₁ : Forest)).mc <;> rfl
  exact congrArg Option.isSome ns

theorem nfS_node_none {i : Term z} {k : Term z.under} (h : nfS k = none) :
    nfS (Term.node i k) = none := by
  simp only [nfS]
  rw [h]
  cases nfS i <;> rfl

theorem root_mixed_not_inS : InS (root mixedCall) = false := by
  have h : nfS mixedCall = none := by simpa [InS] using mixed_not_inS
  simp only [InS,root]
  rw [nfS_node_none (nfS_node_none h)]
  rfl

/-- Strict extension occurs on an outgoing literal call of an old admitted root. -/
theorem mixed_strict_extension :
    ∃ t u : Roots, InS t = true ∧ TermCall t u ∧ InM u = true ∧ InS u = false :=
  ⟨root u₁,root mixedCall,root_u₁_inS,mixed_is_call,root_mixed_inM,root_mixed_not_inS⟩

/-- Copy moves preserve the ordinal read by the enclosing root. -/
theorem mixed_val_eq : (root mixedCall).eval.val = (root u₁).eval.val := by
  have hm : Term.Move .nil (root u₁) (root mixedCall) :=
    .node (.node (.unit (.mark .copy)))
  exact (hm.agree.1 (by simp [Term.Plain,LogicUnity.Lanes.AstraA3.Term.Plain])).symm

/-- The executable comparison also certifies equality across this new admitted move. -/
theorem mixed_cmp_eq : cmpM (root mixedCall) (root u₁) = .eq := by
  rw [cmpM_spec root_mixed_inM (inS_inM root_u₁_inS),mixed_val_eq]
  exact compare_eq_iff_eq.2 rfl

end LogicUnity.CrossRepo.DeepTermMixedStemCompare
