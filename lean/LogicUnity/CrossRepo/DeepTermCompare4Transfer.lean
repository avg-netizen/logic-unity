import LogicUnity.CrossRepo.DeepTermCompare4
import LogicUnity.CrossRepo.DeepTermCompare3Cofinal

/-! # Transfer at S: ranked copy-head patterns give a well-founded notation for S

`acc_code_of_acc_rows_sem`: for **every** DeepItems root `x` (no fragment), if the literal
call tree of `x.rows` is well-founded, then the executable code order `CodeLT3` of
`FiniteArityVeblenCode` is well-founded below the value of `x`. Cofinality is semantic:
a move keeps the value (`Move.agree`), a leaf call loses one, and limit calls approach
the value (`Lim.converges`); no normal form of `y` is computed.

`wo_S_of_bare_ranked`: if the patterns `(root (bareUnit d)).rows` (`d ∈ ℕ`) are ranked,
`CodeLT3` is well-founded on **all** normal-form codes, i.e. on the notation of order
type S (`FiniteArityVeblenSurj.orderIso`). The family is cofinal in S
(`DeepTermCompare4.sup_bareUnit`) and lies in the computable fragment `InF4`.

Caveat (as in A-R992, A-R1001): `less` is proved correct through ordinal values, and the
conclusion is provable directly. Here, unlike `DeepTermCompare3Cofinal.cofinal3`, the
cofinality step is not stated through computable normal forms of the called patterns:
`InF4` is not closed under the term calls (the leaf limit of a copy body produces runs of
markers whose depth-0 bodies need the threshold analysis of `DeepTermCompare3` over a
section base). So this transfer has no RCA₀ reading yet. -/
namespace LogicUnity.CrossRepo.DeepTermCompare4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (TermCall leaf_call move_call lim_call roots_plain root
  root_val)
open LogicUnity.CrossRepo.DeepTermCompare3 (CodeLT3)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less less_spec)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

theorem acc_of_le_val {a : Code} (ha : a.Good) {v : O}
    (P : ∀ b : Code, b.Good → cv b < v → Acc CodeLT3 b) (le : cv a ≤ v) : Acc CodeLT3 a := by
  refine .intro _ ?_
  rintro b ⟨hb, -, lt⟩
  exact P b hb (((less_spec hb ha).1 lt).trans_le le)

/-- **Semantic transfer, for every root.** -/
theorem acc_code_of_acc_rows_sem (x : Roots) (h : Acc (StepR rawStep) x.rows) :
    ∀ a : Code, a.Good → cv a < x.eval.val → Acc CodeLT3 a := by
  have H := h.transGen
  suffices ∀ p, Acc (Relation.TransGen (StepR rawStep)) p → ∀ x : Roots, x.rows = p →
      ∀ a : Code, a.Good → cv a < x.eval.val → Acc CodeLT3 a from this _ H x rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    intro x e a ha alt
    have IH : ∀ y : Roots, TermCall x y → ∀ b : Code, b.Good → cv b < y.eval.val → Acc CodeLT3 b :=
      fun y call => ih y.rows (e ▸ call) y rfl
    rcases Term.classify .nil x with rfl | ⟨i, rfl⟩ | ⟨u, hm⟩ | ⟨f, hl⟩
    · exact absurd alt (by simp [Term.eval])
    · rw [Term.node_leaf_val] at alt
      exact acc_of_le_val ha (IH i (leaf_call i)) (Order.lt_add_one_iff.mp alt)
    · rw [hm.agree.1 roots_plain] at alt
      exact acc_of_le_val ha (IH u (move_call hm)) alt.le
    · have conv := hl.converges.1 roots_plain
      rw [← conv.2] at alt
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp alt
      exact acc_of_le_val ha (IH (f (m+1)) (lim_call hl m)) hm.le

theorem le_root_val (i : Items) : i.eval.val ≤ (root i).eval.val := by
  rw [root_val]
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

/-- **WO of the notation for S from ranked copy-head patterns.** -/
theorem wo_S_of_bare_ranked (h : ∀ d, Acc (StepR rawStep) (root (bareUnit d)).rows)
    (a : Code) (ha : a.Good) : Acc CodeLT3 a := by
  have lt := LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_lt_svo a ha
  rw [← sup_bareUnit] at lt
  obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.mp lt
  exact acc_code_of_acc_rows_sem _ (h d) a ha (hd.trans_le (le_root_val _))

/-- The family is ranked (`Term.rank`), so the route closes unconditionally. -/
theorem wo_S (a : Code) (ha : a.Good) : Acc CodeLT3 a :=
  wo_S_of_bare_ranked (fun _ => raw_calls_accessible (Term.rank _)) a ha

theorem root_bare_inF4 (d : ℕ) : InF4 (root (bareUnit d)) = true := by
  have h := bareUnit_inF4 d
  simp only [InF4] at h ⊢
  simp [root, nf4]
  exact h

end LogicUnity.CrossRepo.DeepTermCompare4

#print axioms LogicUnity.CrossRepo.DeepTermCompare4.acc_code_of_acc_rows_sem
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.wo_S_of_bare_ranked
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.wo_S
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.root_bare_inF4
