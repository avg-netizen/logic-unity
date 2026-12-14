import LogicUnity.CrossRepo.RawTransientClosure

/-! At a limit call only large indices matter. The child at a smaller
index is a prefix of the child at a larger one, and a proper prefix of
a ranked complete pattern is one of its strict raw descendants. So a
valid complete limit pattern is ranked as soon as its children are
ranked for an unbounded set of indices, and an unranked one has
unranked children at every sufficiently large index. -/
namespace LogicUnity.CrossRepo.RawLimitCofinal

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.RawStableFrontier RawStablePrefixAccess RawTransientClosure

theorem copies_prefix (a : ℕ) (B : Pat) {k k' : ℕ} (le : k≤ k') :
    copies a B k<+:copies a B k' := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append ..)

/-- The literal children are nested before any rank assumptions. -/
theorem children_nested {P Q Q' : Pat} (v : Valid P) (lim : Raw.case P=.limit)
    {j j' : ℕ} (le : j≤ j') (e : rawStep P j=some Q) (e' : rawStep P j'=some Q') :
    Q <+: Q' := by
  obtain ⟨Y,a,rfl,a3,aY⟩ := limit_node v lim
  have run := node_step v a3 aY j
  have run' := node_step v a3 aY j'
  rw [e] at run
  rw [e'] at run'
  obtain rfl := Option.some.inj run
  obtain rfl := Option.some.inj run'
  exact (List.prefix_append_right_inj _).mpr
    (copies_prefix a _ (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The child at a smaller index is ranked when the child at a larger one is. -/
theorem child_mono {P Q Q' : Pat} (v : Valid P) (s : Stable P) (lim : Raw.case P=.limit)
    {j j' : ℕ} (le : j≤ j') (e : rawStep P j=some Q) (e' : rawStep P j'=some Q')
    (r : Ranked Q') : Ranked Q := by
  have pre := children_nested v lim le e e'
  have vQ' := raw_call_valid v e'
  have sQ' := raw_stable v s ⟨j',e'⟩
  have vQ := raw_call_valid v e
  rcases Nat.eq_or_lt_of_le pre.length_le with same|short
  · exact (pre.eq_of_length same) ▸ r
  · have strict := complete_proper_prefix_strict vQ' sQ' r (k:=_) vQ.base_len short
    rw [List.prefix_iff_eq_take.mp pre] at vQ ⊢
    apply (ranked_iff_acc vQ).mpr
    exact acc_transGen_iff.mp
      ((acc_transGen_iff.mpr ((ranked_iff_acc vQ').mp r)).inv strict)

/-- Ranked children at an unbounded set of indices suffice at a limit. -/
theorem limit_cofinal {P : Pat} (v : Valid P) (s : Stable P) (lim : Raw.case P=.limit)
    (I : ℕ→Prop) (cof : ∀ b,∃ j,I j ∧ b≤ j)
    (h : ∀ j,I j→∀ Q,rawStep P j=some Q→Ranked Q) : Ranked P := by
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨j,e⟩
  obtain ⟨j',ij,le⟩ := cof j
  obtain ⟨Y,a,eq,a3,aY⟩ := limit_node v lim
  have e' : rawStep P j'=some _ := eq ▸ node_step (eq ▸ v) a3 aY j'
  exact (ranked_iff_acc (raw_call_valid v e)).mp
    (child_mono v s lim le e e' (h j' ij _ e'))

/-- An unranked limit pattern has unranked children at all large indices. -/
theorem unranked_tail {P : Pat} (v : Valid P) (s : Stable P) (lim : Raw.case P=.limit)
    (bad : ¬ Ranked P) : ∃ b,∀ j,b≤ j→∀ Q,rawStep P j=some Q→¬ Ranked Q := by
  by_contra none
  push Not at none
  refine bad (limit_cofinal v s lim (fun j=>∀ Q,rawStep P j=some Q→Ranked Q) ?_
    (fun j ij Q e=>ij Q e))
  intro b
  obtain ⟨j,le,Q,e,r⟩ := none b
  refine ⟨j,?_,le⟩
  intro Q' e'
  rw [e] at e'
  exact Option.some.inj e' ▸ r

end LogicUnity.CrossRepo.RawLimitCofinal

#print axioms LogicUnity.CrossRepo.RawLimitCofinal.limit_cofinal
#print axioms LogicUnity.CrossRepo.RawLimitCofinal.unranked_tail
