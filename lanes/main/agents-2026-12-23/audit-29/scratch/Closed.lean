import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpMin

/-!
# Check for audit 29, part B: every tuple is part of a copy of a closed pattern

`exists_full`: for points x 0, …, x (n-1) there is a longer finite tuple y that contains them, such that for every finite list M of facts
about y some closed pattern Q decides all facts of M and has the copy y. So a pattern with a copy x is contained, after renaming of the
points, in a closed pattern with a copy that extends x. The closed pattern depends on x.
-/

namespace LogicUnity.CrossRepo.MainMeasExp.Audit29
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u v

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

theorem exists_full (x : Fin n → (plus r h).Iter I) : ∃ (m : ℕ) (y : Fin m → (plus r h).Iter I) (j : Fin n → Fin m),
    (∀ i, y (j i) = x i) ∧ ∀ M : List (Fx m), ∃ Q : List (Fx m × Bool), Full Q ∧ Cop r h Q y ∧ ∀ f ∈ M, ∃ c, (f, c) ∈ Q := by
  classical
  choose L eL using fun i => all_named r h (x i)
  -- 0, the single terms and the end pieces of the names
  let S : Finset ((plus r h).Iter I) := insert (pt r h []) (Finset.univ.biUnion fun i =>
    ((L i).tails.map (pt r h)).toFinset ∪ ((L i).map fun t => pt r h [t]).toFinset)
  have S0 : pt r h [] ∈ S := Finset.mem_insert_self _ _
  have Ss (i) (l : Tm I) (k : l <:+ L i) : pt r h l ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem ((List.mem_tails _ _).mpr k)))⟩)
  have St (i) (t) (k : t ∈ L i) : pt r h [t] ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, k, rfl⟩))⟩)
  have Sc {p} (hp : p ∈ S) : p = pt r h [] ∨ ∃ i, (∃ l, l <:+ L i ∧ p = pt r h l) ∨ ∃ t ∈ L i, p = pt r h [t] := by
    rcases Finset.mem_insert.mp hp with e | e
    · exact .inl e
    · obtain ⟨i, -, e⟩ := Finset.mem_biUnion.mp e
      refine .inr ⟨i, ?_⟩
      rcases Finset.mem_union.mp e with e | e
      · obtain ⟨l, h1, h2⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
        exact .inl ⟨l, (List.mem_tails _ _).mp h1, h2.symm⟩
      · obtain ⟨t, h1, h2⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
        exact .inr ⟨t, h1, h2.symm⟩
  let q := S.equivFin
  let y : Fin S.card → (plus r h).Iter I := fun a => (q.symm a).1
  have yq (p) (hp : p ∈ S) : y (q ⟨p, hp⟩) = p := by simp [y]
  have xS (i) : x i ∈ S := eL i ▸ Ss i _ List.suffix_rfl
  refine ⟨S.card, y, fun i => q ⟨x i, xS i⟩, fun i => yq _ _, fun M => ?_⟩
  let F := Fin S.card
  let all : List (Fx S.card) := (List.finRange S.card).flatMap fun a => .ind a :: (List.finRange S.card).flatMap fun b =>
    .base (.lt a b) :: (List.finRange S.card).map fun c => .base (.sum a b c)
  let Q : List (Fx S.card × Bool) := (all ++ M).map fun f => (f, decide (fholds r h y f))
  have inQ {f} (hf : f ∈ all ++ M) : (f, decide (fholds r h y f)) ∈ Q := List.mem_map.mpr ⟨f, hf, rfl⟩
  have a1 (a) : Fx.ind a ∈ all := List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_cons_self⟩
  have a2 (a b) : Fx.base (.lt a b) ∈ all := List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨b, List.mem_finRange _, List.mem_cons_self⟩)⟩
  have a3 (a b c) : Fx.base (.sum a b c) ∈ all := List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨b, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)⟩)⟩
  have tr {f} (hf : f ∈ all) (t : fholds r h y f) : (f, true) ∈ Q := by
    have := inQ (List.mem_append_left M hf)
    rwa [decide_eq_true t] at this
  have bi (t : Nm I) (hp : pt r h [t] ∈ S) : Built Q (q ⟨_, hp⟩) :=
    .ind _ (tr (a1 _) (by change Ind r h (y _); rw [yq]; exact ind_pt r h t))
  have b0 : Built Q (q ⟨_, S0⟩) := .zero _ (tr (a3 _ _ _) (by
    change iadd r h (y _) (y _) = y _; rw [yq, iadd_pt]; rfl))
  have bs (i) : ∀ l : Tm I, l <:+ L i → ∀ hp : pt r h l ∈ S, Built Q (q ⟨_, hp⟩) := by
    intro l
    induction l with
    | nil => intro _ _; exact b0
    | cons t l ih =>
      intro k hp
      have k' : l <:+ L i := (List.suffix_cons t l).trans k
      have ht := St i t (k.subset List.mem_cons_self)
      refine .sum (q ⟨_, ht⟩) (q ⟨_, Ss i l k'⟩) _ (tr (a3 _ _ _) ?_) (bi t ht) (ih k' _)
      change iadd r h (y _) (y _) = y _
      rw [yq, yq, yq, iadd_pt]; rfl
  refine ⟨Q, ⟨fun a => ?_, fun a b _ _ => ⟨_, inQ (List.mem_append_left M (a2 a b))⟩⟩, ?_, fun f hf => ⟨_, inQ (List.mem_append_right _ hf)⟩⟩
  · obtain ⟨⟨p, hp⟩, rfl⟩ := q.surjective a
    rcases Sc hp with rfl | ⟨i, ⟨l, k, rfl⟩ | ⟨t, k, rfl⟩⟩
    exacts [b0, bs i l k hp, bi t hp]
  · intro f hf
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf
    exact decide_eq_true_iff.symm

end LogicUnity.CrossRepo.MainMeasExp.Audit29

#print axioms LogicUnity.CrossRepo.MainMeasExp.Audit29.exists_full
