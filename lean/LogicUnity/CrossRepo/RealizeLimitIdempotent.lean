import LogicUnity.CrossRepo.RealizeLimitJumps

/-!
# The complete chain of idempotents

The composition idempotents are the identity and the negative dyadic
addresses. They commute, compose by minimum and form a subalgebra
under application. No unbounded period hypothesis is used.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Proofs.III25 LaverFBridge AppDyadicCritical

theorem coherent_lifts (f : ℕ → ℕ) (z : f 0 = 1)
    (s : ∀ n, f (n+1) = f n ∨ f (n+1) = f n + 2^n) : Coherent f := by
  have r (n) : 0 < f n ∧ f n ≤ 2^n := by
    induction n with
    | zero => simp [z]
    | succ n ih => rw [pow_succ];have := s n;omega
  intro n
  let x := word (shiftWord (f n - 1))
  refine ⟨_,show ∀ i ≤ n, x.val i = f i from ?_⟩
  intro i b
  induction b using Nat.decreasingInduction with
  | self => exact numeral_at (r _).1 (r _).2
  | of_succ i l ih =>
    have := s i
    have := lifts x i
    have := r i
    have := range x i
    omega

/-- Address of the additive inverse of 2^k, with positive residues. -/
def edge (k : ℕ) : Point := ⟨fun n => if n ≤ k then 2^n else 2^n - 2^k, by
  apply coherent_lifts
  · simp
  intro n
  simp only [pow_succ]
  by_cases a : n < k
  · simp [a.le,show n+1 ≤ k from a,mul_two]
  rcases (le_of_not_gt a).eq_or_lt with e|l
  · subst k
    simp
    omega
  · have d := Nat.pow_lt_pow_right (by decide : 1 < 2) l
    simp only [if_neg l.not_ge,if_neg (show ¬ n+1 ≤ k by omega)]
    omega⟩

theorem edge_late {k n : ℕ} (l : k < n) : (edge k).val n + 2^k = 2^n := by
  change (if n ≤ k then _ else _) + _ = _
  rw [if_neg l.not_ge,Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) l.le)]

theorem edge_at (k : ℕ) : At (edge k) k := by
  intro n
  rcases le_or_gt n k with l|l
  · exact iff_of_true (by simp [edge,l]) l
  · have := edge_late l
    have := Nat.two_pow_pos k
    omega

theorem edge_inj {k l : ℕ} : edge k = edge l ↔ k = l :=
  ⟨fun e => (edge_at k).unique (e.symm ▸ edge_at l),congrArg _⟩

theorem width_edge (k n : ℕ) : width (edge k) n = min n k := by
  rcases le_or_gt n k with l|l
  · rw [min_eq_left l]
    exact (width_full _ _).mpr ((edge_at k n).mpr l)
  · rw [min_eq_right l.le]
    exact ((edge_at k).last l).mpr (edge_late l)

theorem idem_edge (k : ℕ) : Idem (edge k) :=
  (edge_at k).idem_index.mpr (width_edge k)

theorem idempotents (x : Point) : Idem x ↔ x = top ∨ ∃ k, x = edge k := by
  constructor
  · intro i
    by_cases e : x = top
    · exact .inl e
    obtain ⟨k,h⟩ := at_of_ne e
    exact .inr ⟨k,finite_unique h (edge_at _) i (idem_edge _)⟩
  · rintro (rfl|⟨k,rfl⟩)
    · exact comp_top _
    · exact idem_edge _

theorem edge_comp (k l : ℕ) : comp (edge k) (edge l) = edge (min k l) := by
  have t := (edge_at k).comp (edge_at l)
  refine finite_unique t (edge_at _) (t.idem_index.mpr ?_) (idem_edge _)
  intro n
  rw [width_comp,width_edge,width_edge,min_assoc]

theorem edge_app (k l : ℕ) :
    app (edge k) (edge l) = if k ≤ l then top else edge l := by
  have e (n) := (edge_at l).app_top (edge k) n
  simp only [width_edge] at e
  split
  · rename_i h
    exact ext _ _ fun n => (e n).mpr ((min_le_right _ _).trans h)
  · rename_i h
    have a : At (app (edge k) (edge l)) l := by
      intro n
      rw [e,min_le_iff]
      simp only [h,or_false]
    exact finite_unique a (edge_at _) (idem_app _ _ (idem_edge l)) (idem_edge _)

theorem edge_apply_late {k n : ℕ} (x : Point) (l : k < n) :
    (app (edge k) x).val n = (edge k).val n + x.val k := by
  have h := edge_late l
  have p := hit (edge k) n
  rw [width_edge,min_eq_right l.le] at p
  have a : (edge k).val n < 2^n := by have := Nat.two_pow_pos k;omega
  have d : 2^n - (edge k).val n = 2^k := by omega
  rw [translate,width_edge,min_eq_right l.le]
  exact max_row_linear (range _ _).1 a (by rw [d];exact p) (range _ _).1
    (by rw [d];exact (range _ _).2)

theorem edge_apply_early {k n : ℕ} (x : Point) (l : n ≤ k) :
    (app (edge k) x).val n = x.val n := by
  rw [app_at,(edge_at k n).mpr l,(value_source _).top (range _ _).1 (range _ _).2]

theorem edge_test (x y : Point) (k : ℕ) : app (edge k) x = app (edge k) y ↔ x.val k = y.val k := by
  constructor
  · intro h
    rw [←edge_apply_early x (le_refl k),←edge_apply_early y (le_refl k),h]
  · intro h
    apply ext
    intro n
    rw [app_eq_iff,width_edge]
    exact earlier x y (min_le_right _ _) h

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.idempotents
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.edge_comp
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.edge_app
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.edge_apply_late
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.edge_test
