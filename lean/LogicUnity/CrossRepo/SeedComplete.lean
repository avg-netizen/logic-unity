import LogicUnity.CrossRepo.SeedTables

/-! Every Boolean table is realized at its own composition depth. -/

namespace LogicUnity.CrossRepo.Seed

variable {n : ℕ}

private theorem neg_entry (e : Expr) (C : Cell n) :
    table n (.neg e) C = true ↔ ¬ table n e C = true := by
  simp only [table, Expr.check_iff, Expr.holds]

private theorem meet_entry (e f : Expr) (C : Cell n) :
    table n (.meet e f) C = true ↔ table n e C = true ∧ table n f C = true := by
  simp only [table, Expr.check_iff, Expr.holds]

-- Distinct observations have a distinguishing test. Negate it if necessary
-- to keep the first cell and reject the second.
private theorem separate {C D : Cell n} (hne : C ≠ D) :
    ∃ e : Expr, e.depth ≤ n ∧ table n e C = true ∧ ¬ table n e D = true := by
  by_contra none
  apply hne
  have rep (X : Cell n) :
      observe n (reprPair (2^n) X).1 (reprPair (2^n) X).2 = X :=
    color_repr (Nat.two_pow_pos _) X
  rw [← rep C, ← rep D]
  apply observe_eq_iff.mpr
  intro e he
  rw [← Expr.check_iff, ← Expr.check_iff]
  change table n e C = true ↔ table n e D = true
  constructor
  · intro hC
    by_contra hD
    exact none ⟨e, he, hC, hD⟩
  · intro hD
    by_contra hC
    exact none ⟨.neg e, he, (neg_entry e C).mpr hC, fun h => (neg_entry e D).mp h hD⟩

-- Combine one test per excluded cell, keeping every cell satisfying R.
private theorem exclude (R : Cell n → Prop) (S : Finset (Cell n))
    (tests : ∀ D ∈ S, ∃ e : Expr, e.depth ≤ n ∧
      (∀ C, R C → table n e C = true) ∧ ¬ table n e D = true) :
    ∃ e : Expr, e.depth ≤ n ∧ (∀ C, R C → table n e C = true) ∧
      ∀ D ∈ S, ¬ table n e D = true := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨.neg (.meet .eq (.neg .eq)), Nat.zero_le _, ?_, by simp⟩
    intro C _
    simp only [neg_entry, meet_entry, and_not_self, not_false_eq_true]
  | insert D S _ ih =>
    obtain ⟨e, he, keep, reject⟩ := tests D (Finset.mem_insert_self ..)
    obtain ⟨f, hf, keep', reject'⟩ :=
      ih (fun X h => tests X (Finset.mem_insert_of_mem h))
    refine ⟨.meet e f, max_le he hf,
      fun C h => (meet_entry e f C).mpr ⟨keep C h, keep' C h⟩, ?_⟩
    intro X hX hit
    obtain ⟨l, r⟩ := (meet_entry e f X).mp hit
    rcases Finset.mem_insert.mp hX with rfl | h
    · exact reject l
    · exact reject' X h r

/-- Separate each false cell from all true cells, then intersect the tests. -/
theorem table_surjective (n : ℕ) (P : Table n) :
    ∃ e : Expr, e.depth ≤ n ∧ table n e = P := by
  let yes := Finset.univ.filter (fun C => P C = true)
  let no := Finset.univ.filter (fun C => ¬ P C = true)
  have tests (D : Cell n) (hD : D ∈ no) :
      ∃ e : Expr, e.depth ≤ n ∧ (∀ C, P C = true → table n e C = true) ∧
        ¬ table n e D = true := by
    have hd := (Finset.mem_filter.mp hD).2
    obtain ⟨e, he, keep, reject⟩ := exclude (fun X => X = D) yes (by
      intro C hC
      have hc := (Finset.mem_filter.mp hC).2
      obtain ⟨f, hf, l, r⟩ := separate (show D ≠ C from fun h => hd (h.symm ▸ hc))
      exact ⟨f, hf, fun X h => h.symm ▸ l, r⟩)
    exact ⟨.neg e, he, fun C h => (neg_entry e C).mpr
      (reject C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
      fun h => (neg_entry e D).mp h (keep D rfl)⟩
  obtain ⟨e, he, keep, reject⟩ := exclude (fun C => P C = true) no tests
  refine ⟨e, he, ?_⟩
  funext C
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, keep C⟩
  by_contra hc
  exact reject C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩) h

/-- Composition has the intended semantics on every pair of input tables. -/
theorem compose_lookup (n : ℕ) (P Q : Table n) (a b : ℕ) :
    compose n P Q (observe (n+1) a b) = true ↔
      ∃ z, P (observe n a z) = true ∧ Q (observe n z b) = true := by
  obtain ⟨e, he, rfl⟩ := table_surjective n P
  obtain ⟨f, hf, rfl⟩ := table_surjective n Q
  have h : (Expr.comp e f).depth ≤ n+1 := Nat.succ_le_succ (max_le he hf)
  rw [← table_comp he hf, lookup h, Expr.holds]
  simp only [lookup he, lookup hf]

end LogicUnity.CrossRepo.Seed
