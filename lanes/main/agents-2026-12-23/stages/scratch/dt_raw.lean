section
open DoubleTreeLoggedAntichain DotDoubleTreeLiveParent

/-- The same failure in the class of the two positive theorems, so the condition on copied pins cannot
be dropped there for two or more levels. -/
theorem doubletree_same_class (k : ℕ) (hk : 2 ≤ k) :
    ¬ WellQuasiOrdered (fun P Q : DoubleTreeLoggedSync.LoggedFull k =>
      Synchronized P.toFull Q.toFull) := by
  intro h
  obtain ⟨i, j, l, c⟩ := h (fun n =>
    { toFull := (antiLogged k hk n).toFull, anchor := 3, steps := n+4,
      initTape := (antiLogged k hk n).initTape, logged := (antiLogged k hk n).logged,
      init_ge_two := by show 2 ≤ 3; omega
      anchor_pos := by omega
      anchor_le := by show 3 ≤ 3; omega
      exact_M := rfl })
  exact Nat.ne_of_lt l (antiLogged_synchronized_eq k hk c)

end

