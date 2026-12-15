import LogicUnity.CrossRepo.RnCompositionalComparison

/-!
# The complete value quotient of serial unit codes

Every positive unit count and every finite terminal tail is included. The
range is order-isomorphic to omega squared. This is a theorem about the
complete range of the specified encoder, not a numerical evaluation of its
ordinal coordinates or a claim about all valid order-two codes.
-/

namespace LogicUnity.CrossRepo.RnCompositionalRange

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCompositionalCode
open LogicUnity.CrossRepo.RnCompositionalComparison
open Proofs.N61

/-- The entire range, with a positive number of units. -/
def ValueRange : Set Ord := Set.range (fun p : ℕ × ℕ => value (p.1 + 1) p.2)

/-- A finite key has its ordinary omega-squared position. -/
noncomputable def position (p : ℕ × ℕ) : Ord := ω * (p.1 : Ord) + (p.2 : Ord)

private theorem position_lt_of_first_lt {p q : ℕ × ℕ} (hpq : p.1 < q.1) :
    position p < position q := by
  have hstep : ω * (p.1 : Ord) + (p.2 : Ord) < ω * ((p.1 + 1 : ℕ) : Ord) := by
    simp only [Nat.cast_add, Nat.cast_one, mul_add_one]
    exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 p.2)
  have hcount : ((p.1 + 1 : ℕ) : Ord) ≤ (q.1 : Ord) := by exact_mod_cast hpq
  exact hstep.trans_le ((mul_le_mul_right hcount ω).trans le_self_add)

theorem position_lt_iff (p q : ℕ × ℕ) :
    position p < position q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
  constructor
  · intro h
    rcases lt_trichotomy p.1 q.1 with hpq | heq | hqp
    · exact Or.inl hpq
    · right
      refine ⟨heq, ?_⟩
      have h' : (p.2 : Ord) < (q.2 : Ord) := by
        apply (add_lt_add_iff_left (ω * (q.1 : Ord))).1
        simpa only [position, heq] using h
      exact_mod_cast h'
    · exact False.elim (lt_asymm h (position_lt_of_first_lt hqp))
  · rintro (hpq | ⟨heq, htail⟩)
    · exact position_lt_of_first_lt hpq
    · simp only [position, heq, add_lt_add_iff_left]
      exact_mod_cast htail

theorem position_lt_omega_sq (p : ℕ × ℕ) : position p < (ω : Ord) * ω :=
  lt_mul_iff.2 ⟨p.1, natCast_lt_omega0 _, p.2, natCast_lt_omega0 _, rfl⟩

theorem position_surjective {α : Ord} (hα : α < ω * ω) :
    ∃ p : ℕ × ℕ, position p = α := by
  obtain ⟨q, hq, r, hr, he⟩ := lt_mul_iff.1 hα
  obtain ⟨k, rfl⟩ := lt_omega0.1 hq
  obtain ⟨n, rfl⟩ := lt_omega0.1 hr
  exact ⟨(k, n), he.symm⟩

/-- The finite ordinal position compares exactly like the original values. -/
theorem value_position_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : ℕ × ℕ) :
    value (p.1 + 1) p.2 < value (q.1 + 1) q.2 ↔ position p < position q := by
  rw [value_lt_iff hR (Nat.succ_pos _) (Nat.succ_pos _), position_lt_iff]
  omega

/-- Each member has a unique key; choosing it does not define the executable comparator. -/
noncomputable def rangeKey (x : ValueRange) : ℕ × ℕ := Classical.choose x.property

theorem rangeKey_spec (x : ValueRange) :
    value ((rangeKey x).1 + 1) (rangeKey x).2 = x.val :=
  Classical.choose_spec x.property

theorem rangeKey_unique {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (x : ValueRange) (p : ℕ × ℕ) (hp : value (p.1 + 1) p.2 = x.val) : rangeKey x = p := by
  have he := (value_eq_iff hR (Nat.succ_pos _) (Nat.succ_pos _) _ _).1
    ((rangeKey_spec x).trans hp.symm)
  apply Prod.ext
  · omega
  · exact he.2

/-- Exact order type of the complete range: every position below omega squared
is represented, and distinct keys have distinct original unmarked values. -/
noncomputable def serialValueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : ValueRange ≃o Set.Iio ((ω : Ord) * ω) := by
  let f : ValueRange → Set.Iio ((ω : Ord) * ω) :=
    fun x => ⟨position (rangeKey x), position_lt_omega_sq _⟩
  have hm : StrictMono f := by
    intro x y hxy
    change position (rangeKey x) < position (rangeKey y)
    apply (value_position_lt_iff hR _ _).1
    change x.val < y.val at hxy
    simpa only [rangeKey_spec] using hxy
  have hs : Function.Surjective f := by
    intro α
    obtain ⟨p, hp⟩ := position_surjective α.property
    let x : ValueRange := ⟨value (p.1 + 1) p.2, p, rfl⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change position (rangeKey x) = α.val
    rw [rangeKey_unique hR x p rfl]
    exact hp
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hs⟩
          map_rel_iff' := fun {x y} => hm.le_iff_le }

/-- The original-code domain consisting of all positive serial unit codes. -/
def SerialImage (c : ℕ) : Prop := ∃ k n, 0 < k ∧ c = serialCode k n

theorem serialImage_pattern {c : ℕ} (hc : SerialImage c) : pattern 2 c := by
  obtain ⟨k, n, hk, rfl⟩ := hc
  exact serialCode_pattern (by omega)

/-- Completeness in both directions, in the original finite-code interface. -/
theorem serialImage_value_range :
    canonicalValue 2 '' {c | pattern 2 c ∧ SerialImage c} = ValueRange := by
  ext α
  constructor
  · rintro ⟨c, ⟨_, k, n, hk, rfl⟩, rfl⟩
    refine ⟨(k - 1, n), ?_⟩
    have he : k - 1 + 1 = k := by omega
    change value (k - 1 + 1) n = value k n
    rw [he]
  · rintro ⟨p, rfl⟩
    refine ⟨serialCode (p.1 + 1) p.2, ⟨serialCode_pattern (by omega), ?_⟩, rfl⟩
    exact ⟨p.1 + 1, p.2, Nat.succ_pos _, rfl⟩

/-- The whole admitted original-code value quotient has exact type omega squared. -/
noncomputable def serialImageValueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    (canonicalValue 2 '' {c | pattern 2 c ∧ SerialImage c}) ≃o Set.Iio ((ω : Ord) * ω) := by
  rw [serialImage_value_range]
  exact serialValueOrderIso hR

end LogicUnity.CrossRepo.RnCompositionalRange

#print axioms LogicUnity.CrossRepo.RnCompositionalRange.position_surjective
#print axioms LogicUnity.CrossRepo.RnCompositionalRange.serialValueOrderIso
#print axioms LogicUnity.CrossRepo.RnCompositionalRange.serialImage_value_range
#print axioms LogicUnity.CrossRepo.RnCompositionalRange.serialImageValueOrderIso
