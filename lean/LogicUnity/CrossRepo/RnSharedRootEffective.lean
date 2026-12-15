import LogicUnity.CrossRepo.RnSharedRootBoundary
import LogicUnity.CrossRepo.RnCompositionalRange

/-!
# Effective comparison and the exact repaired three-family value quotient

The input is a finite `RnSharedRootBoundary.Key`. The comparator is executable
and uses natural-number comparison only. Its output compares the actual original
unmarked code values. This file does not construct a decoder for arbitrary
natural-number codes.

The entire represented value image, including every positive finite iteration,
has order type omega squared times two plus omega.
-/

namespace LogicUnity.CrossRepo.RnSharedRootEffective

open OriginalProblems.Patterns Ordinal
open Proofs.N61
open LogicUnity.CrossRepo.RnSharedRootBoundary (Key code rank value)

/-- A finite lexicographic relation, with three successive families. -/
def keyLt : Key → Key → Prop
  | .serial k n, .serial l m => k < l ∨ k = l ∧ n < m
  | .rooted k n, .rooted l m => k < l ∨ k = l ∧ n < m
  | .iteration j, .iteration i => j < i
  | .serial _ _, .rooted _ _ => True
  | .serial _ _, .iteration _ => True
  | .rooted _ _, .iteration _ => True
  | _, _ => False

instance keyLtDecidable : DecidableRel keyLt := by
  intro p q
  cases p <;> cases q <;> unfold keyLt <;> infer_instance

def ltB (p q : Key) : Bool := decide (keyLt p q)

def leB (p q : Key) : Bool := decide (¬ keyLt q p)

def eqB (p q : Key) : Bool := decide (p = q)

/-- A total finite comparison procedure; no ordinal evaluation occurs. -/
def compare (p q : Key) : Ordering :=
  if keyLt p q then .lt else if keyLt q p then .gt else .eq

theorem keyLt_iff_value_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : keyLt p q ↔ value p < value q := by
  cases p with
  | serial k n => cases q with
    | serial l m =>
      change (k < l ∨ k = l ∧ n < m) ↔
        RnCompositionalCode.value (k+1) n < RnCompositionalCode.value (l+1) m
      rw [RnCompositionalComparison.value_lt_iff hR (by omega) (by omega)]
      omega
    | rooted l m =>
      exact iff_of_true trivial (RnSharedRootBoundary.serial_value_lt_rooted hR k n l m)
    | iteration j =>
      exact iff_of_true trivial (RnSharedRootBoundary.serial_value_lt_iteration hR k n j)
  | rooted k n => cases q with
    | serial l m =>
      exact iff_of_false id
        (not_lt_of_ge (RnSharedRootBoundary.serial_value_lt_rooted hR l m k n).le)
    | rooted l m =>
      change (k < l ∨ k = l ∧ n < m) ↔
        RnSharedRootCode.value (k+2) n < RnSharedRootCode.value (l+2) m
      rw [RnSharedRootComparison.value_lt_iff hR (by omega) (by omega)]
      omega
    | iteration j =>
      exact iff_of_true trivial (RnSharedRootBoundary.rooted_value_lt_iteration hR k n j)
  | iteration j => cases q with
    | serial k n =>
      exact iff_of_false id
        (not_lt_of_ge (RnSharedRootBoundary.serial_value_lt_iteration hR k n j).le)
    | rooted k n =>
      exact iff_of_false id
        (not_lt_of_ge (RnSharedRootBoundary.rooted_value_lt_iteration hR k n j).le)
    | iteration i =>
      change j < i ↔ RnLimitRowCode.value (j+1) < RnLimitRowCode.value (i+1)
      rw [(RnLimitRowCode.value_strictMono hR).lt_iff_lt]
      omega

theorem keyLt_or_eq_or_gt (p q : Key) : keyLt p q ∨ p = q ∨ keyLt q p := by
  cases p <;> cases q <;> simp only [keyLt] <;> simp_all <;> omega

theorem keyLt_irrefl (p : Key) : ¬ keyLt p p := by
  cases p <;> simp [keyLt]

theorem keyLt_asymm {p q : Key} (h : keyLt p q) : ¬ keyLt q p := by
  cases p <;> cases q <;> simp_all [keyLt] <;> omega

theorem value_injective {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    Function.Injective value := by
  intro p q he
  rcases keyLt_or_eq_or_gt p q with h | h | h
  · exact False.elim (((keyLt_iff_value_lt hR p q).1 h).ne he)
  · exact h
  · exact False.elim (((keyLt_iff_value_lt hR q p).1 h).ne he.symm)

theorem code_injective {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    Function.Injective code := by
  intro p q he
  apply value_injective hR
  exact congrArg (canonicalValue 2) he

theorem ltB_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    ltB p q = true ↔ canonicalValue 2 (code p) < canonicalValue 2 (code q) := by
  rw [ltB, decide_eq_true_eq]
  exact keyLt_iff_value_lt hR p q

theorem leB_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    leB p q = true ↔ canonicalValue 2 (code p) ≤ canonicalValue 2 (code q) := by
  rw [leB, decide_eq_true_eq, keyLt_iff_value_lt hR]
  exact not_lt

theorem eqB_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    eqB p q = true ↔ canonicalValue 2 (code p) = canonicalValue 2 (code q) := by
  rw [eqB, decide_eq_true_eq]
  constructor
  · intro h
    exact congrArg (canonicalValue 2 ∘ code) h
  · intro h
    apply value_injective hR
    exact h

theorem compare_eq_lt_iff (p q : Key) : compare p q = .lt ↔ keyLt p q := by
  unfold compare
  split_ifs <;> simp_all

theorem compare_eq_gt_iff (p q : Key) : compare p q = .gt ↔ keyLt q p := by
  unfold compare
  split_ifs <;> simp_all [keyLt_asymm]

theorem compare_eq_eq_iff (p q : Key) : compare p q = .eq ↔ p = q := by
  unfold compare
  split_ifs with hpq hqp
  · constructor
    · intro h
      cases h
    · intro he
      subst q
      exact False.elim (keyLt_irrefl p hpq)
  · constructor
    · intro h
      cases h
    · intro he
      subst q
      exact False.elim (keyLt_irrefl p hqp)
  · constructor
    · intro _
      rcases keyLt_or_eq_or_gt p q with h | h | h
      · exact False.elim (hpq h)
      · exact h
      · exact False.elim (hqp h)
    · intro _
      rfl

theorem compare_lt_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    compare p q = .lt ↔ canonicalValue 2 (code p) < canonicalValue 2 (code q) := by
  rw [compare_eq_lt_iff]
  exact keyLt_iff_value_lt hR p q

theorem compare_gt_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    compare p q = .gt ↔ canonicalValue 2 (code q) < canonicalValue 2 (code p) := by
  rw [compare_eq_gt_iff]
  exact keyLt_iff_value_lt hR q p

theorem compare_eq_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    compare p q = .eq ↔ canonicalValue 2 (code p) = canonicalValue 2 (code q) := by
  rw [compare_eq_eq_iff]
  constructor
  · intro h
    exact congrArg (canonicalValue 2 ∘ code) h
  · intro h
    apply value_injective hR
    exact h

theorem source_lt_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p q : Key) :
    ltB p q = true ↔ LogicUnity.TrackA.U.t (RnSharedRootBoundary.source p) <
      LogicUnity.TrackA.U.t (RnSharedRootBoundary.source q) := by
  rw [ltB_spec hR, ← RnSharedRootBoundary.source_code_lt_iff hR]

/-- The first two complete blocks, before finite positive iteration. -/
noncomputable def midpoint : Ord := (ω : Ord) * ω + (ω : Ord) * ω

noncomputable def endpoint : Ord := midpoint + ω

noncomputable def position : Key → Ord
  | .serial k n => RnCompositionalRange.position (k,n)
  | .rooted k n => (ω : Ord) * ω + RnCompositionalRange.position (k,n)
  | .iteration j => midpoint + (j : Ord)

theorem endpoint_eq : endpoint = ((ω : Ord) * ω) * 2 + ω := by
  have htwo : (2 : Ord) = (1 : Ord) + 1 := by norm_cast
  rw [endpoint, midpoint, htwo, mul_add_one, mul_one]

theorem serial_position_lt_rooted (k n l m : ℕ) :
    position (.serial k n) < position (.rooted l m) :=
  (RnCompositionalRange.position_lt_omega_sq (k,n)).trans_le le_self_add

theorem rooted_position_lt_iteration (k n j : ℕ) :
    position (.rooted k n) < position (.iteration j) := by
  have h : position (.rooted k n) < midpoint :=
    (add_lt_add_iff_left _).2 (RnCompositionalRange.position_lt_omega_sq (k,n))
  exact h.trans_le le_self_add

theorem serial_position_lt_iteration (k n j : ℕ) :
    position (.serial k n) < position (.iteration j) :=
  (serial_position_lt_rooted k n 0 0).trans (rooted_position_lt_iteration 0 0 j)

theorem position_lt_iff (p q : Key) : position p < position q ↔ keyLt p q := by
  cases p with
  | serial k n => cases q with
    | serial l m => exact RnCompositionalRange.position_lt_iff (k,n) (l,m)
    | rooted l m => exact iff_of_true (serial_position_lt_rooted k n l m) trivial
    | iteration j => exact iff_of_true (serial_position_lt_iteration k n j) trivial
  | rooted k n => cases q with
    | serial l m =>
      exact iff_of_false (not_lt_of_ge (serial_position_lt_rooted l m k n).le) id
    | rooted l m =>
      change (ω : Ord)*ω + RnCompositionalRange.position (k,n) <
        (ω : Ord)*ω + RnCompositionalRange.position (l,m) ↔
          k < l ∨ k = l ∧ n < m
      rw [add_lt_add_iff_left, RnCompositionalRange.position_lt_iff]
    | iteration j => exact iff_of_true (rooted_position_lt_iteration k n j) trivial
  | iteration j => cases q with
    | serial k n =>
      exact iff_of_false (not_lt_of_ge (serial_position_lt_iteration k n j).le) id
    | rooted k n =>
      exact iff_of_false (not_lt_of_ge (rooted_position_lt_iteration k n j).le) id
    | iteration i =>
      change midpoint + (j : Ord) < midpoint + (i : Ord) ↔ j < i
      rw [add_lt_add_iff_left]
      exact_mod_cast (Iff.rfl : j < i ↔ j < i)

theorem value_position_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : value p < value q ↔ position p < position q :=
  (keyLt_iff_value_lt hR p q).symm.trans (position_lt_iff p q).symm

theorem position_lt_endpoint (p : Key) : position p < endpoint := by
  cases p with
  | serial k n =>
    apply (serial_position_lt_iteration k n 0).trans_le
    simpa only [position, Nat.cast_zero, add_zero, endpoint] using
      (le_self_add : midpoint ≤ midpoint + ω)
  | rooted k n =>
    apply (rooted_position_lt_iteration k n 0).trans_le
    simpa only [position, Nat.cast_zero, add_zero, endpoint] using
      (le_self_add : midpoint ≤ midpoint + ω)
  | iteration j => exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 j)

theorem position_surjective {α : Ord} (hα : α < endpoint) :
    ∃ p : Key, position p = α := by
  rcases lt_or_ge α midpoint with hfirst | hlast
  · rcases lt_or_ge α ((ω : Ord) * ω) with hsmall | hlarge
    · obtain ⟨⟨k,n⟩, hp⟩ := RnCompositionalRange.position_surjective hsmall
      exact ⟨.serial k n, hp⟩
    · have he : (ω : Ord) * ω + (α - (ω : Ord) * ω) = α :=
        Ordinal.add_sub_cancel_of_le hlarge
      have hr : α - (ω : Ord) * ω < (ω : Ord) * ω := by
        apply (add_lt_add_iff_left ((ω : Ord) * ω)).1
        rw [he]
        exact hfirst
      obtain ⟨⟨k,n⟩, hp⟩ := RnCompositionalRange.position_surjective hr
      refine ⟨.rooted k n, ?_⟩
      change (ω : Ord) * ω + RnCompositionalRange.position (k,n) = α
      rw [hp, he]
  · have he : midpoint + (α - midpoint) = α := Ordinal.add_sub_cancel_of_le hlast
    have hr : α - midpoint < ω := by
      apply (add_lt_add_iff_left midpoint).1
      rw [he]
      exact hα
    obtain ⟨j, hj⟩ := lt_omega0.1 hr
    refine ⟨.iteration j, ?_⟩
    change midpoint + (j : Ord) = α
    rw [← hj, he]

/-- The complete represented range, without selecting a natural-code decoder. -/
def ValueRange : Set Ord := Set.range value

noncomputable def rangeKey (x : ValueRange) : Key := Classical.choose x.property

theorem rangeKey_spec (x : ValueRange) : value (rangeKey x) = x.val :=
  Classical.choose_spec x.property

theorem rangeKey_unique {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (x : ValueRange) (p : Key) (hp : value p = x.val) : rangeKey x = p :=
  value_injective hR ((rangeKey_spec x).trans hp.symm)

/-- Surjectivity includes every position in both square blocks and the final omega. -/
noncomputable def valueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : ValueRange ≃o Set.Iio endpoint := by
  let f : ValueRange → Set.Iio endpoint :=
    fun x => ⟨position (rangeKey x), position_lt_endpoint _⟩
  have hm : StrictMono f := by
    intro x y hxy
    change position (rangeKey x) < position (rangeKey y)
    apply (value_position_lt_iff hR _ _).1
    change x.val < y.val at hxy
    simpa only [rangeKey_spec] using hxy
  have hs : Function.Surjective f := by
    intro α
    obtain ⟨p, hp⟩ := position_surjective α.property
    let x : ValueRange := ⟨value p, p, rfl⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change position (rangeKey x) = α.val
    rw [rangeKey_unique hR x p rfl]
    exact hp
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hs⟩
          map_rel_iff' := fun {x y} => hm.le_iff_le }

/-- A set-theoretic encoder image; no decidable admission is asserted. -/
def CodeImage : Set ℕ := Set.range code

theorem codeImage_pattern {c : ℕ} (hc : c ∈ CodeImage) : pattern 2 c := by
  obtain ⟨p,rfl⟩ := hc
  exact RnSharedRootBoundary.code_pattern p

theorem image_value_range :
    canonicalValue 2 '' {c | pattern 2 c ∧ c ∈ CodeImage} = ValueRange := by
  ext α
  constructor
  · rintro ⟨c, ⟨_, p, rfl⟩, rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨code p, ⟨RnSharedRootBoundary.code_pattern p, p, rfl⟩, rfl⟩

/-- Exact order type of the complete original-code value image. -/
noncomputable def imageValueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    (canonicalValue 2 '' {c | pattern 2 c ∧ c ∈ CodeImage}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2 + ω) := by
  rw [image_value_range, ← endpoint_eq]
  exact valueOrderIso hR

end LogicUnity.CrossRepo.RnSharedRootEffective
