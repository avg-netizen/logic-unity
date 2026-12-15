import LogicUnity.CrossRepo.RnCrossBlockJump
import LogicUnity.CrossRepo.RnCompositionalRange

/-!
# Complete quotient of serial and interacting unit codes together

The serial image is one omega-squared block. Interacting codes with at least
two units form a second omega-squared block above every serial value.
The one-unit interacting code is already the corresponding serial code.
-/

namespace LogicUnity.CrossRepo.RnCrossBlockRange

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCompositionalRange
open LogicUnity.CrossRepo.RnCrossBlockJump
open Proofs.N61

abbrev Key := Bool × ℕ × ℕ

noncomputable def mixedValue (p : Key) : Ord :=
  if p.1 then RnCrossBlockCode.value (p.2.1 + 2) p.2.2
  else RnCompositionalCode.value (p.2.1 + 1) p.2.2

noncomputable def mixedPosition (p : Key) : Ord :=
  if p.1 then (ω : Ord) * ω + position p.2 else position p.2

noncomputable def endpoint : Ord := (ω : Ord) * ω + (ω : Ord) * ω

theorem endpoint_eq : endpoint = ((ω : Ord) * ω) * 2 := by
  have htwo : (2 : Ord) = (1 : Ord) + 1 := by norm_cast
  rw [endpoint, htwo, mul_add_one, mul_one]

theorem mixedPosition_lt_endpoint (p : Key) : mixedPosition p < endpoint := by
  rcases p with ⟨b, p⟩
  cases b
  · exact (position_lt_omega_sq p).trans_le le_self_add
  · exact (add_lt_add_iff_left _).2 (position_lt_omega_sq p)

theorem mixedPosition_surjective {α : Ord} (hα : α < endpoint) :
    ∃ p : Key, mixedPosition p = α := by
  rcases lt_or_ge α ((ω : Ord) * ω) with hsmall | hlarge
  · obtain ⟨p, hp⟩ := position_surjective hsmall
    exact ⟨(false, p), hp⟩
  · have he : (ω : Ord) * ω + (α - (ω : Ord) * ω) = α :=
      Ordinal.add_sub_cancel_of_le hlarge
    have hrest : α - (ω : Ord) * ω < (ω : Ord) * ω := by
      apply (add_lt_add_iff_left ((ω : Ord) * ω)).1
      rw [he]
      exact hα
    obtain ⟨p, hp⟩ := position_surjective hrest
    refine ⟨(true, p), ?_⟩
    change (ω : Ord) * ω + position p = α
    rw [hp, he]

theorem mixedValue_position_lt_iff {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (p q : Key) :
    mixedValue p < mixedValue q ↔ mixedPosition p < mixedPosition q := by
  rcases p with ⟨b, k, n⟩
  rcases q with ⟨c, l, m⟩
  cases b <;> cases c
  · exact value_position_lt_iff hR (k, n) (l, m)
  · exact iff_of_true
      (old_value_lt_value hR (by omega : 2 ≤ l + 2) m (k + 1) n (by omega))
      ((position_lt_omega_sq (k, n)).trans_le le_self_add)
  · exact iff_of_false
      (not_lt_of_ge (old_value_lt_value hR (by omega : 2 ≤ k + 2) n
        (l + 1) m (by omega)).le)
      (not_lt_of_ge ((position_lt_omega_sq (l, m)).trans_le
        (le_self_add : (ω : Ord) * ω ≤ (ω : Ord) * ω + position (k, n))).le)
  · change RnCrossBlockCode.value (k + 2) n < RnCrossBlockCode.value (l + 2) m ↔
      (ω : Ord) * ω + position (k, n) < (ω : Ord) * ω + position (l, m)
    rw [RnCrossBlockComparison.value_lt_iff hR (by omega) (by omega),
      add_lt_add_iff_left, position_lt_iff]
    omega

theorem mixedPosition_eq_of_value_eq {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {p q : Key}
    (h : mixedValue p = mixedValue q) : mixedPosition p = mixedPosition q := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hqp
    exact ((mixedValue_position_lt_iff hR q p).2 hqp).ne h.symm
  · apply le_of_not_gt
    intro hpq
    exact ((mixedValue_position_lt_iff hR p q).2 hpq).ne h

def MixedValueRange : Set Ord := Set.range mixedValue

noncomputable def rangeKey (x : MixedValueRange) : Key := Classical.choose x.property

theorem rangeKey_spec (x : MixedValueRange) : mixedValue (rangeKey x) = x.val :=
  Classical.choose_spec x.property

/-- Every position in both omega-squared blocks is represented. -/
noncomputable def mixedValueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : MixedValueRange ≃o Set.Iio endpoint := by
  let f : MixedValueRange → Set.Iio endpoint :=
    fun x => ⟨mixedPosition (rangeKey x), mixedPosition_lt_endpoint _⟩
  have hm : StrictMono f := by
    intro x y hxy
    change mixedPosition (rangeKey x) < mixedPosition (rangeKey y)
    apply (mixedValue_position_lt_iff hR _ _).1
    change x.val < y.val at hxy
    simpa only [rangeKey_spec] using hxy
  have hs : Function.Surjective f := by
    intro α
    obtain ⟨p, hp⟩ := mixedPosition_surjective α.property
    let x : MixedValueRange := ⟨mixedValue p, p, rfl⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change mixedPosition (rangeKey x) = α.val
    have hk : mixedPosition (rangeKey x) = mixedPosition p :=
      mixedPosition_eq_of_value_eq hR (rangeKey_spec x)
    exact hk.trans hp
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hs⟩
          map_rel_iff' := fun {x y} => hm.le_iff_le }

/-- The exact mixed numeric image, with the duplicate singleton normalized away. -/
def MixedImage (c : ℕ) : Prop :=
  SerialImage c ∨ ∃ k n, 2 ≤ k ∧ c = RnCrossBlockCode.chainCode k n

theorem mixedImage_pattern {c : ℕ} (hc : MixedImage c) : pattern 2 c := by
  rcases hc with hs | ⟨k, n, hk, rfl⟩
  · exact serialImage_pattern hs
  · exact RnCrossBlockCode.chainCode_pattern (by omega)

theorem mixedImage_value_range :
    canonicalValue 2 '' {c | pattern 2 c ∧ MixedImage c} = MixedValueRange := by
  ext α
  constructor
  · rintro ⟨c, ⟨_, hc⟩, rfl⟩
    rcases hc with ⟨k, n, hk, rfl⟩ | ⟨k, n, hk, rfl⟩
    · refine ⟨(false, k - 1, n), ?_⟩
      change RnCompositionalCode.value (k - 1 + 1) n =
        RnCompositionalCode.value k n
      rw [show k - 1 + 1 = k by omega]
    · refine ⟨(true, k - 2, n), ?_⟩
      change RnCrossBlockCode.value (k - 2 + 2) n = RnCrossBlockCode.value k n
      rw [show k - 2 + 2 = k by omega]
  · rintro ⟨⟨b, k, n⟩, rfl⟩
    cases b
    · refine ⟨RnCompositionalCode.serialCode (k + 1) n, ⟨?_, ?_⟩, rfl⟩
      · exact RnCompositionalCode.serialCode_pattern (by omega)
      · exact Or.inl ⟨k + 1, n, Nat.succ_pos _, rfl⟩
    · refine ⟨RnCrossBlockCode.chainCode (k + 2) n, ⟨?_, ?_⟩, rfl⟩
      · exact RnCrossBlockCode.chainCode_pattern (by omega)
      · exact Or.inr ⟨k + 2, n, by omega, rfl⟩

/-- The complete original-code quotient of both families has type omega²·2. -/
noncomputable def mixedImageValueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    (canonicalValue 2 '' {c | pattern 2 c ∧ MixedImage c}) ≃o
      Set.Iio (((ω : Ord) * ω) * 2) := by
  rw [mixedImage_value_range, ← endpoint_eq]
  exact mixedValueOrderIso hR

end LogicUnity.CrossRepo.RnCrossBlockRange

#print axioms LogicUnity.CrossRepo.RnCrossBlockRange.mixedImageValueOrderIso
