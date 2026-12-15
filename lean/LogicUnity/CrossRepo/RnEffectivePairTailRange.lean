import LogicUnity.CrossRepo.RnEffectivePairTailCompare

/-! Explicit original codes, exact complete value range, and the Candidate A
ordinary-wrapper/free-tail calibration for the effective pair-tail fragment. -/

namespace LogicUnity.CrossRepo.RnEffectivePairTail

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnFirstPairMinima
open Proofs.N27 Proofs.N61

/-- Original finite code with m ordinary ancestors, the adjacent pair, and n
free successors. Row one is the full forward relation on the active prefix. -/
def encodePairTail (m n : ℕ) : ℕ :=
  encodeMatrix 2 (m + 2 + n) fun k i j =>
    if k = 1 then decide (i = j ∨ (i ≤ j ∧ j ≤ m + 1))
    else decide (i = j ∨ (i = m ∧ j = m + 1))

@[simp] theorem size_encodePairTail (m n : ℕ) :
    size (encodePairTail m n) = m + 2 + n :=
  size_encodeMatrix _ _ _

theorem rel_encodePairTail_one (m n i j : ℕ)
    (hi : i < m + 2 + n) (hj : j < m + 2 + n) :
    rel (encodePairTail m n) 1 i j ↔ i = j ∨ i ≤ j ∧ j ≤ m + 1 := by
  rw [encodePairTail, rel_encodeMatrix 2 _ _ (by decide) (by decide) hi hj]
  simp

theorem rel_encodePairTail_two (m n i j : ℕ)
    (hi : i < m + 2 + n) (hj : j < m + 2 + n) :
    rel (encodePairTail m n) 2 i j ↔ i = j ∨ i = m ∧ j = m + 1 := by
  rw [encodePairTail, rel_encodeMatrix 2 _ _ (by decide) (by decide) hi hj]
  simp

/-- Every member of the explicit family satisfies the original pattern axioms. -/
theorem pattern_encodePairTail (m n : ℕ) : pattern 2 (encodePairTail m n) := by
  refine ⟨by simp, ?_⟩
  intro k hk x hx y hy z hz
  rw [size_encodePairTail] at hx hy hz
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · change rel _ 1 x x ∧ (rel _ 1 x y → x ≤ y) ∧
      (rel _ 1 x y → rel _ 1 y z → rel _ 1 x z) ∧
      (x ≤ y → y ≤ z → rel _ 1 x z → rel _ 1 x y)
    simp only [rel_encodePairTail_one _ _ _ _ hx hx,
      rel_encodePairTail_one _ _ _ _ hx hy, rel_encodePairTail_one _ _ _ _ hy hz,
      rel_encodePairTail_one _ _ _ _ hx hz]
    refine ⟨Or.inl trivial, ?_, ?_, ?_⟩
    · intro h; omega
    · intro hxy hyz; omega
    · intro hxy hyz hxz; omega
  · change rel _ 2 x x ∧ (rel _ 2 x y → rel _ 1 x y) ∧
      (rel _ 2 x y → rel _ 2 y z → rel _ 2 x z) ∧
      (rel _ 1 x y → rel _ 1 y z → rel _ 2 x z → rel _ 2 x y)
    rw [rel_encodePairTail_two _ _ _ _ hx hx,
      rel_encodePairTail_two _ _ _ _ hx hy,
      rel_encodePairTail_two _ _ _ _ hy hz,
      rel_encodePairTail_two _ _ _ _ hx hz,
      rel_encodePairTail_one _ _ _ _ hx hy,
      rel_encodePairTail_one _ _ _ _ hy hz]
    omega

theorem shape_encodePairTail (m n : ℕ) :
    PairTailShape (encodePairTail m n) m := by
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · exact (rel_encodePairTail_two m n m (m + 1) (by omega) (by omega)).2
      (Or.inr ⟨rfl, rfl⟩)
  · intro i hi j hj h
    rw [size_encodePairTail] at hi hj
    rw [rel_encodePairTail_one _ _ _ _ hi hj] at h
    omega
  · intro i hi j hj h
    rw [size_encodePairTail] at hi hj
    exact (rel_encodePairTail_two _ _ _ _ hi hj).1 h

theorem pairTailCode_encodePairTail (m n : ℕ) :
    PairTailCode (encodePairTail m n) := ⟨m, shape_encodePairTail m n⟩

theorem canonical_encodePairTail {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (m n : ℕ) :
    canonicalValue 2 (encodePairTail m n) = firstTarget rows + (n : Ord) := by
  rw [pairTail_canonical hR (pattern_encodePairTail m n) (shape_encodePairTail m n),
    size_encodePairTail, Nat.add_sub_cancel_left]

/-- The complete value range of all valid codes accepted by the structural
filter is exactly the successor sequence, not merely a cofinal subset. -/
theorem pairTail_value_range {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c} =
      Set.range (fun n : ℕ => firstTarget rows + (n : Ord)) := by
  ext α
  constructor
  · rintro ⟨c, ⟨hc, s, hs⟩, rfl⟩
    exact ⟨size c - (s + 2), (pairTail_canonical hR hc hs).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨encodePairTail 0 n,
      ⟨pattern_encodePairTail 0 n, pairTailCode_encodePairTail 0 n⟩,
      canonical_encodePairTail hR 0 n⟩

/-- A strictly increasing enumeration of the entire range. -/
noncomputable def pairTailRangeIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    ℕ ≃o (canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c}) := by
  let f : ℕ → (canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c}) :=
    fun n => ⟨firstTarget rows + (n : Ord), by
      rw [pairTail_value_range hR]
      exact ⟨n, rfl⟩⟩
  have hm : StrictMono f := by
    intro i j hij
    change firstTarget rows + (i : Ord) < firstTarget rows + (j : Ord)
    rw [add_lt_add_iff_left]
    exact_mod_cast hij
  have hsurj : Function.Surjective f := by
    intro α
    have h := (Set.ext_iff.mp (pairTail_value_range hR) α.val).mp α.property
    obtain ⟨n, hn⟩ := h
    exact ⟨n, Subtype.ext hn⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hsurj⟩
          map_rel_iff' := fun {i j} => hm.le_iff_le }

/-- Natural numbers are precisely the ordinals below omega. -/
noncomputable def natOmegaIso : ℕ ≃o Set.Iio (ω : Ord) := by
  let f : ℕ → Set.Iio (ω : Ord) := fun n => ⟨n, natCast_lt_omega0 n⟩
  have hm : StrictMono f := by
    intro i j hij
    change (i : Ord) < (j : Ord)
    exact_mod_cast hij
  have hsurj : Function.Surjective f := by
    intro α
    obtain ⟨n, hn⟩ := lt_omega0.1 α.property
    exact ⟨n, Subtype.ext hn.symm⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hsurj⟩
          map_rel_iff' := fun {i j} => hm.le_iff_le }

/-- Exact order type of the complete value quotient of the claimed domain. -/
noncomputable def pairTailValueOrderIso {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    (canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c}) ≃o Set.Iio (ω : Ord) :=
  (pairTailRangeIso hR).symm.trans natOmegaIso

/-- All three II-3 obligations restricted to this exact input domain. This
does not claim II-3 on all order-two codes or transfer the full core. -/
theorem pairTail_comparison_contract {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    (∀ c, pattern 2 c → PairTailCode c → valueIs rows 2 c (canonicalValue 2 c)) ∧
    (∃ test : ℕ × ℕ → Bool, Computable test ∧
      ∀ a b, pattern 2 a → pattern 2 b → PairTailCode a → PairTailCode b →
        (test (a, b) = true ↔ canonicalValue 2 a ≤ canonicalValue 2 b)) ∧
    Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c}) ≃o Set.Iio (ω : Ord)) := by
  refine ⟨?_, ⟨fun q => pairTailLE q.1 q.2, computable_pairTailLE, ?_⟩,
    ⟨pairTailValueOrderIso hR⟩⟩
  · intro c hc hs
    obtain ⟨s, hs⟩ := hs
    rw [pairTail_canonical hR hc hs]
    exact pairTail_valueIs_pure hR hc hs
  · intro a b ha hb hsa hsb
    exact pairTailLE_spec ha hb hsa hsb

/-- Existing Candidate A wrappers followed by ordinary root successors. -/
def candidatePairTail (m n : ℕ) : U := U.rep n (wrap m pEp) .nil

theorem candidatePairTail_value (m n : ℕ) :
    U.t (candidatePairTail m n) = ε₀ + (n : Ord) := by
  rw [candidatePairTail, U.t_rep, t_wrap_fixed m t_pEp (omega0_opow_epsilon 0)]
  simp [U.t]

theorem candidatePairTail_rank (m n : ℕ) :
    HasRankU (candidatePairTail m n) (ε₀ + (n : Ord)) := by
  rw [← candidatePairTail_value]
  exact theorem_J _

/-- An actual original-code encoder for that Candidate A family. -/
def encodeCandidatePairTail (m n : ℕ) : ℕ := encodePairTail (m + 1) n

theorem candidatePairTail_calibration {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (m n : ℕ) :
    HasRankU (candidatePairTail m n) (ε₀ + (n : Ord)) ∧
      pattern 2 (encodeCandidatePairTail m n) ∧
      canonicalValue 2 (encodeCandidatePairTail m n) = firstTarget rows + (n : Ord) :=
  ⟨candidatePairTail_rank m n, pattern_encodePairTail _ _,
    canonical_encodePairTail hR _ _⟩

/-- Source rank comparison and target unmarked-value comparison agree on the
whole family; ordinary wrapper depth is invisible on both sides. -/
theorem candidatePairTail_compare (m n m' n' : ℕ) :
    U.t (candidatePairTail m n) ≤ U.t (candidatePairTail m' n') ↔
      canonicalValue 2 (encodeCandidatePairTail m n) ≤
        canonicalValue 2 (encodeCandidatePairTail m' n') := by
  rw [candidatePairTail_value, candidatePairTail_value,
    encodeCandidatePairTail, encodeCandidatePairTail,
    canonical_encodePairTail (presents_canon (· ≤ 2) false),
    canonical_encodePairTail (presents_canon (· ≤ 2) false),
    add_le_add_iff_left, add_le_add_iff_left]

/-- Every admitted original code has an explicit canonical representative in
value space. No claim of isomorphism of its positive relation matrix is made. -/
theorem canonical_pairTail_normalize {c s : ℕ} (hc : pattern 2 c)
    (hs : PairTailShape c s) :
    canonicalValue 2 c = canonicalValue 2 (encodePairTail 0 (size c - (s + 2))) := by
  rw [pairTail_canonical (presents_canon (· ≤ 2) false) hc hs,
    canonical_encodePairTail (presents_canon (· ≤ 2) false)]

/-- Adding one free point has the successor action on original unmarked values. -/
theorem canonical_encodePairTail_succ (m n : ℕ) :
    canonicalValue 2 (encodePairTail m (n + 1)) =
      canonicalValue 2 (encodePairTail m n) + 1 := by
  rw [canonical_encodePairTail (presents_canon (· ≤ 2) false),
    canonical_encodePairTail (presents_canon (· ≤ 2) false)]
  simp only [Nat.cast_succ, add_assoc]

/-- The executable code comparator computes the Candidate A rank comparison. -/
theorem candidatePairTail_test (m n m' n' : ℕ) :
    pairTailLE (encodeCandidatePairTail m n) (encodeCandidatePairTail m' n') = true ↔
      U.t (candidatePairTail m n) ≤ U.t (candidatePairTail m' n') := by
  exact (pairTailLE_spec (a := encodeCandidatePairTail m n)
    (b := encodeCandidatePairTail m' n') (pattern_encodePairTail _ _)
    (pattern_encodePairTail _ _) (pairTailCode_encodePairTail _ _)
    (pairTailCode_encodePairTail _ _)).trans (candidatePairTail_compare m n m' n').symm

end LogicUnity.CrossRepo.RnEffectivePairTail
