import LogicUnity.TrackC.ProofsBitMoments4

/-!
# LogicUnity.TrackC.ProofsGraded

Graded interpretations (C-R17 §9).  A *grading with `D + 1` levels* is a map `h` from the
states to `{0, …, D}` such that the matrix of `f` never lowers the level and the difference
`D_t − D_f` strictly raises it.  Then a product with `s` difference factors raises the level
by at least `s`, so masks with more than `D` ones have zero coefficient: `BitDegree I D`
(`graded_bitDegree`), in every dimension.  Upper triangular interpretations with equal
binary diagonals are the case `h = id`, `D = d`.

With the degree-4 certificate: every interpretation, of any dimension, with a grading with
five levels has no strict rule (`graded_no_strict`).
-/

namespace LogicUnity.TrackC

open Matrix

variable {d : ℕ}

/-- The number of strictly raising factors. -/
def raiseCount {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ × Bool)) : ℕ := (L.filter (·.2)).length

/-- Products of matrices that never lower the level, `s` of them strictly raising it, are
zero between states whose levels differ by less than `s`. -/
theorem prod_level_zero {n : ℕ} (h : Fin n → ℕ) :
    ∀ (L : List (Matrix (Fin n) (Fin n) ℝ × Bool)),
      (∀ p ∈ L, ∀ i j : Fin n, p.1 i j ≠ 0 → h i + (if p.2 then 1 else 0) ≤ h j) →
      ∀ i j : Fin n, (L.map Prod.fst).prod i j ≠ 0 → h i + raiseCount L ≤ h j
  | [], _, i, j, hne => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply] at hne
    split_ifs at hne with hij
    · subst hij; simp [raiseCount]
    · exact absurd rfl hne
  | p :: L, hU, i, j, hne => by
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : p.1 i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : (L.map Prod.fst).prod k j ≠ 0 := right_ne_zero_of_mul hk
    have a := hU p (List.mem_cons_self ..) i k h1
    have b := prod_level_zero h L (fun q hq => hU q (List.mem_cons_of_mem _ hq)) k j h2
    simp only [raiseCount] at b ⊢
    cases hp : p.2 <;> simp [hp] at a ⊢ <;> omega

/-- **Graded interpretations have bounded bit degree.** -/
theorem graded_bitDegree (I : MatrixInterp d) {D : ℕ} (h : Fin (d + 1) → ℕ) (hb : ∀ i, h i ≤ D)
    (hF : ∀ i j, I.mat .f i j ≠ 0 → h i ≤ h j)
    (hE : ∀ i j, I.mat .t i j ≠ I.mat .f i j → h i < h j) : BitDegree I D := by
  intro m hm
  have hzero : bitTerm (I.mat .f) (I.mat .t - I.mat .f) m = 0 := by
    ext i j
    by_contra hne
    let L := m.map (fun b => ((if b then I.mat .t - I.mat .f else I.mat .f), b))
    have hL : (L.map Prod.fst) = m.map (fun b => if b then I.mat .t - I.mat .f else I.mat .f) := by
      simp [L, List.map_map, Function.comp_def]
    have hU : ∀ p ∈ L, ∀ i j : Fin (d + 1), p.1 i j ≠ 0 → h i + (if p.2 then 1 else 0) ≤ h j := by
      intro p hp i j hij
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
      cases b
      · simpa using hF i j hij
      · have : I.mat .t i j ≠ I.mat .f i j := by
          intro e; apply hij; simp [e]
        simpa using hE i j this
    have hc : (L.filter (·.2)).length = m.count true := by
      simp only [L]
      clear hne hm hL hU
      induction m with
      | nil => simp
      | cons b m ih => cases b <;> simp [ih]
    have := prod_level_zero h L hU i j (by rw [hL]; exact hne)
    simp only [raiseCount, hc] at this
    have := hb j
    omega
  unfold MatrixInterp.coef
  rw [hzero]
  simp

/-- **Graded with five levels, any dimension: no strict rule.** -/
theorem graded_no_strict (I : MatrixInterp d) (h : Fin (d + 1) → ℕ) (hb : ∀ i, h i ≤ 4)
    (hF : ∀ i j, I.mat .f i j ≠ 0 → h i ≤ h j)
    (hE : ∀ i j, I.mat .t i j ≠ I.mat .f i j → h i < h j)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  Moments4.no_strict_of_bitDegree4 I hw h00 (graded_bitDegree I h hb hF hE)

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.prod_level_zero
#print axioms LogicUnity.TrackC.graded_bitDegree
#print axioms LogicUnity.TrackC.graded_no_strict
