import LogicUnity.Lanes.AstraA6.FiniteArityComparison
import LogicUnity.Lanes.AstraA6.BORankAmplification

/-! Relative finite-coordinate Veblen functions. At a positive coordinate the section
is the common-fixed-point enumerator of the diagonals at *every* smaller coordinate.
This is the finite-coordinate recurrence of A-R47 §5. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators

/-- Generalized Veblen sections. A positive section imposes all earlier fixed-point
equations, including when its index is a successor ordinal. -/
noncomputable def commonSections (Q : (O → O) → O → O) (f : O → O) (a : O) : O → O :=
  if a = 0 then f else derivFamily fun (⟨b, _⟩ : Set.Iio a) => Q (commonSections Q f b)
termination_by a

/-- The tuple `(a,0,...,0)` of `n+1` indices preceding the final argument. -/
def leadingCoordinates (n : ℕ) (a : O) : Fin (n+1) → O := Fin.cons a (fun _ => 0)

/-- `n = 0` gives the ordinary binary Veblen function. With one additional coordinate,
fixing its value gives a new base for the remaining coordinates. Its defining constraints
vary the coordinate immediately to the right, with zeros filling the suffix. -/
noncomputable def finiteVeblen : (n : ℕ) → (O → O) → (Fin (n+1) → O) → O → O
  | 0, f, v => veblenWith f (v 0)
  | n+1, f, v => finiteVeblen n
      (commonSections (fun g z => finiteVeblen n g (leadingCoordinates n z) 0) f (v 0)) (Fin.tail v)

private theorem finiteVeblen_zeros (n : ℕ) (f : O → O) : finiteVeblen n f (fun _ => 0) = f := by
  induction n generalizing f with
  | zero => exact veblenWith_zero _
  | succ n ih =>
    change finiteVeblen n (commonSections _ f 0) (fun _ => 0) = f
    rw [ih, commonSections, if_pos rfl]

private theorem finiteVeblen_leading (n : ℕ) (f : O → O) (a : O) :
    finiteVeblen (n+1) f (leadingCoordinates (n+1) a) =
      commonSections (fun g z => finiteVeblen n g (leadingCoordinates n z) 0) f a := by
  simp only [finiteVeblen, leadingCoordinates, Fin.tail_cons, Fin.cons_zero, finiteVeblen_zeros]

private theorem stages_range_succs {S : (O → O) → O → O} {f : O → O} (hS : DiagonalStep S)
    (hn : IsNormal f) (hp : 0 < f 0) {a z : O} (ha : a ≠ 0) :
    z ∈ Set.range (rangeHierarchy S f a) ↔ ∀ j < a, z ∈ Set.range (rangeHierarchy S f (j+1)) := by
  have st := rangeHierarchy_stages hS hn hp
  constructor
  · intro hz j hj
    rcases (Order.add_one_le_of_lt hj).lt_or_eq with lt | eqn
    · obtain ⟨x, rfl⟩ := hz
      exact ⟨_, (st a).2.2 _ lt x⟩
    · rwa [eqn]
  · induction a using Ordinal.limitRecOn with
    | zero => exact (ha rfl).elim
    | add_one a _ => exact fun h => h a (lt_add_one _)
    | limit l hl _ =>
      intro hs
      rw [rangeHierarchy_limit _ _ hl]
      -- Establish unboundedness of the intersection from the common fixed points
      -- of the earlier normal stages.
      let stages := fun j : Set.Iio l => rangeHierarchy S f j.1
      have ub : ¬ BddAbove {z : O | ∀ j < l, z ∈ Set.range (rangeHierarchy S f j)} := by
        intro h
        apply (isNormal_derivFamily stages).strictMono.not_bddAbove_range_of_wellFoundedLT
        apply h.mono
        rintro _ ⟨x, rfl⟩ j hj
        exact ⟨_, derivFamily_fp (i := (⟨j,hj⟩ : Set.Iio l)) (f := stages) (st j).1 x⟩
      rw [range_enumOrd ub]
      intro j hj
      obtain ⟨x, hx⟩ := hs j hj
      exact ⟨z, hx ▸ (st (j+1)).2.2 j (lt_add_one _) x⟩

private theorem commonSections_eq_rangeHierarchy {Q S : (O → O) → O → O}
    (hS : DiagonalStep S)
    (hQ : ∀ {g}, IsNormal g → 0 < g 0 → IsNormal (Q g) ∧ deriv (Q g) = S g)
    {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (a : O) :
    commonSections Q f a = rangeHierarchy S f a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [commonSections, if_pos rfl, rangeHierarchy_zero]
    rw [commonSections, if_neg ha]
    have st := rangeHierarchy_stages hS hn hp
    have qn (b : Set.Iio a) : IsNormal (Q (commonSections Q f b.1)) := by
      rw [ih b.1 b.2]
      exact (hQ (st b.1).1 (st b.1).2.1).1
    apply ((isNormal_derivFamily _).strictMono.range_inj (st a).1.strictMono).mp
    ext z
    rw [mem_range_derivFamily qn, stages_range_succs hS hn hp ha]
    constructor
    · intro h b hb
      have he := h ⟨b,hb⟩
      change Q (commonSections Q f b) z = z at he
      rw [ih _ hb] at he
      have ⟨nq, dq⟩ := hQ (st b).1 (st b).2.1
      rw [rangeHierarchy_succ, ← dq]
      exact (mem_range_deriv nq).2 he
    · intro h b
      have he := h b.1 b.2
      have ⟨nq, dq⟩ := hQ (st b.1).1 (st b.1).2.1
      rw [rangeHierarchy_succ, ← dq] at he
      change Q (commonSections Q f b.1) z = z
      rw [ih _ b.2]
      exact (mem_range_deriv nq).1 he

private theorem finiteVeblen_diagonal (n : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) :
    IsNormal (fun z => finiteVeblen n f (leadingCoordinates n z) 0) ∧
      deriv (fun z => finiteVeblen n f (leadingCoordinates n z) 0) = higherDerivative n f := by
  induction n generalizing f with
  | zero =>
    have eqn : (fun z => finiteVeblen 0 f (leadingCoordinates 0 z) 0) = diagonal f := by
      funext z
      simp only [finiteVeblen, leadingCoordinates, Fin.cons_zero, diagonal]
    rw [eqn]
    exact ⟨isNormal_veblenWith_zero hn hp, rfl⟩
  | succ n ih =>
    have eqn (z : O) : finiteVeblen (n+1) f (leadingCoordinates (n+1) z) =
        rangeHierarchy (higherDerivative n) f z :=
      (finiteVeblen_leading n f z).trans (commonSections_eq_rangeHierarchy (higherDerivative_step n)
        (fun hg hgp => ih hg hgp) hn hp z)
    simp_rw [eqn]
    exact ⟨rangeHierarchy_diag_normal (higherDerivative_step n) hn hp, rfl⟩

/-- A-R47 (11b). The leading-coordinate section with zero suffix is the range hierarchy. -/
theorem finiteVeblen_eq_rangeHierarchy (n : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (a : O) :
    finiteVeblen (n+1) f (leadingCoordinates (n+1) a) = rangeHierarchy (higherDerivative n) f a :=
  (finiteVeblen_leading n f a).trans (commonSections_eq_rangeHierarchy (higherDerivative_step n)
    (fun hg hgp => finiteVeblen_diagonal n hg hgp) hn hp a)

/-- Fixing a prefix coordinate leaves the lower-coordinate construction over its section. -/
theorem finiteVeblen_block (n : ℕ) (f : O → O) (a : O) (v : Fin (n+1) → O) :
    finiteVeblen (n+1) f (Fin.cons a v) =
      finiteVeblen n (finiteVeblen (n+1) f (leadingCoordinates (n+1) a)) v := by
  rw [finiteVeblen_leading]
  simp only [finiteVeblen, Fin.cons_zero, Fin.tail_cons]

/-- The defining coordinate equation: `V(a,0,...,0,·)` for `a > 0` enumerates exactly
those `z` such that `V(b,z,0,...,0) = z` for every `b < a`. The block rule transports
this identity through any fixed prefix. -/
theorem mem_range_finiteVeblen_leading (n : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0)
    {a z : O} (ha : a ≠ 0) : z ∈ Set.range (finiteVeblen (n+1) f (leadingCoordinates (n+1) a)) ↔
      ∀ b < a, finiteVeblen (n+1) f (Fin.cons b (leadingCoordinates n z)) 0 = z := by
  let Q := fun g y => finiteVeblen n g (leadingCoordinates n y) 0
  have eqn (b : O) := commonSections_eq_rangeHierarchy (Q := Q) (higherDerivative_step n)
    (fun hg hgp => finiteVeblen_diagonal n hg hgp) hn hp b
  have nq (b : Set.Iio a) : IsNormal (Q (commonSections Q f b.1)) := by
    rw [eqn]
    have st := rangeHierarchy_stages (higherDerivative_step n) hn hp b.1
    exact (finiteVeblen_diagonal n st.1 st.2.1).1
  simp_rw [finiteVeblen_block n f _ (leadingCoordinates n z), finiteVeblen_leading]
  change z ∈ Set.range (commonSections Q f a) ↔ ∀ b < a, Q (commonSections Q f b) z = z
  conv_lhs => rw [commonSections, if_neg ha]
  rw [mem_range_derivFamily nq]
  exact Subtype.forall

/-- Deleting a leading zero recovers the function in one fewer coordinate. -/
theorem finiteVeblen_delete_zero (n : ℕ) (f : O → O) (v : Fin (n+1) → O) :
    finiteVeblen (n+1) f (Fin.cons 0 v) = finiteVeblen n f v := by
  simp only [finiteVeblen, Fin.cons_zero, Fin.tail_cons]
  rw [commonSections, if_pos rfl]

/-- At every positive depth the rank is the finite-coordinate value `V(ω,0,...,0)`. -/
theorem P_eq_finiteVeblen (d : ℕ) :
    B (d+1) (action 0) 0 = finiteVeblen d (scale 0) (leadingCoordinates d ω) 0 := by
  cases d with
  | zero =>
    rw [one_eq, push_zero (calibrates 0)]
    simp only [diagonal, finiteVeblen, leadingCoordinates, Fin.cons_zero]
  | succ d =>
    rw [finiteVeblen_eq_rangeHierarchy d (calibrates 0).normal (calibrates 0).positive, P_eq_rangeHierarchy]

/-- The pending-copy supremum is the small Veblen ordinal in the finite-coordinate
convention `sup_n V(1,0,...,0)`, including the ordinary binary Veblen function. -/
theorem candidate_eq_iSup_finiteVeblen : candidate =
    ⨆ d : ℕ, finiteVeblen d (scale 0) (leadingCoordinates d 1) 0 := by
  let v (d : ℕ) := finiteVeblen d (scale 0) (leadingCoordinates d 1) 0
  have hn := (calibrates 0).normal
  have hp := (calibrates 0).positive
  have eqn (d : ℕ) : v (d+1) = higherDerivative d (scale 0) 0 := by
    dsimp only [v]
    rw [finiteVeblen_eq_rangeHierarchy d hn hp, ← zero_add (1 : O), rangeHierarchy_succ, rangeHierarchy_zero]
  have first : v 0 ≤ v 1 := by
    rw [eqn 0]
    simp only [v, finiteVeblen, leadingCoordinates, Fin.cons_zero, veblenWith_one hn]
    obtain ⟨b, hb⟩ := (mem_range_deriv hn).2 ((higherDerivative_step 0).fixes hn hp 0)
    exact ((isNormal_deriv _).monotone (zero_le (a := b))).trans hb.le
  change candidate = ⨆ d : ℕ, v d
  rw [candidate_eq_iSup_higherDerivative]
  apply le_antisymm <;> apply Ordinal.iSup_le <;> intro d
  · rw [← eqn]
    exact Ordinal.le_iSup v (d+1)
  · cases d with
    | zero => exact (first.trans (eqn 0).le).trans (Ordinal.le_iSup _ 0)
    | succ d => exact (eqn d).le.trans (Ordinal.le_iSup _ d)

/-- The small Veblen ordinal as the supremum of the finite-coordinate
values with leading one and zeros in all remaining positions. -/
noncomputable def smallVeblenOrdinal : O :=
  ⨆ d : ℕ, finiteVeblen d (fun x => ω ^ x) (leadingCoordinates d 1) 0

/-- The pending-copy supremum agrees with the finite-coordinate small Veblen ordinal. -/
theorem candidate_eq_smallVeblenOrdinal : candidate = smallVeblenOrdinal :=
  candidate_eq_iSup_finiteVeblen

open LogicUnity.TrackA.Raw in
/-- Every existing rank of the original BO pattern is at least the small
Veblen ordinal multiplied by omega to the fourth power. -/
theorem bo_rank_lower_smallVeblen_omega4 {α : O} (h : HasRankRaw Named.bo α) :
    smallVeblenOrdinal * ω ^ (4 : O) ≤ α := by
  rw [← candidate_eq_smallVeblenOrdinal]
  exact bo_lower_omega4 h

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.finiteVeblen_eq_rangeHierarchy
#print axioms LogicUnity.Lanes.AstraA6.finiteVeblen_block
#print axioms LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading
#print axioms LogicUnity.Lanes.AstraA6.finiteVeblen_delete_zero
#print axioms LogicUnity.Lanes.AstraA6.P_eq_finiteVeblen
#print axioms LogicUnity.Lanes.AstraA6.candidate_eq_iSup_finiteVeblen
