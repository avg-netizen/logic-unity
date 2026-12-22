import LogicUnity.CrossRepo.LineagesSplice

/-!
# The first new unmarked value is attained by one four-point enclosure
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}

def enclosed := RnPatternWQODichotomy.encodePattern 3 4 (fun k i j =>
  decide (i = j ∨ i = 1 ∧ j = 2 ∨ k = 1 ∧ i = 0))

theorem enclosed_size : size enclosed = 4 :=
  RnPatternWQODichotomy.encodePattern_size _ _ _

theorem enclosed_rel {k i j : ℕ} (a : k ≤ 3) (p : i < 4) (q : j < 4) :
    rel enclosed k i j ↔ (k = 0 ∧ i ≤ j ∨ i = j ∨ i = 1 ∧ j = 2 ∨ k = 1 ∧ i = 0) := by
  cases k with
  | zero => change i ≤ j ↔ _; omega
  | succ k =>
    simp [enclosed,RnPatternWQODichotomy.encodePattern_rel (Nat.succ_pos _) a p q]

theorem enclosed_pattern : pattern 3 enclosed := by
  refine ⟨by rw [enclosed_size]; decide,?_⟩
  intro k a x i y j z l
  rw [enclosed_size] at i j l
  simp only [enclosed_rel a i i,enclosed_rel a i j,enclosed_rel a j l,enclosed_rel a i l,
    enclosed_rel (le_of_lt a) i j,enclosed_rel (le_of_lt a) j l]
  interval_cases k <;> simp <;> omega

theorem enclosed_not_separable : ¬ RestartSeparable enclosed := by
  intro e
  have h : ProperTopEdge enclosed 1 2 := ⟨by decide,by rw [enclosed_size]; decide,
    (enclosed_rel le_rfl (by decide) (by decide)).mpr (by decide)⟩
  exact e.1 _ _ h 1 (by decide) (by decide) 0 (by decide) 3 le_rfl
    (by rw [enclosed_size]; decide) ((enclosed_rel (by decide) (by decide) (by decide)).mpr
      (by decide))

theorem enclosed_le (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    canonicalValue 3 enclosed ≤ nextPoint b := by
  let t := Order.succ (restartLimit b)
  let f : ℕ → Ord := fun i => if i = 0 then restartLimit b else
    if i = 1 then t+a else if i = 2 then t+b else nextPoint b
  have l : f 0 < f 1 := (Order.lt_succ _).trans_le (show t ≤ t+a from le_self_add)
  have m : f 1 < f 2 := (isNormal_add_right t).strictMono A.1
  have u : f 2 < f 3 :=
    ((isNormal_add_right t).strictMono (Order.lt_succ b)).trans_eq (next_eq H A)
  have o (i j : ℕ) (h : i < j) (g : j < 4) : f i < f j := by
    interval_cases j
    · omega
    · have : i = 0 := by omega
      exact this.symm ▸ l
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact l.trans m
      · exact m
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact (l.trans m).trans u
      · exact m.trans u
      · exact u
  have B (i : Fin (size enclosed)) : i.val < 4 := enclosed_size ▸ i.isLt
  let g (i : Fin (size enclosed)) := f i.val
  have T : StrictMono g := fun _ j h => o _ _ h (B j)
  have top (i : Fin (size enclosed)) : g i ≤ nextPoint b := by
    change f i.val ≤ f 3
    rcases (Nat.le_of_lt_succ (B i)).eq_or_lt with e|e
    · rw [e]
    exact (o _ _ e (by decide)).le
  have r : R 3 (f 1) (f 2) :=
    (restart_interior H A b (Order.le_succ _) 3 le_rfl a).mpr A.2.1
  apply (orderThree_value_in H enclosed_pattern).2
  refine ⟨g,⟨T,?_⟩,⟨⟨3,by rw [enclosed_size]; decide⟩,rfl⟩,?_⟩
  · intro k j i v e
    rcases Nat.eq_zero_or_pos k with rfl|p
    · exact (H.1 _ _).mpr (T.monotone (show i ≤ v from e))
    rcases (enclosed_rel j (B i) (B v)).mp e with h|h|⟨q,s⟩|⟨rfl,q⟩
    · omega
    · rw [Fin.ext h]; exact row_reflexive H p j _
    · unfold g; rw [q,s]
      exact presented_row_down H j le_rfl j r
    · change R 1 (f i.val) (g v)
      rw [q]
      exact rowOne_between H (by decide) (show f 0 ≤ g v from by
        rw [← q]
        exact T.monotone (show i.val ≤ v.val from q.trans_le (Nat.zero_le _))) (top v)
        (reach_next H A)
  · rintro _ ⟨i,rfl⟩
    exact top i

theorem enclosed_value (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    canonicalValue 3 enclosed = nextPoint b :=
  le_antisymm (enclosed_le H A) (no_value_before_next H A
    (le_of_not_gt (fun l => enclosed_not_separable
      (restart_separable_of_lt_limit H A enclosed_pattern l))) ⟨_,enclosed_pattern,rfl⟩)

theorem first_after_limit (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    IsLeast (canonicalRange 3 ∩ Set.Ici (restartLimit b) : Set Ord) (nextPoint b) :=
  ⟨⟨⟨_,enclosed_pattern,enclosed_value H A⟩,show restartLimit b ≤ nextPoint b from le_self_add⟩,
    fun _ h => no_value_before_next H A h.2 h.1⟩

#print axioms enclosed_pattern
#print axioms enclosed_value
#print axioms first_after_limit

end
end LogicUnity.CrossRepo.Lineages
