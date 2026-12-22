import LogicUnity.CrossRepo.LineagesPromote

/-!
# Original codes for enclosures with any finite number of trailing points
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
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

def fanCode (n : ℕ) := RnPatternWQODichotomy.encodePattern 3 (n+3) (fun k i j =>
  decide (i = j ∨ i = 1 ∧ j = 2 ∨ k = 1 ∧ i = 0))

theorem fan_size : size (fanCode n) = n+3 :=
  RnPatternWQODichotomy.encodePattern_size _ _ _

theorem fan_rel {k i j : ℕ} (a : k ≤ 3) (p : i < n+3) (q : j < n+3) :
    rel (fanCode n) k i j ↔ (k = 0 ∧ i ≤ j ∨ i = j ∨ i = 1 ∧ j = 2 ∨ k = 1 ∧ i = 0) := by
  cases k with
  | zero => change i ≤ j ↔ _; omega
  | succ k =>
    simp [fanCode,RnPatternWQODichotomy.encodePattern_rel (Nat.succ_pos _) a p q]

theorem fan_pattern : pattern 3 (fanCode n) := by
  refine ⟨by rw [fan_size]; omega,?_⟩
  intro k a x i y j z l
  rw [fan_size] at i j l
  simp only [fan_rel a i i,fan_rel a i j,fan_rel a j l,fan_rel a i l,
    fan_rel (le_of_lt a) i j,fan_rel (le_of_lt a) j l]
  interval_cases k <;> simp <;> omega

def Fan (R : Rows) (n : ℕ) (z : Ord) :=
  ∃ x y v, x < y ∧ y < v ∧ R 3 y v ∧ v + (n : Ord) ≤ z ∧ R 1 x z

theorem fan_le (H : presents (· ≤ 3) false R) (W : Fan R n z) :
    canonicalValue 3 (fanCode n) ≤ z := by
  obtain ⟨x,y,v,l,u,e,p,r⟩ := W
  let g (i : ℕ) : Ord := if i = 0 then x else if i = 1 then y else v + ((i-2 : ℕ) : Ord)
  have m : StrictMono g := by
    intro i j h
    rcases (Nat.eq_zero_or_pos i) with rfl|s
    · rcases (show j = 1 ∨ 1 < j by omega) with rfl|q
      · exact l
      rw [show g j = v + ((j-2 : ℕ) : Ord) from by simp [g,q.ne',(show j ≠ 0 by omega)]]
      exact (l.trans u).trans_le le_self_add
    rw [show g j = v + ((j-2 : ℕ) : Ord) from by simp [g,(show j ≠ 1 by omega),(show j ≠ 0 by omega)]]
    rcases (show i = 1 ∨ 1 < i by omega) with rfl|q
    · exact u.trans_le le_self_add
    rw [show g i = v + ((i-2 : ℕ) : Ord) from by simp [g,q.ne',s.ne']]
    exact (isNormal_add_right v).strictMono (Nat.cast_lt.mpr (by omega))
  have E : g 2 = v := by simp [g]
  have B (i : Fin (size (fanCode n))) : i.val < n+3 := fan_size ▸ i.isLt
  have top (i : Fin (size (fanCode n))) : g i.val ≤ z := by
    have M := m.monotone (show i.val ≤ n+2 by have := B i;omega)
    exact M.trans (by unfold g; rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]; exact p)
  apply (firstArenaFit_iff_value_le H fan_pattern z).mp
  refine ⟨fun i => g i.val,⟨fun _ _ l => m l,?_⟩,top⟩
  intro k j i w h
  change R k (g i.val) (g w.val)
  rcases Nat.eq_zero_or_pos k with rfl|a
  · exact (H.1 _ _).mpr (m.monotone (show i.val ≤ w.val from h))
  rcases (fan_rel j (B i) (B w)).mp h with f|f|⟨c,d⟩|⟨rfl,c⟩
  · omega
  · rw [f]; exact row_reflexive H a j _
  · rw [c,d,E]
    exact presented_row_down H j le_rfl j e
  rw [c]
  exact rowOne_between H (by decide) (m.monotone (Nat.zero_le _)) (top w) r

theorem fan_realized (H : presents (· ≤ 3) false R) (n : ℕ) :
    Fan R n (canonicalValue 3 (fanCode n)) := by
  obtain ⟨f,F,G⟩ := (orderThree_value_in H (fan_pattern (n := n))).1
  let x : Fin (size (fanCode n)) := ⟨0,by rw [fan_size]; omega⟩
  let y : Fin (size (fanCode n)) := ⟨1,by rw [fan_size]; omega⟩
  let j (i : ℕ) (h : i ≤ n) : Fin (size (fanCode n)) := ⟨i+2,by rw [fan_size]; omega⟩
  have B (i) (h : i ≤ n) : f (j 0 (Nat.zero_le _)) + (i : Ord) ≤ f (j i h) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr ((ih (by omega)).trans_lt (F.1
        (show i+2 < i+1+2 by omega)))
  obtain ⟨w,e⟩ := G.1
  refine ⟨f x,f y,f (j 0 (Nat.zero_le _)),F.1 (show 0 < 1 by decide),
    F.1 (show 1 < 2 by decide),?_,(B n le_rfl).trans (G.2 ⟨_,rfl⟩),?_⟩
  · exact F.2 3 le_rfl y _ ((fan_rel le_rfl (by simp [y]) (by simp [j])).mpr
      (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  rw [← e]
  exact F.2 1 (by decide) x w ((fan_rel (by decide) (by simp [x]) (fan_size ▸ w.isLt)).mpr
    (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))

#print axioms fan_pattern
#print axioms fan_le
#print axioms fan_realized

end
end LogicUnity.CrossRepo.Lineages
