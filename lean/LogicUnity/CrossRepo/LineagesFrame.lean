import LogicUnity.CrossRepo.LineagesTower

/-!
# Adding a first-row root to an arbitrary valid three-row code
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
open RnKappaRecursion
variable {α β γ ξ η : Ord}
set_option maxHeartbeats 1400000

def frame (c : ℕ) : ℕ := encodeMatrix 3 (size c+1) (fun k i j =>
  if i = 0 then decide (j = 0 ∨ k = 1) else
    if j = 0 then false else rawRowBit c k (i-1) (j-1))

theorem frame_size : size (frame c) = size c+1 := size_encodeMatrix ..

theorem frame_rows (a : k ≤ 3) (p : i < size c) (q : j < size c) :
    rel (frame c) k (i+1) (j+1) ↔ rel c k i j := by
  rcases Nat.eq_zero_or_pos k with rfl|s
  · change i+1 ≤ j+1 ↔ i ≤ j; omega
  rw [frame,rel_encodeMatrix _ _ _ s a (by omega) (by omega)]
  simpa using rawRowBit_spec c k i j s.ne'

theorem frame_first (a : k ≤ 3) (p : j < size c+1) :
    rel (frame c) k 0 j ↔ j = 0 ∨ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|s
  · change 0 ≤ j ↔ _; omega
  rw [frame,rel_encodeMatrix _ _ _ s a (by omega) p]
  change decide (j = 0 ∨ k = 1) = true ↔ _
  rw [decide_eq_true_eq]
  omega

theorem frame_back (a : k ≤ 3) (p : i < size c) :
    ¬ rel (frame c) k (i+1) 0 := by
  rcases Nat.eq_zero_or_pos k with rfl|s
  · change ¬ i+1 ≤ 0; omega
  rw [frame,rel_encodeMatrix _ _ _ s a (by omega) (by omega)]
  simp

theorem frame_pattern (P : pattern 3 c) : pattern 3 (frame c) := by
  refine ⟨by rw [frame_size];omega,?_⟩
  intro k h x i y j z l
  rw [frame_size] at i j l
  have p := Nat.le_of_lt h
  have B (x y) (s : x < size c+1) (t : y < size c+1) :
      rel (frame c) (k+1) x x ∧ (rel (frame c) (k+1) x y → rel (frame c) k x y) := by
    cases x with
    | zero =>
      rw [frame_first h s,frame_first h t,frame_first p t]
      omega
    | succ x =>
      have r := Nat.lt_of_succ_lt_succ s
      rw [frame_rows h r r]
      refine ⟨(P.2 k h x r x r x r).1,?_⟩
      cases y with
      | zero => exact fun e => (frame_back h r e).elim
      | succ y =>
        have u := Nat.lt_of_succ_lt_succ t
        rw [frame_rows h r u,frame_rows p r u]
        exact (P.2 k h x r y u y u).2.1
  refine ⟨(B x y i j).1,(B x y i j).2,?_⟩
  cases x with
  | zero =>
    rw [frame_first h j,frame_first p j,frame_first h l]
    constructor
    · rintro (rfl|e) z'
      · exact (frame_first h l).mp z'
      exact Or.inr e
    · intro a b d
      rcases d with rfl|d
      · cases y with
        | zero => exact Or.inl rfl
        | succ y => exact (frame_back p (Nat.lt_of_succ_lt_succ j) b).elim
      exact Or.inr d
  | succ x =>
    have r := Nat.lt_of_succ_lt_succ i
    cases y with
    | zero => exact ⟨fun e => (frame_back h r e).elim,fun e => (frame_back p r e).elim⟩
    | succ y =>
      have t := Nat.lt_of_succ_lt_succ j
      cases z with
      | zero => exact ⟨fun _ e => (frame_back h t e).elim,fun _ e => (frame_back p t e).elim⟩
      | succ z =>
        have u := Nat.lt_of_succ_lt_succ l
        simp only [frame_rows h r t,frame_rows h t u,frame_rows h r u,frame_rows p r t,frame_rows p t u]
        exact (P.2 k h x r y t z u).2.2

def Inside (R : Rows) (c : ℕ) (x z : Ord) : Prop := R 1 x z ∧
  ∃ f, covers R 3 c f ∧ ∀ i, x < f i ∧ f i ≤ z

theorem frame_inside (H : presents (· ≤ 3) false R) (P : pattern 3 c) :
    ∃ x, Inside R c x (canonicalValue 3 (frame c)) := by
  obtain ⟨f,F,U⟩ := (orderThree_value_in H (frame_pattern P)).1
  obtain ⟨w,e⟩ := U.1
  let o : Fin (size (frame c)) := ⟨0,by rw [frame_size]; omega⟩
  let h (i : Fin (size c)) : Fin (size (frame c)) := ⟨i.val+1,by rw [frame_size];omega⟩
  refine ⟨f o,?_,f ∘ h,⟨fun _ _ l => F.1 (Nat.succ_lt_succ l),?_⟩,fun i =>
    ⟨F.1 (show o < h i from Nat.zero_lt_succ _),U.2 ⟨_,rfl⟩⟩⟩
  · rw [← e]
    exact F.2 1 (by decide) o w ((frame_first (by decide) (frame_size ▸ w.isLt)).mpr (Or.inr le_rfl))
  exact fun k u i j e => F.2 k u _ _ ((frame_rows u i.isLt j.isLt).mpr e)

#print axioms frame_pattern
#print axioms frame_inside

end
end LogicUnity.CrossRepo.Lineages
