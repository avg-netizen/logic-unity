import LogicUnity.CrossRepo.LineagesFit

/-!
# Removing the possible new first-row root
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

/-- The facts about a rooted interval used by the numerical test. -/
structure Rooted (R : Rows) (L d : Ord) : Prop where
  H : presents (· ≤ 3) false R
  carry : 1 + d = d
  reach : R 1 L (L+d)
  stop : ∀ y, L < y → ¬ R 2 L y
  inside : ∀ y ≤ d, ∀ k ≤ 3, ∀ x, R k (Order.succ L+x) (Order.succ L+y) ↔ R k x y

def Light (c : ℕ) := ∀ j, j < size c → 0 < j → ¬ rel c 2 0 j

theorem drop_shift (D : Rooted R L d)
    {f : Fin (size c) → Ord} (F : covers (tailRows R L) 3 c f)
    (U : ∀ i, f i ≤ d) (Z : ∀ i, 0 < f i) :
    FirstArenaFit R d c := by
  let g (i : Fin (size c)) := f i - 1
  have E (i) : Order.succ L + g i = L + f i :=
    one_offset (Z i) _
  have l (i) : g i ≤ d := (Ordinal.sub_le_self _ _).trans (U i)
  refine ⟨g,⟨?_,?_⟩,l⟩
  · intro i j h
    apply (add_lt_add_iff_left (Order.succ L)).mp
    rw [E,E]
    exact (isNormal_add_right _).strictMono (F.1 h)
  · intro k r i j h
    apply (D.inside _ (l j) k r _).mp
    rw [E,E]
    exact F.2 k r i j h

theorem drop_first (D : Rooted R L d)
    (P : pattern 3 c) (W : FirstArenaFit (tailRows R L) d c) :
    FirstArenaFit R d c ∨
      Light c ∧ FirstArenaFit R d (suffixCode 3 c 1) := by
  obtain ⟨f,F,U⟩ := W
  let i : Fin (size c) := ⟨0,P.1⟩
  rcases (zero_le : 0 ≤ f i).eq_or_lt with e|e
  · have Z (j : Fin (size c)) (v : 0 < j.val) : 0 < f j := e.trans_lt (F.1 (show i < j from v))
    refine Or.inr ⟨?_,?_⟩
    · intro j h p r
      let z : Fin (size c) := ⟨j,h⟩
      have V := F.2 2 (by decide) i z r
      unfold tailRows at V
      rw [← e,add_zero] at V
      exact D.stop _ (lt_add_of_pos_right _ (Z z p)) V
    obtain ⟨g,G,T⟩ := intervalCode_cover_restrict (by have := P.1;omega : 1+(size c-1) ≤ size c) F
    refine drop_shift D G ?_ ?_
    · intro j
      obtain ⟨h,u⟩ := T j
      rw [u]; exact U _
    · intro j
      obtain ⟨h,u⟩ := T j
      rw [u]; exact Z _ (show 0 < 1 + j.val by omega)
  exact Or.inl (drop_shift D F U (fun j => e.trans_le
    (F.1.monotone (show i ≤ j from Nat.zero_le _))))

theorem insert_shift (D : Rooted R L d)
    (W : FirstArenaFit R d c) :
    ∃ f, covers (tailRows R L) 3 c f ∧
      ∀ i, 0 < f i ∧ f i ≤ d := by
  obtain ⟨f,F,U⟩ := W
  refine ⟨fun i => 1+f i,⟨(isNormal_add_right _).strictMono.comp F.1,?_⟩,fun i =>
    ⟨zero_lt_one.trans_le le_self_add,((isNormal_add_right _).monotone
      (U i)).trans_eq (D.carry)⟩⟩
  intro k r i j e
  unfold tailRows
  rw [← add_assoc,← add_assoc,← Order.succ_eq_add_one]
  exact (D.inside _ (U j) k r _).mpr (F.2 k r i j e)

#print axioms drop_first
#print axioms insert_shift

end
end LogicUnity.CrossRepo.Lineages
