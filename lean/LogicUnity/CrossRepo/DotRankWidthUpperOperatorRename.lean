import LogicUnity.CrossRepo.PointerCoverEliminate

namespace LogicUnity.CrossRepo.DotRankWidthUpperOperatorRename
open Ordinal
open scoped Ordinal
open PointerCover.Stack Script
noncomputable section

/-- Substitute arbitrary external references and translate all internal
addresses by one common offset. External names may merge, but none may
merge with an internal cut. -/
def shiftOutside (a b : ℕ) (g : ℕ→ℕ) (p : ℕ) : ℕ :=
  if p < a then g p else b+(p-a)

theorem shiftOutside_internal {a b i : ℕ} {g : ℕ→ℕ} (L : a ≤ i) :
    shiftOutside a b g (i+1)=shiftOutside a b g i+1 := by
  unfold shiftOutside
  rw [if_neg (by omega),if_neg (by omega)]
  omega

theorem shiftOutside_cut {a b i : ℕ} {g : ℕ→ℕ} (L : a ≤ i)
    (H : ∀ p < a,g p < b) :
    ∀ p,shiftOutside a b g p=shiftOutside a b g i ↔ p=i := by
  intro p
  have E : shiftOutside a b g i=b+(i-a) := if_neg (not_lt.mpr L)
  rw [E]
  unfold shiftOutside
  by_cases P : p < a
  · rw [if_pos P]
    have F := H p P
    constructor <;> intro E <;> omega
  · rw [if_neg P]
    constructor <;> intro E <;> omega

/-- Equivariance at the level of the operator, not raw script syntax
(the script's loop exponents count constant letters, so syntactic
renaming of those letters is unnecessary and generally false). -/
theorem shifted_eval {X : Type 1} [PartialOrder X] [Flow X]
    {a b i : ℕ} {g : ℕ→ℕ} (L : a ≤ i)
    (H : ∀ p < a,g p < b) (w : List ℕ) (ρ : ℕ→X) :
    out ρ (shiftOutside a b g i) (w.map (shiftOutside a b g)) =
      out (ρ ∘ shiftOutside a b g) i w := by
  induction w generalizing X i with
  | nil => rfl
  | cons p w IH =>
    simp only [List.map_cons,out_cons]
    rw [←shiftOutside_internal (g:=g) (b:=b) L,IH (X:=Act X) (by omega) (liftAt (shiftOutside a b g i) ρ)]
    have E : (liftAt (shiftOutside a b g i) ρ) ∘ shiftOutside a b g =
      liftAt i (ρ ∘ shiftOutside a b g) := by
      funext p
      simp only [Function.comp_apply,liftAt]
      simp only [shiftOutside_cut L H p]
    rw [E]
    rfl

/-- A translated block is the same operator in every flow under the
renamed external environment. In particular its unweighted rank
expression is unchanged; surrounding actions, not the interior
loop shape, can alter its contribution. -/
theorem shifted_operator {X : Type 1} [PartialOrder X] [Flow X]
    {a b : ℕ} {g : ℕ→ℕ} (H : ∀ p < a,g p < b) (w : List ℕ) (ρ : ℕ→X) :
    out ρ b (w.map (shiftOutside a b g)) =
      out (ρ ∘ shiftOutside a b g) a w := by
  have E : shiftOutside a b g a=b := by simp [shiftOutside]
  calc
    _ = out ρ (shiftOutside a b g a) (w.map (shiftOutside a b g)) := by rw [E]
    _ = _ := shifted_eval (le_refl a) H w ρ

theorem shifted_size {a b : ℕ} {g : ℕ→ℕ} (H : ∀ p < a,g p < b) (w : List ℕ) :
    (read b (w.map (shiftOutside a b g))).size=(read a w).size := by
  rw [←eval_one,←eval_one]
  exact shifted_operator H w (fun _=> (1:K))

#print axioms shifted_operator
#print axioms shifted_size
end
end LogicUnity.CrossRepo.DotRankWidthUpperOperatorRename
