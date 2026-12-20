import LogicUnity.CrossRepo.BOPathSingleton
import Mathlib.Computability.Primrec.Basic

/-!
# Primitive recursive growth of a cut-free bound

This result concerns the numeric output map alone. It is total even
on arbitrary numbers, with a proof-theoretic guarantee on valid inputs.
It needs only two predecessor projections, a maximum and arithmetic.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open CarlsonRankedBetaCalculus

def slot (i : ℕ) := i.pred.unpair.1

theorem slot_eq (i : ℕ) : slot i = (pathOf i).headD 0 := by
  cases i with
  | zero => simp [slot,pathOf]
  | succ i => simp [slot,pathOf]

def output (i j : ℕ) :=
  let k := max (slot i) (slot j) + 3
  k*k + k + 1

theorem slot_primitive : Primrec slot :=
  Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)

theorem output_primitive : Primrec₂ output := by
  have k : Primrec (fun p : ℕ × ℕ => max (slot p.1) (slot p.2) + 3) :=
    Primrec.nat_add.comp
      (Primrec.nat_max.comp (slot_primitive.comp Primrec.fst) (slot_primitive.comp Primrec.snd))
      (Primrec.const _)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp k k) k)
    (Primrec.const _)

theorem output_eq (c d : Code) : output c.num d.num = (c.ceiling d).num := by
  unfold output
  rw [slot_eq,slot_eq,Code.ceiling,Code.atStep_num,number_one]
  rfl

theorem output_correct (c d : Code) :
    eliminateAt c.num d.num = some (output c.num d.num) ∧
    ∃ t : valid (output c.num d.num) = true, ∀ Γ : Sequent, proves d.val Γ c →
      Derivable (onCodes (CInf ∅)) (Γ,⟨output c.num d.num,t⟩) := by
  rw [output_eq]
  exact ⟨(transferred c d).1,(c.ceiling d).ok,(transferred c d).2.2.2⟩


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.slot_eq
#print axioms LogicUnity.CrossRepo.BOPath.Notation.output_primitive
#print axioms LogicUnity.CrossRepo.BOPath.Notation.output_eq
#print axioms LogicUnity.CrossRepo.BOPath.Notation.output_correct
