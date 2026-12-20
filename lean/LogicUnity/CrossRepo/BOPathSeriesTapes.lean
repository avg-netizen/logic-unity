import LogicUnity.CrossRepo.BOPathAboveSupremum
import LogicUnity.CrossRepo.BOPathPrimitiveCalculus

/-!
# Generating the nested family by primitive recursion

One iteration appends the pointer at the current position and
stores this position as the next target.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open Above (tape climb push point)

def turn (z : Pat × ℕ) := (push z.1 z.2,point z.1)

theorem point_pr : Primrec point :=
  Primrec.succ.comp (list_length.comp (list_append.comp (const base) Primrec.id))

theorem entry_pr : Primrec₂ nodeRow := by
  have tail : Primrec (fun z : ℕ × ℕ => [z.2,z.2+1]) :=
    list_cons.comp snd (Primitive.one (Primrec.succ.comp snd))
  have p := Primrec.ite (Primrec.eq.comp fst (const 0))
    ((list_append.comp (const [0,1,2]) tail).pair (const 2))
    ((list_append.comp (const [0,1,2]) (list_cons.comp fst tail)).pair (const 3))
  apply p.to₂.of_eq
  intro i j
  by_cases h : i = 0 <;> simp [nodeRow,h]

theorem turn_pr : Primrec turn :=
  (list_append.comp fst (Primitive.one (entry_pr.comp snd (point_pr.comp fst)))).pair
    (point_pr.comp fst)

theorem count (n : ℕ) (z : Pat × ℕ) :
    (turn^[n] z).1 = climb z.1 z.2 n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih]; rfl

theorem tape_pr : Primrec tape := by
  have h := fst.comp (nat_iterate (Primrec.id (α:=ℕ))
    (const (BOLiteralRankAlternatives.gainBody,3)) (turn_pr.comp snd).to₂)
  exact (list_append.comp (const base) h).of_eq fun n => by rw [count]; rfl


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.point_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.entry_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.turn_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.count
#print axioms LogicUnity.CrossRepo.BOPath.Series.tape_pr
