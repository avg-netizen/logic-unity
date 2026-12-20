import LogicUnity.CrossRepo.BOPathPrimitiveCursor
import LogicUnity.CrossRepo.BOPathCompare

/-!
# Correctness and primitive recursion for the two-cursor comparison

The number of rounds is bounded by the sum of the input lengths.
The correspondence is an equality on all arguments, even dead walks.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open RawCallOrder

theorem stopped (n : ℕ) (b : Bool) : answer (step^[n] (stop b)) = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem firing (u v : Side) : step (stay u v) = fire u v := rfl

theorem machine (n : ℕ) (p q : Pat) (xs ys : Row) :
    answer (step^[n] (stay (p,xs) (q,ys))) = scan n p q xs ys := by
  induction n generalizing p q xs ys with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,firing,scan.eq_def]
    unfold fire
    dsimp only
    split
    · cases ys <;> simp [consume,stopped,ih]
    split
    · cases xs <;> simp [consume,stopped,ih]
    cases xs <;> cases ys <;> simp [consume,stopped,ih]

theorem compare_pr {n : X → ℕ} {p q : X → Pat} {xs ys : X → Row}
    (a : Primrec n) (b : Primrec p) (c : Primrec q) (d : Primrec xs) (e : Primrec ys) :
    Primrec fun z => scan (n z) (p z) (q z) (xs z) (ys z) := by
  have k := stay_pr.comp (b.pair d) (c.pair e)
  exact (answer_pr.comp (nat_iterate a k (step_pr.comp snd).to₂)).of_eq
    fun x => machine (n x) (p x) (q x) (xs x) (ys x)

theorem earlier_pr {p : X → Pat} {xs ys : X → Row}
    (u : Primrec p) (v : Primrec xs) (w : Primrec ys) :
    Primrec fun z => earlier (p z) (xs z) (ys z) :=
  compare_pr (nat_add.comp (list_length.comp v) (list_length.comp w)) u u v w


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.machine
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.compare_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.earlier_pr
