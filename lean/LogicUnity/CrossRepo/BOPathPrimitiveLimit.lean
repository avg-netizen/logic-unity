import LogicUnity.CrossRepo.BOPathPrimitiveCopy

/-!
# All positive limit choices are primitive recursive

Failures are absorbing in the option-valued iteration. The argument
is uniform in the requested index and in the starting tape.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


theorem appendCopy : Primrec₂ Estep := by
  have n : Primrec fun p : ℕ × Pat => p.2.length := list_length.comp snd
  have row := list_cons.comp (fst (α:=ℕ) (β:=Pat))
    (list_cons.comp (nat_add.comp n (const 1)) (one (nat_add.comp n (const 2))))
  exact copy.comp (list_append.comp snd (one (row.pair (const 1))))

def turn (a : ℕ) (q : Option Pat) := q.bind (Estep a)

theorem iterate_none (a m : ℕ) : (turn a)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ n ih => exact (Function.iterate_succ_apply ..).trans ih

theorem iterate_some (a m : ℕ) (q : Pat) :
    (turn a)^[m] (some q) = Eiter a m q := by
  induction m generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Eiter]
    change (turn a)^[n] (Estep a q) = _
    cases Estep a q with
    | none => exact iterate_none a n
    | some r => exact ih r

theorem turn_pr : Primrec₂ turn :=
  option_bind snd (appendCopy.comp (fst.comp fst) snd).to₂

theorem repeatCopy {a m : X → ℕ} {p : X → Pat}
    (u : Primrec a) (v : Primrec m) (r : Primrec p) :
    Primrec fun z => Eiter (a z) (m z) (p z) :=
  (nat_iterate v (option_some.comp r) (turn_pr.comp (u.comp fst) snd).to₂).of_eq
    fun x => iterate_some (a x) (m x) (p x)

theorem expansion : Primrec₂ E := by
  have h : Primrec (fun z : Pat × ℕ => z.1.getLast?.bind (fun r =>
      Eiter (fromEnd r.1 3) z.2 z.1.dropLast)) :=
    option_bind (last.comp fst)
      (repeatCopy (back.comp (fst.comp snd) (const 3)) (snd.comp fst)
        (init.comp (fst.comp fst))).to₂
  apply h.to₂.of_eq
  intro p m
  unfold E
  cases p.getLast? <;> rfl


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.appendCopy
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.iterate_some
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.repeatCopy
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.expansion
