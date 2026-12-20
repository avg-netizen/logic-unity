import LogicUnity.CrossRepo.BOPathPrimitiveLists

/-!
# Primitive recursion for the predecessor chain

Keep the current point and the reversed visited prefix in an accumulator.
Once the running point is small enough, further iterations do nothing.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


def advance (p : Pat) (low : ℕ) (q : ℕ × Row) : ℕ × Row :=
  if low < q.1 then (fromEnd (p.getD (q.1 - 1) ([],0)).1 3, q.1 :: q.2) else q

def finish (q : ℕ × Row) := q.2.reverse ++ [q.1]

theorem run (p : Pat) (low n x : ℕ) (t : Row) :
    finish ((advance p low)^[n] (x,t)) = t.reverse ++ chainXs p low n x := by
  induction n generalizing x t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,chainXs]
    by_cases h : low < x
    · simp [advance,h,ih]
    · have e : chainXs p low n x = [x] := by cases n <;> simp [chainXs,h]
      simp [advance,h,ih,e]

theorem advance_pr {p : X → Pat} {l : X → ℕ} {q : X → ℕ × Row}
    (u : Primrec p) (v : Primrec l) (w : Primrec q) :
    Primrec (fun z => advance (p z) (l z) (q z)) := by
  have a := fst.comp w
  have b := (list_getD (([],0) : Row × ℕ)).comp u (nat_sub.comp a (const 1))
  exact Primrec.ite (nat_lt.comp v a)
    ((back.comp (fst.comp b) (const 3)).pair (list_cons.comp a (snd.comp w))) w

theorem finish_pr : Primrec finish :=
  list_append.comp (list_reverse.comp snd) (one fst)

theorem chain {p : X → Pat} {l n x : X → ℕ}
    (u : Primrec p) (v : Primrec l) (a : Primrec n) (b : Primrec x) :
    Primrec (fun z => chainXs (p z) (l z) (n z) (x z)) := by
  have st := advance_pr (u.comp (fst (β:=ℕ × Row))) (v.comp fst) snd
  have f := finish_pr.comp (nat_iterate a (b.pair (const ([] : Row))) st.to₂)
  apply f.of_eq
  intro z
  exact (run (p z) (l z) (n z) (x z) []).trans (List.nil_append _)


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.run
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.advance_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.chain
