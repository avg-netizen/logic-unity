import LogicUnity.CrossRepo.BOPathPrimitiveMove
import LogicUnity.CrossRepo.RawCallOrder

/-!
# Primitive recursion of all raw choices

A tag represents the five clauses on arbitrary input lists, including
the deletion case. No appeal to accessibility or to ordinals is used.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open RawCallOrder

def tag : Case → ℕ
  | .zero => 0
  | .del => 1
  | .successor => 2
  | .limit => 3
  | .M => 4

def test (r : Row × ℕ) : ℕ :=
  if r.1.take 3 = [0,1,2] ∧ r.1.length = 6 ∧ r.2 = 3 then 3
  else if r.1.take 3 = [0,1,2] ∧ r.1.length = 5 then 2 else 4

theorem test_pr : Primrec test := by
  have p := Primrec.eq.comp (list_take.comp (const 3) (fst (α:=Row) (β:=ℕ)))
    (const [0,1,2])
  have n := list_length.comp (fst (α:=Row) (β:=ℕ))
  exact Primrec.ite (p.and ((Primrec.eq.comp n (const 6)).and (Primrec.eq.comp snd (const 3))))
    (const 3) (Primrec.ite (p.and (Primrec.eq.comp n (const 5))) (const 2) (const 4))

theorem kind_pr : Primrec (fun p => tag (kind p)) := by
  have v := option_getD.comp ((option_map₁ test_pr).comp last) (const 4)
  apply (Primrec.ite (Primrec.eq.comp list_length (const 2)) (const 0) v).of_eq
  intro p
  unfold kind
  by_cases z : p.length = 2
  · simp [z,tag]
  rw [if_neg z,if_neg z]
  cases p.getLast? with
  | none => rfl
  | some r =>
    rcases r with ⟨t,l⟩
    simp only [Option.map_some,Option.getD_some,test]
    split <;> first | rfl | split <;> rfl

theorem case_pr : Primrec (fun p => tag (LogicUnity.TrackA.Raw.case p)) := by
  apply (Primrec.ite (Primrec.eq.comp list_length (const 2)) (const 0)
    (Primrec.ite (Primrec.eq.comp copy (const none)) (const 1) kind_pr)).of_eq
  intro p
  unfold LogicUnity.TrackA.Raw.case
  split <;> first | rfl | split <;> rfl

theorem raw : Primrec₂ rawStep := by
  have u := case_pr.comp (fst (β:=ℕ))
  have d := Primrec.ite (Primrec.eq.comp u (const 4)) (move.comp fst)
    (option_some.comp (init.comp fst))
  have e := expansion.comp fst (nat_add.comp snd (const 1))
  have f := Primrec.ite (Primrec.eq.comp u (const 0)) (const none)
    (Primrec.ite (Primrec.eq.comp u (const 3)) e
      (Primrec.ite (Primrec.eq.comp snd (const 0)) d (const none)))
  apply f.to₂.of_eq
  intro p m
  unfold rawStep
  dsimp only
  cases LogicUnity.TrackA.Raw.case p <;> simp [tag]


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.test_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.kind_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.case_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.raw
