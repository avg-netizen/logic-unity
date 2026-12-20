import LogicUnity.TrackA.RawBLP
import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive operations for the literal Qi calculus

These lemmas also cover failed calls. In particular an undefined
entry makes the entire mapped list undefined.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


theorem last : Primrec (List.getLast? : List A → Option A) :=
  (list_head?.comp list_reverse).of_eq fun _ => List.head?_reverse

theorem init : Primrec (List.dropLast : List A → List A) :=
  (list_take.comp (nat_sub.comp list_length (const 1)) Primrec.id).of_eq
    fun _ => List.dropLast_eq_take.symm

theorem head (d : A) : Primrec fun t : List A => t.headD d :=
  (option_getD.comp list_head? (const d)).of_eq fun t => by cases t <;> rfl

theorem contains [DecidableEq A] : PrimrecRel (fun t : List A => fun a => a ∈ t) :=
  (PrimrecRel.exists_mem_list (Primrec.eq (α:=A))).of_eq fun t a => by simp

theorem one {f : X → A} (h : Primrec f) : Primrec (fun x => [f x]) :=
  list_cons.comp h (const [])

theorem liftCons {f : X → Option A} {g : X → Option (List A)}
    (h : Primrec f) (u : Primrec g) :
    Primrec fun x => match f x, g x with
      | some a, some t => some (a::t)
      | _, _ => none := by
  have v : Primrec (fun x => (f x).bind fun a => (g x).map fun t => a::t) :=
    option_bind h (Primrec₂.mk (option_map (u.comp fst)
      (Primrec₂.mk (list_cons.comp (snd.comp fst) snd))))
  apply v.of_eq
  intro x
  cases f x <;> cases g x <;> rfl

theorem mapOpt {f : X → List A} {g : X → A → Option B}
    (h : Primrec f) (r : Primrec₂ g) : Primrec (fun x => optMap (g x) (f x)) := by
  have v := list_foldr h (const (some ([] : List B)))
    (liftCons (r.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  apply v.of_eq
  intro x
  induction f x with
  | nil => rfl
  | cons a t ih =>
    simp [optMap,ih]
    cases g x a <;> cases optMap (g x) t <;> rfl

theorem back : Primrec₂ fromEnd :=
  (list_getD 0).comp fst (nat_sub.comp (list_length.comp fst) snd)


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.last
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.init
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.contains
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.mapOpt
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.back
