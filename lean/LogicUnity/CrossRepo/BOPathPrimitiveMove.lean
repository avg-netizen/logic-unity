import LogicUnity.CrossRepo.BOPathPrimitiveTable
import LogicUnity.CrossRepo.BOPathPrimitiveLimit

/-!
# The actual completion move on an arbitrary tape

The indices are selected once on the copied tape. The ordered table
operations then run on the accumulating tape.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


theorem filterWith {f : X → List A} {p : X → A → Bool} (u : Primrec f)
    (v : Primrec₂ p) : Primrec (fun x => (f x).filter (p x)) := by
  have q := Primrec.ite (Primrec.eq.comp (Primrec.comp v (Primrec.id (α:=X × A))) (const true))
    (option_some.comp snd) (const none)
  apply (listFilterMap u q.to₂).of_eq
  intro x
  induction f x with
  | nil => rfl
  | cons a t ih =>
    dsimp [id] at ih ⊢
    cases e : p x a <;> simp [e,ih]

theorem chosen : Primrec (fun q : Pat =>
    (List.range q.length).reverse.filter (fun k => suitable (q.getD k ([],0)).1)) :=
  filterWith (list_reverse.comp (list_range.comp list_length))
    (suitable_pr.comp (fst.comp ((list_getD (([],0):Row × ℕ)).comp fst snd))).to₂

theorem complete : Primrec (fun q : Pat =>
    ((List.range q.length).reverse.filter (fun k => suitable (q.getD k ([],0)).1)).foldl
      (fun acc k => fullcomp acc (k + 1)) q) :=
  list_foldl chosen Primrec.id
    (full.comp (fst.comp snd) (nat_add.comp (snd.comp snd) (const 1))).to₂

theorem move : Primrec M := (option_map₁ complete).comp copy


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.filterWith
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.chosen
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.complete
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.move
