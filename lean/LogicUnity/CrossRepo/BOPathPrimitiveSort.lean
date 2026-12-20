import LogicUnity.CrossRepo.BOPathPrimitiveLists

/-!
# The finite table used in row completion
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


theorem span : Primrec₂ (fun s n : ℕ => List.range' s n) := by
  have v : Primrec (fun p : ℕ × ℕ => (List.range p.2).map (p.1 + ·)) :=
    list_map (list_range.comp snd) (nat_add.comp (fst.comp fst) snd).to₂
  exact v.to₂.of_eq fun _ _ => List.range'_eq_map_range.symm

theorem place : Primrec₂ (List.orderedInsert ((· ≤ ·) : ℕ → ℕ → Prop)) := by
  have a : Primrec (fun q : (ℕ × Row) × ℕ × Row × Row => q.1.1) := fst.comp fst
  have b : Primrec (fun q : (ℕ × Row) × ℕ × Row × Row => q.2.1) := fst.comp snd
  have r := Primrec.ite (nat_le.comp a b)
    (list_cons.comp a (list_cons.comp b (fst.comp (snd.comp snd))))
    (list_cons.comp b (snd.comp (snd.comp snd)))
  have u := list_rec (snd (α:=ℕ) (β:=Row)) (one fst) r.to₂
  apply u.to₂.of_eq
  intro x t
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.orderedInsert_cons]
    split <;> simp_all

theorem sorted : Primrec (fun s : Row => s.insertionSort (· ≤ ·)) :=
  list_foldr Primrec.id (const []) (Primrec.comp place snd).to₂

theorem suitable_pr : Primrec suitable :=
  Primrec.and.comp (nat_lt.decide.comp (const 3) list_length)
    (Primrec.beq.comp (nat_mod.comp list_length (const 2)) (const 1))


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.span
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.place
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.sorted
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.suitable_pr
