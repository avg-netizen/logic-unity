import LogicUnity.CrossRepo.HeightWilkenTracePlay

namespace LogicUnity.CrossRepo.HeightWilkenTrace

/-!
# Ranked words along paths

A skipped vertex must leave the surrounding anchors of the next
requested vertex intact. At a matched vertex, the complete portions
to either side are compared by their own order.
-/

universe u
variable {α : Type u}

/-- Bounded labels are imposed separately, to allow taking suffixes or
comparing blocks at a higher minimum rank. -/
inductive Gap (E : α → α → Prop) : List (ℕ × α) → List (ℕ × α) → Prop
  | nil {ys : List (ℕ × α)} : Gap E [] ys
  | skip {k l : ℕ} {a b : α} {xs ys : List (ℕ × α)} :
      k ≤ l → Gap E ((k,a)::xs) ys → Gap E ((k,a)::xs) ((l,b)::ys)
  | take {k : ℕ} {a b : α} {xs ys : List (ℕ × α)} :
      E a b → Gap E xs ys → Gap E ((k,a)::xs) ((k,b)::ys)

def Alphabet (N : ℕ) (S : Set α) : Set (List (ℕ × α)) :=
  {xs | ∀ p ∈ xs, p.1 < N ∧ p.2 ∈ S}

theorem Alphabet.tail {N : ℕ} {S : Set α} {p : ℕ × α} {xs : List (ℕ × α)}
    (h : p::xs ∈ Alphabet N S) : xs ∈ Alphabet N S :=
  fun _ g => h _ (List.mem_cons_of_mem _ g)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Alphabet.tail
