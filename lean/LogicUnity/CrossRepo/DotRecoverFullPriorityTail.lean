import LogicUnity.CrossRepo.DotRecoverFullAnchorTransport
import LogicUnity.CrossRepo.DotRecoverFullPriorityLex
namespace LogicUnity.CrossRepo.DotRecoverFullPriorityTail
open Function DotRecoverFullPriority DotRecoverFullAnchor DotRecoverFullAnchorTransport
variable {n : ℕ}

noncomputable def pull (p i : Fin (n+1)) (H : i≠p) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq H)

theorem pull_ok (p i : Fin (n+1)) (H : i≠p) : p.succAbove (pull p i H)=i :=
  Classical.choose_spec (Fin.exists_succAbove_eq H)

noncomputable def drop (p : Fin (n+1)) (l : List (Fin (n+1))) : List (Fin n) :=
  l.filterMap (fun i=>if H : i≠p then some (pull p i H) else none)

theorem map_drop (p : Fin (n+1)) (l : List (Fin (n+1))) (H : p∉l) :
    (drop p l).map p.succAbove=l := by
  induction l with
  | nil => rfl
  | cons i l IH =>
    have Ne : i≠p := fun E=>H (E▸List.mem_cons_self)
    have N : p∉l := fun M=>H (List.mem_cons_of_mem _ M)
    simp only [drop,List.filterMap_cons,dif_pos Ne,List.map_cons,pull_ok]
    exact congrArg (List.cons i) (IH N)

theorem drop_nodup (p : Fin (n+1)) (l : List (Fin (n+1))) (H : (p::l).Nodup) :
    (drop p l).Nodup := by
  obtain ⟨N,L⟩:=List.nodup_cons.mp H
  have E := map_drop p l N
  exact List.Nodup.of_map p.succAbove (E.symm ▸ L)

theorem drop_all (p : Fin (n+1)) (l : List (Fin (n+1)))
    (H : (p::l).Nodup) (A : ∀ j,j∈p::l) (i : Fin n) : i∈drop p l := by
  have K := A (p.succAbove i)
  have M : p.succAbove i∈l := (List.mem_cons.mp K).resolve_left (Fin.succAbove_ne p i)
  have E := map_drop p l (List.nodup_cons.mp H).1
  rw [←E] at M
  obtain ⟨j,J,F⟩:=List.mem_map.mp M
  rwa [Fin.succAbove_right_injective F] at J

/-- Lexicographic order is unchanged when corresponding coordinate
values are transformed by an arbitrary strictly increasing map,
even if that map is different at every coordinate. -/
theorem lex_transform {ι : Type*} {l : List ι} {a b : ι→ℚ}
    (f : ι→ℚ→ℚ) (F : ∀ j,StrictMono (f j)) :
    lexG (l.map (fun j=>f j (a j))) (l.map (fun j=>f j (b j))) ↔
      lexG (l.map a) (l.map b) := by
  induction l with
  | nil => rfl
  | cons j l IH =>
    simp only [List.map_cons,lexG,IH,(F j).lt_iff_lt,(F j).injective.eq_iff]

/-- Dropping an equal primary coordinate leaves exactly the
residual priority order, even when that coordinate is not the
first physical field in the tuple. -/
theorem expand_lex (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ)
    (l : List (Fin (n+1))) (H : (p::l).Nodup) (a b : Fin n→ℚ) :
    lexG ((p::l).map (expand w p r a)) ((p::l).map (expand w p r b)) ↔
      lexG ((drop p l).map a) ((drop p l).map b) := by
  simp only [List.map_cons,expand_self,lexG,lt_irrefl,false_or,true_and]
  have M := map_drop p l (List.nodup_cons.mp H).1
  have L : l.map (expand w p r a)=(drop p l).map (fun j=>coordinate w p r j (a j)) := by
    conv_lhs => rw [←M,List.map_map]
    congr 1
    funext j
    exact expand_other w p r a j
  have R : l.map (expand w p r b)=(drop p l).map (fun j=>coordinate w p r j (b j)) := by
    conv_lhs => rw [←M,List.map_map]
    congr 1
    funext j
    exact expand_other w p r b j
  rw [L,R]
  exact lex_transform (coordinate w p r) (fun j=>coordinate_mono w p r j)

#print axioms map_drop
#print axioms drop_nodup
#print axioms drop_all
#print axioms lex_transform
#print axioms expand_lex
end LogicUnity.CrossRepo.DotRecoverFullPriorityTail
