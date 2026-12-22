import LogicUnity.CrossRepo.PointerCoverLayout

/-!
# Variable block widths transport both ends of each address
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {o : ℕ}

theorem width_shift (D : ℕ → Pat) (d : ℕ) (l : d ≤ a) (n : ℕ) (w : Word) :
    width D d (w.map (sh a n)) = width D d w := by
  rw [width,List.map_map,width]
  congr 1
  apply List.map_congr_left
  intro p _
  dsimp only [Function.comp,sh,cost]
  split_ifs <;> first | rfl | omega

theorem width_before (h : Full d D) (l : i < w.length) :
    width D d (w.take i) < width D d w := by
  have v := width_pos (w:=w.drop i) h (by rw [List.length_drop];omega)
  have e := width_cat D d (w.take i) (w.drop i)
  rw [List.take_append_drop] at e
  omega

theorem addr_shift (h : Full d D) (s u t : Word) (p : ℕ) (l : d ≤ p) :
    addr o D d ((s++u) ++ t.map (sh (d+s.length) u.length)) (sh (d+s.length) u.length p) =
    sh (o+width D d s) (width D d u) (addr o D d (s++t) p) := by
  by_cases b : p < d+s.length
  · have v : p-d < s.length := by omega
    have y := width_before h v
    rw [show sh (d+s.length) u.length p = p from if_pos b,addr,addr,
      List.append_assoc,List.take_append_of_le_length v.le,List.take_append_of_le_length v.le]
    exact (if_pos (by omega : o+width D d (s.take (p-d)) < o+width D d s)).symm
  have a : s.length ≤ p-d := by omega
  have k : (s++u).length ≤ p+u.length-d := by simp only [List.length_append];omega
  rw [show sh (d+s.length) u.length p=p+u.length from if_neg b,addr,addr,
      List.take_append,List.take_of_length_le k,← List.map_take,width_cat,
      width_shift _ _ (by omega),List.take_append,List.take_of_length_le a,
      width_cat,width_cat,List.length_append,
      show p+u.length-d-(s.length+u.length)=p-d-s.length by omega]
  unfold sh
  split <;>omega

theorem lift_atom (D : Pat) (s i n : ℕ) (l : s ≤ i) :
    BOPath.Above.liftAt (o+s) n (BOPath.Above.liftAt o i D) = BOPath.Above.liftAt o (i+n) D := by
  simp only [BOPath.Above.liftAt,List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp,sh]
  split_ifs <;>omega

theorem emit_shift (h : Full d D) (g : 3 ≤ o) (s u t : Word) (p : ℕ) :
    emit o D d ((s++u) ++ t.map (sh (d+s.length) u.length)) (sh (d+s.length) u.length p) =
    BOPath.Above.liftAt (o+width D d s) (width D d u) (emit o D d (s++t) p) := by
  have c : width D d ((s++u) ++ t.map (sh (d+s.length) u.length)) =
      width D d (s++t) + width D d u := by
    rw [width_cat,width_shift _ _ (by omega),width_cat,width_cat];omega
  have l : width D d s ≤ width D d (s++t) := by rw [width_cat];omega
  by_cases q : p < d
  · rw [show sh (d+s.length) u.length p=p from if_pos (by omega),
      emit,if_pos q,c,emit,if_pos q,lift_atom _ _ _ _ l]
  have z : ¬sh (d+s.length) u.length p < d := by unfold sh;split <;>omega
  rw [emit,if_neg z,c,emit,if_neg q,
    lift_row (by omega) (by unfold addr;omega) (by omega),addr_shift h _ _ _ _ (by omega),
    Nat.add_assoc]

#print axioms width_before
#print axioms addr_shift
#print axioms emit_shift

end
end LogicUnity.CrossRepo.PointerCover.Stack
