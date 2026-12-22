import LogicUnity.CrossRepo.PointerCoverParseLabels

/-!
# The least positive move cost and the effect of changing the base
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}

theorem factor_size : factorRows.length = 5 := by decide

theorem factor_front (T : ℕ → Pat) (p : Mixed) : ∃ W, p.rows T = factorRows ++ W := by
  induction p generalizing T with
  | seed => exact ⟨[],(List.append_nil _).symm⟩
  | raise p ih => exact ih (largeRows T)
  | move p q d kids w a _ _ =>
    obtain ⟨W,h⟩ := a T
    rw [following_eq,assemble,firstRows,h,List.append_assoc,List.append_assoc]
    exact ⟨_,rfl⟩

theorem prefix_take (T : ℕ → Pat) (p : Mixed) :
    (p.rows T).take 5 = factorRows := by
  obtain ⟨_,h⟩ := factor_front T p
  rw [h,← factor_size,List.take_left]

theorem rows_bound (T : ℕ → Pat) (p : Mixed) : 5 ≤ (p.rows T).length := by
  obtain ⟨_,h⟩ := factor_front T p
  rw [h,List.length_append,factor_size]
  omega

theorem large_length (T : ℕ → Pat) (j : ℕ) :
    (largeRows T j).length = (T j).length + 6 := by
  simp [largeRows,capStep,movePosition,Product.attach,atBlock,extendBy,pairAt,placed,relabel,arityPair]

theorem shift_five (g : Product.Segment T) (h : 4 < j) :
    T j = liftAt 5 (j-5) (T 5) := by
  rw [g.shift 5 (by decide) 5 (by decide) le_rfl,Nat.add_sub_of_le h]

theorem const_length (g : Product.Segment T) (h : 4 < j) :
    (T j).length = (T 5).length := by
  rw [shift_five g h,lift_len]

theorem beyond (g : Product.Segment T) (p : Mixed) (h : p.rows T ≠ factorRows) :
    (T 5).length + 19 ≤ (p.rows T).length := by
  induction p generalizing T with
  | seed => exact (h rfl).elim
  | raise p ih =>
    have v := ih (T := largeRows T) g.movePosition.cap h
    rw [large_length] at v
    rw [Mixed.rows]
    omega
  | move p q d kids w _ _ _ =>
    have j := rows_bound T p
    have k := rows_bound T q
    rw [following_eq,assemble,List.length_append,start_len,
      const_length g (slot_gt (show 0 < (p.rows T).length by omega))]
    omega

theorem shortest (g : Product.Segment T) :
    (Mixed.rows T (.move .seed .seed 0 Fin.elim0 [])).length = (T 5).length + 19 := by
  rw [following_eq,assemble,List.length_append,start_len,
    const_length g (slot_gt (by rw [Mixed.rows,factor_size]; decide))]
  simp only [events,List.map_nil,stream,List.length_nil,Mixed.rows,factor_size]
  omega

#print axioms prefix_take
#print axioms large_length
#print axioms const_length
#print axioms beyond
#print axioms shortest

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
