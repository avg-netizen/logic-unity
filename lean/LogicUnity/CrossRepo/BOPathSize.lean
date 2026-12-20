import LogicUnity.CrossRepo.DotConeDescentLeaf
import LogicUnity.CrossRepo.ConeDownJointStackWitness

/-!
# Length at a raw call

Above the two initial rows a successful ordinary copy replaces
one row with a nonempty interval. Completion only lengthens it.
At a limit the lengths of successive approximants strictly increase.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}

open DotConeDescent (anchor E_adjacent_copy E_prefix_at)
open RawPersistentPrefix (expansion_preserves)

theorem copied_length (v : Valid P) (e : copied P = some Q) : P.length ≤ Q.length := by
  unfold copied at e
  split at e
  · contradiction
  rename_i len
  have size : 2 < P.length := by have := v.base_len; omega
  cases endR : P.getLast? with
  | none => simp [endR] at e
  | some r =>
    obtain ⟨t,l⟩ := r
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at endR
    have tag := v.rows (P.length-1) (by omega)
    rw [Option.some.inj endR,show P.length-1+1=P.length by omega] at tag
    simp only [List.getLast?_eq_getElem?] at e
    rw [List.getElem?_eq_getElem (by omega)] at e
    simp only [Option.some.inj endR] at e
    have eq := (copiedWith_valid v size tag e).2
    have lt := (cuts tag).1
    omega

theorem comp_length (P : Pat) (i : ℕ) (xs : List ℕ) : P.length ≤ (comp P (i+1) xs).length := by
  unfold comp
  simp only [Nat.add_sub_cancel]
  split
  · exact le_rfl
  split
  · exact le_rfl
  rename_i r h
  have hi := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,
    List.length_singleton,List.length_drop]
  omega

theorem fullcomp_length (P : Pat) (i : ℕ) : P.length ≤ (fullcomp P (i+1)).length := by
  unfold fullcomp
  split
  · exact le_rfl
  exact comp_length _ _ _

theorem fold_length (P : Pat) (xs : List ℕ) :
    P.length ≤ (xs.foldl (fun acc k => fullcomp acc (k+1)) P).length := by
  induction xs generalizing P with
  | nil => exact le_rfl
  | cons i xs ih => exact (fullcomp_length P i).trans (ih _)

theorem move_length (v : Valid P) (e : M P = some Q) : P.length ≤ Q.length := by
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (copied_length v cp).trans (fold_length _ _)

theorem longer (v : Valid P) (tag : Raw.case P = .limit)
    (e : E P m = some Q) (d : E P (m+1) = some R) : Q.length < R.length := by
  obtain ⟨r,t,p,l⟩ := limit_terminal v tag
  have h := E_adjacent_copy e d
  have vv : Valid Q := by
    obtain ⟨q,eq,w⟩ := limit_E_total v tag m
    exact Option.some.inj (eq.symm.trans e) ▸ w
  have len := l.trans (expansion_preserves e).length_le
  have z : anchor P = fromEnd r.1 3 := by simp [anchor,t]
  rw [z] at h
  obtain ⟨s,u,_,g⟩ := estep_total vv p len
  have eq := Option.some.inj (u.symm.trans h)
  subst s
  omega

theorem limit_length (v : Valid P) (tag : Raw.case P = .limit)
    (e : E P (m+1) = some Q) : P.length ≤ Q.length := by
  obtain ⟨R,d,_⟩ := limit_E_total v tag m
  have h := longer v tag d e
  have u := (expansion_preserves d).length_le
  rw [List.length_dropLast] at u
  omega

theorem short_call (v : Valid P) (e : rawStep P m = some Q) (h : Q.length < P.length) :
    Raw.case P = .successor ∨ Raw.case P = .del := by
  cases tag : Raw.case P with
  | zero => simp [rawStep,tag] at e
  | successor => exact .inl rfl
  | del => exact .inr rfl
  | M =>
    have z : m = 0 ∧ M P = some Q := by simpa [rawStep,tag] using e
    exact (h.not_ge (move_length v z.2)).elim
  | limit =>
    exact (h.not_ge (limit_length v tag (m:=m) (by simpa [rawStep,tag] using e))).elim


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.copied_length
#print axioms LogicUnity.CrossRepo.BOPath.comp_length
#print axioms LogicUnity.CrossRepo.BOPath.move_length
#print axioms LogicUnity.CrossRepo.BOPath.longer
#print axioms LogicUnity.CrossRepo.BOPath.limit_length
#print axioms LogicUnity.CrossRepo.BOPath.short_call

