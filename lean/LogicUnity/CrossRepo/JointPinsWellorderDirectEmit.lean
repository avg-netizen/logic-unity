import LogicUnity.CrossRepo.JointPinsWellorderDirectRotate
import LogicUnity.CrossRepo.JointPinsRankReindexWords

/-!
# Reading each finite support in an arbitrary iteration
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
variable {z}
variable (C : Iteration.{u,v} ho (asEmbedding ho z) (asEmbedding_moves ho z) X)

noncomputable def emit (F : Finset X) (x : Space o) : C.terminal.obj :=
  (F.sort (· ≥ ·)).foldr (fun a => rotate (z:=z) (C.step a)) (C.terminal.leg x)

theorem emit_empty (x : Space o) : emit C ∅ x = C.terminal.leg x := by simp [emit]

theorem emit_last (h : ∀ b ∈ F, b < a) (x : Space o) :
    emit C (insert a F) x = rotate (z:=z) (C.step a) (emit C F x) := by
  rw [emit,Finset.sort_insert (· ≥ ·) (fun b t => (h b t).le) (max_fresh h)]
  rfl

theorem emit_ready (h : ∀ b ∈ F, b < a) (x : Space o) :
    emit C F x ∈ Set.range (C.step a).pre := by
  induction F using Finset.induction_on_max generalizing a with
  | empty =>
    rw [emit_empty]
    exact ⟨_,(C.step a).triangle _⟩
  | insert b G w ih =>
    rw [emit_last C w]
    exact C.later _ _ (h _ (Finset.mem_insert_self ..))
      (rotate_after (z:=z) (C.step b) (ih w))

noncomputable def link (F : Finset X) : Space o ↪ₑ[membership] C.terminal.obj where
  toFun := emit C F
  map_formula' := by
    intro n φ x
    induction F using Finset.induction_on_max with
    | empty =>
      rw [show emit C ∅ = C.terminal.leg from funext (emit_empty C)]
      exact C.terminal.leg.map_formula φ x
    | insert b G w ih =>
      rw [show emit C (insert b G) = rotate (z:=z) (C.step b) ∘ emit C G from
        funext (emit_last C w),Function.comp_assoc]
      exact (rotate_formula (z:=z) (C.step b) φ _ (fun i => emit_ready C w (x i))).trans ih

theorem emit_value (F : Finset X) {d : O} {c : Space o} {i : ℕ}
    (s : (H).Represents d c (D i).val.val) (x : Space o)
    (m : Mem (emit C F x) (C.terminal.leg (V d))) :
    RawValue ho (C.terminal.leg c) (emit C F x) (emit C F ((D (F.card + i)).val.val x)) := by
  induction F using Finset.induction_on_max generalizing d c i with
  | empty =>
    rw [emit_empty] at m
    rw [emit_empty,emit_empty,Finset.card_empty,Nat.zero_add,← map_raw,raw_space]
    exact s _ ((map_mem _ _ _).mpr m)
  | insert a G w ih =>
    rw [emit_last C w,rotate_mem (z:=z) (C.step a) (emit_ready C w _)] at m
    rw [emit_last C w,emit_last C w,rotate_raw (z:=z) (C.step a) (emit_ready C w _)
      (emit_ready C w _),Finset.card_insert_of_notMem (max_fresh w),Nat.add_right_comm,
      Nat.add_assoc]
    have u : (H).Represents (Horizon.index z.val d) (z.val.val c)
        (D (i+1)).val.val := by
      rw [← Products.Abstract.jj z (Nat.zero_le i)]
      exact represented z.val (D i).val d c s
    have l : V (Horizon.index z.val d) = z.val.val (V d) := point_index z.val d
    exact ih u (by rw [l]; exact m)

theorem emit_top (h : ∀ b ∈ F, b < a) (x : Space o) :
    emit C (insert a F) ((D (pos F a)).val.val x) = emit C F x := by
  rw [emit_last C h,max_pos h]
  exact rotate_cancel (z:=z) (C.step a) (emit_ready C h x) (emit_ready C h _)
    (fun _ _ t => emit_value C (i:=0) F t x)

theorem emit_insert (h : a ∉ F) (x : Space o) :
    emit C (insert a F) ((D (pos F a)).val.val x) = emit C F x := by
  induction F using Finset.induction_on_max with
  | empty => exact emit_top C (by simp) x
  | insert b F w ih =>
    rcases lt_or_ge b a with l|l
    · apply emit_top
      intro d t
      rcases Finset.mem_insert.mp t with rfl|t
      · exact l
      exact (w _ t).trans l
    have lt := lt_of_le_of_ne l (by rintro rfl; exact h (Finset.mem_insert_self ..))
    have q : ∀ d ∈ insert a F, d < b := by
      intro d t
      rcases Finset.mem_insert.mp t with rfl|t
      · exact lt
      exact w _ t
    rw [pos_left l,Finset.insert_comm,emit_last C q,emit_last C w,
      ih (fun t => h (Finset.mem_insert_of_mem t))]

#print axioms emit_ready
#print axioms link
#print axioms emit_value
#print axioms emit_top
#print axioms emit_insert

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
