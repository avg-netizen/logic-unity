import LogicUnity.CrossRepo.BOPathPrimitiveStep
import LogicUnity.CrossRepo.BOPathLive

/-!
# All finite walks and the first strict loss test

An inner failed option records a dead path. An outer failed option in
the second machine records that a non-transient clause has been seen.
These are different because the definition also covers dead paths.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open RawCallOrder

def onward (q : Option Pat) (i : ℕ) := q.bind (fun p => rawStep p i)

theorem onward_pr : Primrec₂ onward :=
  option_bind fst (raw.comp snd (snd.comp fst)).to₂

theorem walk_none (xs : Row) : xs.foldl onward none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem walk_some (p : Pat) (xs : Row) : xs.foldl onward (some p) = walk rawStep p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,walk]
    change xs.foldl onward (rawStep p i) = _
    cases rawStep p i with
    | none => exact walk_none xs
    | some q => exact ih q

theorem walks : Primrec₂ (walk rawStep) :=
  (list_foldl snd (option_some.comp fst) (Primrec.comp onward_pr snd).to₂).to₂.of_eq walk_some

def tick (q : Option Pat) (i : ℕ) :=
  if q.isSome = true ∧ tag (LogicUnity.TrackA.Raw.case (q.getD [])) ≠ 4 then none
  else some (onward q i)

def record (q : Option (Option Pat)) (i : ℕ) := q.bind fun v => tick v i

theorem tick_pr : Primrec₂ tick := by
  have k := case_pr.comp (option_getD.comp (fst (β:=ℕ)) (const []))
  exact Primrec.ite ((Primrec.eq.comp (option_isSome.comp fst) (const true)).and
    (Primrec.eq.comp k (const 4)).not) (const none) (option_some.comp onward_pr)

theorem record_pr : Primrec₂ record :=
  option_bind fst (tick_pr.comp snd (snd.comp fst)).to₂

theorem record_done (xs : Row) : xs.foldl record none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem record_dead (xs : Row) : xs.foldl record (some none) = some none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem tag_M (p : Pat) :
    tag (LogicUnity.TrackA.Raw.case p) = 4 ↔ LogicUnity.TrackA.Raw.case p = .M := by
  cases LogicUnity.TrackA.Raw.case p <;> decide

theorem record_live (p : Pat) (xs : Row) :
    decide (xs.foldl record (some (some p)) = none) = drops p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    have f : record (some (some p)) i =
        if LogicUnity.TrackA.Raw.case p = .M then some (rawStep p i) else none := by
      simp [record,tick,tag_M,onward]
    rw [List.foldl_cons,f,drops]
    split
    · cases rawStep p i with
      | none => rw [record_dead]; rfl
      | some q => exact ih q
    rw [record_done]
    rfl

theorem losses : Primrec₂ drops :=
  (Primrec.eq.comp (list_foldl snd (option_some.comp (option_some.comp fst))
    (Primrec.comp record_pr snd).to₂) (const none)).decide.to₂.of_eq record_live


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.walks
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.tick_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.record_live
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.losses
