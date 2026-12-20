import LogicUnity.CrossRepo.PointerCoverKruskal

/-!
# Literal rank theorem for the Kruskal closure

This proof only asks for a comparison rule on the atom family.
No ranks or rank comparisons are present in the embedding test.
-/

namespace LogicUnity.CrossRepo.PointerCover.Term

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawPointerWords LogicUnity.Lanes.AstraA
open scoped Ordinal
private abbrev O := Ordinal.{0}

universe u
variable {Q : Type u} {R : Q → Q → Prop} {s t : Term Q} {α β γ δ : O}

def realize (w : Q → Word) : Term Q → Word
  | .atom q => w q
  | .pair l x y =>
    if l = 0 then join (realize w x) (realize w y)
    else attach (realize w x) (realize w y)

noncomputable def op (l : Fin 2) (α β : O) : O :=
  if l = 0 then α + β else max 1 α * ω^β

noncomputable def value (v : Q → O) : Term Q → O
  | .atom q => v q
  | .pair l x y => op l (value v x) (value v y)

theorem exact_rank {w : Q → Word} {v : Q → O}
    (h : ∀ q, Val (w q) (v q)) (s : Term Q) : Val (s.realize w) (s.value v) := by
  induction s with
  | atom q => exact h _
  | pair l x y p q =>
    simp only [realize,value,op]
    split
    · exact p.join q
    exact p.attach q

theorem op_le (l : Fin 2) (a : α ≤ γ) (b : β ≤ δ) : op l α β ≤ op l γ δ := by
  unfold op
  split
  · exact add_le_add a b
  have e := opow_le_opow_right omega0_pos b
  gcongr

theorem op_left (l : Fin 2) (α β : O) : α ≤ op l α β := by
  unfold op
  split
  · exact le_self_add
  have e : (1 : O) ≤ ω^β := by simpa using opow_le_opow_right omega0_pos (show 0 ≤ β from zero_le)
  calc
    α ≤ max 1 α := le_max_right _ _
    _ = max 1 α * 1 := by rw [mul_one]
    _ ≤ max 1 α * ω^β := by gcongr

theorem op_right (l : Fin 2) (α β : O) : β ≤ op l α β := by
  unfold op
  split
  · exact le_add_self
  calc
    β ≤ ω^β := right_le_opow _ one_lt_omega0
    _ = 1 * ω^β := by rw [one_mul]
    _ ≤ max 1 α * ω^β := by gcongr;exact le_max_left _ _

theorem Emb.value_le {v : Q → O}
    (m : ∀ a b, R a b → v a ≤ v b) (e : Emb R s t) : s.value v ≤ t.value v := by
  induction e with
  | atom h => exact m _ _ h
  | pair _ _ ih jh => exact op_le _ ih jh
  | left _ ih => exact ih.trans (op_left _ _ _)
  | right _ ih => exact ih.trans (op_right _ _ _)

theorem realized {w : Q → Word} (ok : ∀ q, Allowed (w q)) (s : Term Q) :
    Allowed (s.realize w) := by
  choose v h using fun q => Val.of_ok (ok q)
  exact (exact_rank h s).ok

theorem Emb.rank_mono {w : Q → Word} (e : Emb R s t)
    (ok : ∀ q, Allowed (w q))
    (m : ∀ a b, R a b → ∀ {α β}, Val (w a) α → Val (w b) β → α ≤ β)
    (h : HasRankRaw (encode (s.realize w)) α)
    (k : HasRankRaw (encode (t.realize w)) β) : α ≤ β := by
  choose v p using fun q => Val.of_ok (ok q)
  rw [hasRankRaw_unique h (exact_rank p s).rank,hasRankRaw_unique k (exact_rank p t).rank]
  exact e.value_le fun a b e => m a b e (p a) (p b)

end LogicUnity.CrossRepo.PointerCover.Term

#print axioms LogicUnity.CrossRepo.PointerCover.Term.exact_rank
#print axioms LogicUnity.CrossRepo.PointerCover.Term.Emb.value_le
#print axioms LogicUnity.CrossRepo.PointerCover.Term.Emb.rank_mono

