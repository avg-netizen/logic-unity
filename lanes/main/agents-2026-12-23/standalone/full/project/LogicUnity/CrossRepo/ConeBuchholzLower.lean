-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeBuchholzLower; 67 of 2265 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DotBuchholzReferenceCut
import LogicUnity.CrossRepo.O6Gain2Trace

/-! # ConeBuchholzLower

10 of the 94 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeBuchholzLower:
`index_surj`, `isOT_append`, `isOT_prefix`, `isOT_suffix`, `dropLt`, `dropLt_spec`, `termAdd`.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzLower

open Ordinal Order Relation

open LogicUnity.CrossRepo

open LogicUnity.CrossRepo.DotBuchholzReferenceSource

open LogicUnity.CrossRepo.DotBuchholzReference

open LogicUnity.CrossRepo.O6Gain2

open scoped Ordinal

abbrev O := Ordinal.{0}

section CutArithmetic

mutual
private def encP : PTerm → ℕ
  | .D u as => Nat.pair (match u with | .fin n => n + 1 | .omega => 0) (encT as)

private def encT : Term → ℕ
  | [] => 0
  | x :: xs => Nat.pair (encP x) (encT xs) + 1
end

theorem index_lt_iff {a b : Cut} : index a < index b ↔ CutLt a b :=
  Ordinal.typein_lt_typein CutLt

theorem index_surj {a : Cut} {α : O} (h : α < index a) :
    ∃ c : Cut, CutLt c a ∧ index c = α := by
  obtain ⟨c, hc⟩ := Ordinal.typein_surj CutLt (h.trans (Ordinal.typein_lt_type CutLt a))
  exact ⟨c, index_lt_iff.mp (by rwa [index, hc]), hc⟩

theorem isOT_append {p q : Term} (hp : IsOT p) (hq : IsOT q)
    (hge : ∀ x ∈ p, ∀ y ∈ q, PLE y x) : IsOT (p ++ q) := by
  induction p with
  | nil => exact hq
  | cons x xs ih =>
    refine ⟨hp.1, ih hp.2.1 (fun z hz => hge z (List.mem_cons_of_mem x hz)), fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h2
    · exact hp.2.2 y h1
    · exact hge x List.mem_cons_self y h2

theorem isOT_prefix {p q : Term} (h : IsOT (p ++ q)) : IsOT p := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h.1, ih h.2.1, fun y hy => h.2.2 y (List.mem_append_left q hy)⟩

theorem isOT_suffix {p q : Term} (h : IsOT (p ++ q)) : IsOT q := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.1

end CutArithmetic

section OT2Valuation

open scoped Classical

noncomputable def dropLt (y : PTerm) : Term → Term
  | [] => []
  | x :: xs => if PLT x y then [] else x :: dropLt y xs

lemma dropLt_spec (y : PTerm) :
    ∀ t : Term, IsOT t →
      ∃ rem : Term, t = dropLt y t ++ rem ∧
        (∀ z ∈ dropLt y t, PLE y z) ∧
        (∀ z ∈ rem, PLT z y) := by
  intro t
  induction t with
  | nil =>
    intro _; exact ⟨[], rfl, fun _ h => by simp [dropLt] at h, fun _ h => by simp at h⟩
  | cons x xs ih =>
    intro ht
    unfold dropLt
    split_ifs with hxy
    · refine ⟨x :: xs, rfl, fun _ h => by simp at h, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact PLT_of_PLE_of_PLT (ht.2.2 z hzs) hxy
    · obtain ⟨rem, heq, hge, hlt⟩ := ih ht.2.1
      refine ⟨rem, congrArg (x :: ·) heq, ?_, hlt⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzx | hzs
      · rw [hzx]
        rcases PLT_trichotomy y x with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hxy h3)
      · exact hge z hzs

noncomputable def termAdd (t₁ t₂ : Term) : Term :=
  match t₂ with
  | [] => t₁
  | y :: ys => dropLt y t₁ ++ (y :: ys)

end OT2Valuation

end LogicUnity.CrossRepo.ConeBuchholzLower
