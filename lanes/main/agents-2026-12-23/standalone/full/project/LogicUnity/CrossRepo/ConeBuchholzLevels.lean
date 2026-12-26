-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeBuchholzLevels; 73 of 1040 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DotBuchholzReferenceCut

/-! # ConeBuchholzLevels

3 of the 46 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeBuchholzLevels:
`cutLt_level_iff_subscriptsLt`.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzLevels

open Ordinal Order

open LogicUnity.CrossRepo.DotBuchholzReferenceSource

open LogicUnity.CrossRepo.DotBuchholzReference

open LogicUnity.TrackA LogicUnity.TrackA.Raw

open scoped Ordinal

section SubscriptCharacterization

private theorem ord_lt_of_subscriptsLt {w : OrdIdx} (hw : .fin 0 < w) {a : Term}
    (h : Term.SubscriptsLt w a) : Term.ord a < w := by
  cases a with
  | nil => exact hw
  | cons x xs =>
    cases x with | D v as =>
    exact h.1.1

private theorem subscriptsLt_of_TLT_level {w : OrdIdx} (hw : .fin 0 < w) :
    ∀ {a : Term}, IsOT a → Term.ord a = .fin 0 → TLT a [.D (.fin 0) [.D w []]] →
      Term.SubscriptsLt w a := by
  intro a
  induction a with
  | nil => intro _ _ _; trivial
  | cons x xs ih =>
    intro hot hord hlt
    cases x with | D u b =>
    have hu : u = .fin 0 := hord
    subst hu
    rw [TLT_cons_cons] at hlt
    have hblt : TLT b [.D w []] := by
      rcases hlt with hplt | ⟨heq, hnil⟩
      · rw [PLT_iff] at hplt
        rcases hplt with h0 | ⟨_, hblt⟩
        · exact (OrdIdx.lt_irrefl _ h0).elim
        · exact hblt
      · exact (not_TLT_nil xs hnil).elim
    have hbord : Term.ord b < w := ord_lt_of_TLT_D_zero hw hblt
    have hxsub : (PTerm.D (.fin 0) b).SubscriptsLt w := (lemma_4_2_1 hw hot.1 hbord).2
    refine ⟨hxsub, ?_⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      have hyx : PLE y (.D (.fin 0) b) := hot.2.2 y List.mem_cons_self
      have hyord : y.ord = .fin 0 := by
        have hle := ord_le_of_PLE hyx
        cases y with | D v _ =>
        cases v with
        | fin m =>
          rcases hle with h1 | h2
          · simp [PTerm.ord] at h1
          · exact h2
        | omega =>
          rcases hle with h1 | h2
          · simp [PTerm.ord] at h1
          · simp [PTerm.ord] at h2
      have hylt : PLT y (.D (.fin 0) [.D w []]) := by
        rcases hyx with h1 | rfl
        · exact PLT_trans h1 ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hblt⟩))
        · exact (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hblt⟩)
      exact ih hot.2.1 hyord ((TLT_cons_cons _ _ _ _).2 (Or.inl hylt))

/-- Uniform subscript characterization of `DotBuchholzReference.level n`:
a term `a : Cut` lies below `level n = D_0 D_{n+1} 0` iff all its subscripts are `< n + 1`. -/
theorem cutLt_level_iff_subscriptsLt (n : ℕ) (a : Cut) :
    CutLt a (level n) ↔ Term.SubscriptsLt (.fin (n + 1)) a.val := by
  have hw : OrdIdx.fin 0 < .fin (n + 1) := (OrdIdx.fin_lt_fin 0 (n + 1)).2 (Nat.zero_lt_succ n)
  have ha0 : Term.ord a.val = .fin 0 := ((finite_subscripts_iff a.2.1).1 a.2.2).1
  constructor
  · intro hlt
    exact subscriptsLt_of_TLT_level hw a.2.1 ha0 hlt
  · intro hsub
    rcases a with ⟨val, hv1, hv2⟩
    cases val with
    | nil => exact TLT_nil_cons _ _
    | cons x xs =>
      cases x with | D u b =>
      have hu : u = .fin 0 := ha0
      subst hu
      change TLT (.D (.fin 0) b :: xs) [.D (.fin 0) [.D (.fin (n + 1)) []]]
      rw [TLT_cons_cons]
      left
      rw [PLT_iff]
      right
      exact ⟨rfl, TLT_of_ord_lt (ord_lt_of_subscriptsLt hw hsub.1.2)⟩

end SubscriptCharacterization

end LogicUnity.CrossRepo.ConeBuchholzLevels
