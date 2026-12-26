-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadTwoEnd; 67 of 131 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Data.DFinsupp.WellFounded
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.RoadTwoStd

/-! # RoadTwoEnd

8 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadTwo:
`type_two_oneInf`.
-/

namespace LogicUnity.CrossRepo.RoadTwo

open DotBuchholzReferenceSource DotBuchholzReference PatMat Ordinal

open OriginalProblems.Patterns Proofs.N61

theorem pl_succ (k d w : ℕ) : pl (k + 1) d w = pl k d w ++ [co (d + k + 1) (w + k + 1)] := by
  induction k generalizing d w with
  | zero => rfl
  | succ k ih => rw [pl, ih, pl, List.cons_append, show d + 1 + k + 1 = d + (k + 1) + 1 by omega, show w + 1 + k + 1 = w + (k + 1) + 1 by omega]

theorem ls_chain (k : ℕ) : ls (chain 2 k) = pl k 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pl_succ, ← ih, ls, ls, chain, chain, List.range_succ (n := k + 1), List.map_append, List.map_append]
    simp

variable (n : ℕ)

theorem hd_lab {d : ℕ} {a : Term} (hs : Term.SubscriptsLt (.fin (n + 1)) a) {c : Col} {T : List Col} (h : encT n d a = c :: T) :
    dp c = d ∧ lb c ≤ n := by
  cases a with
  | nil => rw [encT] at h; cases h
  | cons x xs =>
    cases x with | D v b =>
    rw [encT, encP, pl_eq] at h
    simp only [List.cons_append, List.cons.injEq] at h
    rw [← h.1]; exact ⟨rfl, ix_le n hs.1.1⟩

theorem below_chain {a : Term} (h0 : Term.ord a = .fin 0) (hs : Term.SubscriptsLt (.fin (n + 1)) a) : encT n 0 a ≤ ls (chain 2 (n + 1)) := by
  rw [ls_chain, pl_succ]
  cases a with
  | nil => rw [encT]; cases h : pl n 0 0 ++ _ with
    | nil => exact le_rfl
    | cons c T => exact (List.nil_lt_cons _ _).le
  | cons x xs =>
    cases x with | D v b =>
    have : v = .fin 0 := h0
    subst this
    rw [encT, encP_fin, List.append_assoc]
    refine (app_lt _ ?_).le
    rcases h : encT n (0 + (n - 0) + 1) b ++ encT n 0 xs with _ | ⟨c, T⟩
    · exact List.nil_lt_cons _ _
    refine List.cons_lt_cons_iff.2 (.inl (col_lt.2 ?_))
    have e1 : dp (co (0 + n + 1) (0 + n + 1)) = n + 1 := by show 0 + n + 1 = _; omega
    have e2 : lb (co (0 + n + 1) (0 + n + 1)) = n + 1 := by show 0 + n + 1 = _; omega
    rw [e1, e2]
    rcases hb : encT n (0 + (n - 0) + 1) b with _ | ⟨c', T'⟩
    · rw [hb] at h
      have := hd_lab n hs.2 h; omega
    · rw [hb] at h
      obtain ⟨rfl, -⟩ := List.cons.inj h
      have := hd_lab n hs.1.2 hb; omega

/-- **Such a term is a standard matrix.** -/
theorem exists_std (a : Cut) (h : CutLt a (level n)) : ∃ B, Std 2 B ∧ ls B = encT n 0 a.val := by
  have hs := (ConeBuchholzLevels.cutLt_level_iff_subscriptsLt n a).1 h
  have h0 := ((finite_subscripts_iff a.2.1).1 a.2.2).1
  have ok := ok_encT n _ a.val le_rfl a.2.1 hs 0 [] trivial fun _ _ h => by cases h
  rw [List.append_nil] at ok
  exact std_of_ok ok _ (.chain (n + 1)) (below_chain n h0 hs)

theorem level_le : index (level n) ≤ type (StdLt 2) := by
  choose f f1 f2 using exists_std n
  have e : index (level n) = type (Subrel CutLt {a | CutLt a (level n)}) := (type_subrel CutLt (level n)).symm
  rw [e]
  refine type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun a => ⟨f a.1 a.2, f1 a.1 a.2⟩) fun a b lt => ?_⟩
  refine lt_of_ls (f1 _ _) (f1 _ _) ?_
  rw [f2, f2]
  have := (cmp n).2 a.1.val b.1.val ((ConeBuchholzLevels.cutLt_level_iff_subscriptsLt n a.1).1 a.2)
    ((ConeBuchholzLevels.cutLt_level_iff_subscriptsLt n b.1).1 b.2) lt 0 [] [] fun _ _ h => by cases h
  simpa using this

/-- **The standard two-row matrices have the type of the values of the patterns of order 2.** -/
theorem type_two : type (StdLt 2) = canonicalAnswer 2 := by
  refine le_antisymm (type_std_le 2) ?_
  rw [show canonicalAnswer 2 = DotBuchholzReference.O from HeightChainUpper.answer_cut, level_sup]
  exact Ordinal.iSup_le level_le

/-- **This type is 1^∞.** -/
theorem type_two_oneInf : type (StdLt 2) = Wilken2021.oneInf Wilken2021.stdΩ := type_two.trans HeightChainUpper.answer

end LogicUnity.CrossRepo.RoadTwo
