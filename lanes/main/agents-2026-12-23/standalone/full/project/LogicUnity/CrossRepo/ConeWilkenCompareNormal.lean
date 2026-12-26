-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenCompareNormal; 59 of 95 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeDownUniformLower
import LogicUnity.CrossRepo.ConeWilkenCompareReading

/-! # ConeWilkenCompareNormal

8 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenCompare:
`Seen`, `seen_zero`, `seen_max`, `Word.strict`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare

open Ordinal Wilken2021 ConeBuchholzNCardinal

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem parts_injective parts_ex head_le_sumL sumL_lt_of)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {N i j k n m : ℕ} {a b d x y : O}

variable {F : Frame}

variable {p q : Letter} {xs ys : List Letter}

abbrev Seen (N i : ℕ) (d : O) := GenHull [baseN N] (fsN N i) (psiN N i d)

theorem seen_zero (N i : ℕ) (d : O) : Seen N i d 0 := .old (ep (psiN_E ..))

theorem seen_max (u : Seen N i d x) (v : Seen N i d y) : Seen N i d (max x y) := by
  rcases le_total x y with h|h
  · exact (max_eq_right h).symm ▸ v
  · exact (max_eq_left h).symm ▸ u

theorem seen_parts (h : ∀ p ∈ xs, Seen N i d p.dst ∧
    ∀ k, i ≤ k → Seen N i d (p.prior k)) :
    Seen N i d (target xs) ∧ ∀ k, i ≤ k → Seen N i d (peak k xs) := by
  induction xs with
  | nil => exact ⟨seen_zero .., fun _ _ => seen_zero ..⟩
  | cons p xs ih =>
    have u := h p List.mem_cons_self
    have v := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ⟨.add u.1 v.1, fun k e => seen_max (u.2 k e) (v.2 k e)⟩

theorem Word.seen (w : Word F N n xs) (hd : peak i xs < d) :
    Seen N i d (target xs) ∧ ∀ k, i ≤ k → Seen N i d (peak k xs) := by
  induction n generalizing xs d with
  | zero => exact seen_parts fun p hp => False.elim (w.2 p hp)
  | succ n ih =>
    apply seen_parts
    intro p hp
    have small := (prior_le_peak i hp).trans_lt hd
    obtain ⟨j, ys, hj, hy, _, rfl⟩ := (w.2 p hp).unfold
    rcases lt_trichotomy j i with ji|e|ij
    · have low : psiN N j (code j ys) < psiN N i d :=
        ((psiN_spec ..).2.1.trans_le (baseN_mono ji)).trans (psiN_spec ..).1
      refine ⟨.old low, fun k ik => ?_⟩
      rw [prior_lower (ji.trans_le ik)]
      exact seen_zero ..
    · subst j
      rw [prior_same] at small
      have v := ih hy (lt_code i ys)
      have m : Seen N i (code i ys) (code i ys) := .add (v.2 i le_rfl) (.exp v.1)
      have u : Seen N i d (code i ys) := m.up (psiN_mono _ _ small.le)
      refine ⟨.old (psiN_lt_of_hull small u), fun k ik => ?_⟩
      rcases ik.eq_or_lt with rfl|ik
      · rw [prior_same]
        exact u
      · rw [prior_lower ik]
        exact seen_zero ..
    · rw [prior_higher ij] at small
      have v := ih hy small
      have u : Seen N i d (code j ys) := .add (v.2 j ij.le) (.exp v.1)
      refine ⟨.app (psiN_mem_fsN ij hj) u, fun k ik => ?_⟩
      rcases lt_trichotomy k j with kj|rfl|jk
      · rw [prior_higher kj]
        exact v.2 k ik
      · rw [prior_same]
        exact u
      · rw [prior_lower jk]
        exact seen_zero ..

theorem Word.seen_code (w : Word F N n xs) (hd : peak i xs < d) :
    Seen N i d (code i xs) :=
  .add ((w.seen hd).2 i le_rfl) (.exp (w.seen hd).1)

theorem Word.strict (w : Word F N n xs) (hd : code i xs < d) :
    psiN N i (code i xs) < psiN N i d :=
  psiN_lt_of_hull hd (w.seen_code ((lt_code ..).trans hd))

end LogicUnity.CrossRepo.ConeWilkenCompare
