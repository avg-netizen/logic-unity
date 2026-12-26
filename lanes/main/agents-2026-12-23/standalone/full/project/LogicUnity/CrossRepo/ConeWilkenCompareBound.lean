-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenCompareBound; 80 of 113 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeDownJointStack
import LogicUnity.CrossRepo.ConeWilkenCompareStrict
import LogicUnity.CrossRepo.Wilken2021Segment

/-! # ConeWilkenCompareBound

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenCompare:
`thetaSup_lt_nestN`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare

open Ordinal Wilken2021 ConeBuchholzNCardinal

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open ConeDownJointStack (nestN nestN_of_lt nestN_of_ge nestN_bounds)

open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem parts_injective parts_ex head_le_sumL sumL_lt_of)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {N i j k n m : ℕ} {a b d x y : O}

variable {F : Frame}

variable {p q : Letter} {xs ys : List Letter}

noncomputable def stage (N i : ℕ) : O := nestN N i (baseN N)

theorem stage_E (hN : 0 < N) (i : ℕ) : E (stage N i) := by
  rcases lt_or_ge i N with hi|hi
  · exact (nestN_bounds hi _).2.2
  · rw [stage, nestN_of_ge hi]
    cases N with
    | zero => contradiction
    | succ n => exact omegaN_succ_E n

theorem below_stage (ji : j < i) (hj : j < N) (x : O) : psiN N j x < stage N i := by
  rcases lt_or_ge i N with hi|hi
  · exact ((psiN_spec ..).2.1.trans_le (baseN_mono ji)).trans (nestN_bounds hi _).1
  · rw [stage, nestN_of_ge hi]
    exact (psiN_spec ..).2.1.trans_le (baseN_mono hj)

theorem Word.bounds (hN : 0 < N) (w : Word F N n xs) :
    (∀ i, peak i xs < stage N (i+1)) ∧
      (∀ i, source xs < F.Ω (i+1) → target xs < stage N i) := by
  induction n generalizing xs with
  | zero =>
    constructor
    · exact fun i => peak_lt (ep (stage_E hN _)) fun p hp => False.elim (w.2 p hp)
    · intro i _
      apply sumL_lt_of ⟨ep (stage_E hN _), plus (stage_E hN _)⟩
      intro a ha
      obtain ⟨p, hp, _⟩ := List.mem_map.mp ha
      exact False.elim (w.2 p hp)
  | succ n ih =>
    have letters (p : Letter) (hp : p ∈ xs) :
        (∀ i, p.prior i < stage N (i+1)) ∧
          (∀ i, p.src < F.Ω (i+1) → p.dst < stage N i) := by
      obtain ⟨j, ys, hj, hy, b, rfl⟩ := (w.2 p hp).unfold
      have z := ih hy
      have bound : code j ys < stage N (j+1) :=
        plus (stage_E hN _) (z.1 j) (pow (stage_E hN _) (z.2 (j+1) b))
      constructor
      · intro i
        rcases lt_trichotomy i j with ij|rfl|ji
        · rw [prior_higher ij]
          exact z.1 _
        · rw [prior_same]
          exact bound
        · rw [prior_lower ji]
          exact ep (stage_E hN _)
      · intro i hi
        rcases lt_trichotomy j i with ji|e|ij
        · exact below_stage ji hj _
        · subst i
          rw [stage, nestN_of_lt hj]
          exact hy.strict bound
        · exact (hi.not_ge (Omega_succ_le_theta_high F.ladder ij hj _)).elim
    constructor
    · exact fun i => peak_lt (ep (stage_E hN _)) fun p hp => (letters p hp).1 i
    · intro i hi
      apply sumL_lt_of ⟨ep (stage_E hN _), plus (stage_E hN _)⟩
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact (letters p hp).2 i ((head_le_sumL (List.mem_map_of_mem hp)).trans_lt hi)

theorem Word.dominates (w : Word F N n xs) (hN : 0 < N) (u : source xs < F.Ω 1) :
    source xs ≤ target xs := by
  induction x : source xs using WellFoundedLT.induction generalizing xs n with
  | ind a ih =>
    apply le_of_forall_lt
    intro b hb
    have t := (T_iff_lt_thetaSup F.ladder hN u).mp w.in_T
    have ba := hb.trans_eq x.symm
    have h := (T_iff_lt_thetaSup F.ladder hN (ba.trans u)).mpr (ba.trans t)
    obtain ⟨m, ys, v, e⟩ := represented hN h
    have low := e.trans_lt ba
    exact (ih b hb v (low.trans u) e).trans_lt (v.compare w low)

theorem thetaSup_le_stage (hN : 0 < N) : thetaSup F.Ω N 0 ≤ stage N 0 := by
  apply le_of_forall_lt
  intro x hx
  have u := hx.trans (thetaSup_lt F.ladder hN)
  have h := (T_iff_lt_thetaSup F.ladder hN u).mpr hx
  obtain ⟨n, xs, w, rfl⟩ := represented hN h
  exact (w.dominates hN u).trans_lt ((w.bounds hN).2 0 u)

theorem thetaSup_lt_nestN (hN : 0 < N) :
    thetaSup F.Ω N 0 < nestN N 0 (capN N) :=
  (thetaSup_le_stage (F := F) hN).trans_lt (ConeDownJointStack.nestN_lt_of_hull (baseN_lt_capN N)
    (fun _ _ _ => .c (by simp)))

end LogicUnity.CrossRepo.ConeWilkenCompare
