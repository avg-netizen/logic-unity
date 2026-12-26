-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3EpsLaw; 48 of 828 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence
import LogicUnity.CrossRepo.Walls3CaseBElimination
import LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

/-! # RoadWalls3EpsLaw

14 of the 50 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3EpsLaw:
`O`, `Base`, `mul_succ_right`, `Base.n1`, `Base.two_one`, `Base.exists_gt`, `Base.close`, `carry`,
`carry_low`, `carry_high`, `iso_of_pairs`, `sameType_of_iso`, `Base.one_add_lt`, `Base.wall_one`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3EpsLaw

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa (evN push_lt_N push_ge_N eval_congrN definableN)

open RnGeneralCarlsonRecurrence (rowsN_le rowsN_refl rowsN_mono rowsN_trans rowsN_laws1 rowsN_closed1 mainStructuralLemmaN min1_shiftN_iff hardWall_shiftN lhB kappaB thetaB lhB_strictMono lhB_wall lhB_lt_B kappaB_spec lhB_add exists_index_of_mem_wallsBelow coreBoundN_add_indecomp secondRecurrenceN_of_mem_canonicalRange_below lhB_lt_kappaB_of_lt iSup_lhB_eq_kappaB_limit lhB_zero hardWallN_zero)

open DotWallsPositiveCode (posMinSet_eq_canonicalRange)

open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)

open Walls3GlobalBoundBarrier Walls3CaseBElimination Walls3IsoCoreDownwardCofinal

open scoped Ordinal

abbrev O := Ordinal.{0}

structure Base (R : Rows) (n : ℕ) (L : O) : Prop where
  hR : presents (· ≤ n) false R
  hn : 2 ≤ n
  m : Min1 (R 1) L
  pos : 0 < L
  lim : ∀ x < L, ∃ W ∈ PosMinSet R n, x < W ∧ W < L
  reach : ∀ ρ < L, R 1 L (L + ρ)

variable {R : Rows} {n : ℕ} {L : O}

theorem mul_succ_right (L : O) (k : ℕ) : L * ((k + 1 : ℕ) : O) = L * (k : O) + L := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

namespace Base

theorem n1 (B : Base R n L) : 1 ≤ n := by have := B.hn; omega

theorem two_one (B : Base R n L) {x y : O} (h : R 2 x y) : R 1 x y := rowsN_mono B.hR le_rfl (by decide) B.hn h

theorem exists_gt (B : Base R n L) {x : O} (h : x < L) : ∃ y, x < y ∧ y < L := by
  obtain ⟨W, _, a, b⟩ := B.lim x h; exact ⟨W, a, b⟩

theorem close (B : Base R n L) {u c : O} (uc : u ≤ c) (h : ∀ ρ < L, R 1 u (c + ρ)) : R 1 u (c + L) := by
  refine rowsN_closed1 B.hR B.n1 u (c + L) (uc.trans le_self_add) fun p hp => ?_
  rcases lt_or_ge p c with l | l
  · obtain ⟨y, y0, yL⟩ := B.exists_gt B.pos
    exact ⟨c + y, l.trans_le le_self_add, (add_lt_add_iff_left _).2 yL, h y yL⟩
  · obtain ⟨q, rfl⟩ := exists_add_of_le l
    obtain ⟨y, qy, yL⟩ := B.exists_gt ((add_lt_add_iff_left _).1 hp)
    exact ⟨c + y, (add_lt_add_iff_left _).2 qy, (add_lt_add_iff_left _).2 yL, h y yL⟩

end Base

/-- Fix everything below `A` and carry the block above `A` to the one above `A'`. -/
noncomputable def carry (A A' : O) (g : O → O) (t : O) : O := if t < A then t else A' + g (t - A)

theorem carry_low {A A' : O} {g : O → O} {t : O} (h : t < A) : carry A A' g t = t := if_pos h

theorem carry_high {A A' : O} {g : O → O} {a : O} : carry A A' g (A + a) = A' + g a := by
  rw [carry, if_neg (not_lt.2 le_self_add), Ordinal.add_sub_cancel]

theorem iso_of_pairs (hR : presents (· ≤ n) false R) {U : Finset O} {f : O → O}
    (h : ∀ t ∈ U, ∀ t' ∈ U, t < t' → f t < f t' ∧ ∀ j, 1 ≤ j → j ≤ n → (R j (f t) (f t') ↔ R j t t')) :
    IsIsoOnN R n U f := by
  refine ⟨fun t ht t' ht' l => (h t ht t' ht' l).1, fun t ht t' ht' j j1 jn => ?_⟩
  rcases lt_trichotomy t t' with l | rfl | l
  · exact (h t ht t' ht' l).2 j j1 jn
  · exact iff_of_true (rowsN_refl hR jn _) (rowsN_refl hR jn _)
  · exact iff_of_false (fun r => (rowsN_le hR jn r).not_gt (h t' ht' t ht l).1) (fun r => (rowsN_le hR jn r).not_gt l)

theorem sameType_of_iso {U : Finset O} {f : O → O} (h : IsIsoOnN R n U f) {N : ℕ} {u : ℕ → O} (hu : ∀ i < N, u i ∈ U) :
    RnGeneralWallShiftKappa.SameTypeN R n N u (fun i => f (u i)) := fun i hi j hj =>
  ⟨(h.1.le_iff_le (hu i hi) (hu j hj)).symm, fun k k1 kn => (h.2 _ (hu i hi) _ (hu j hj) k k1 kn).symm⟩

namespace Base

theorem one_add_lt (B : Base R n L) {a : O} (h : a < L) : 1 + a < L := by
  have w : ω ≤ L := by
    refine Ordinal.omega0_le_of_isSuccLimit (Ordinal.isSuccLimit_iff.2 ⟨B.pos.ne', fun b cov => ?_⟩)
    obtain ⟨y, by', yL⟩ := B.exists_gt cov.1
    exact cov.2 by' yL
  rw [← Ordinal.one_add_of_omega0_le w]; exact (add_lt_add_iff_left _).2 h

theorem wall_one (B : Base R n L) : HardWall R 1 := by
  have := add_one_mem_posMinSet B.hR B.n1 (Walls3GlobalBoundBarrier.zero_mem_posMinSet B.hR B.n1)
  rw [zero_add] at this
  exact signedMinSet_subset_hardWall B.hR B.n1 (posMinSet_subset_signedMinSet R n this)

end Base

end LogicUnity.CrossRepo.RoadWalls3EpsLaw
