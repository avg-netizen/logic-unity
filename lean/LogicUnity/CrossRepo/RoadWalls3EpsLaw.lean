import LogicUnity.CrossRepo.DotWalls3TransfiniteMissingIndex
import LogicUnity.CrossRepo.Walls3LocalizedIsoReflection
import LogicUnity.CrossRepo.Walls3LaneMin1Source

/-! Pure `R_n`, `n ≥ 2`. Let `L` be `≤₁`-minimal, a limit of values of finite patterns, with `L ≤₁ L + ρ` for `ρ < L`.
* `Base.rowTwo_top`: then `L * ω ≤₂ L * ω + L`, and `Base.rowOne_top`: `L ≤₁ L * ω + L`.
* `nested_below`: a least counterexample to the wall converse has, for every value `W₀` below the supremum `δ` of the
  earlier walls, a pair `x ≤₂ y < δ` with a copy of the pattern of `W₀` strictly inside.
* `least_missing_index_limit_of_epsilons`: so the index of a least counterexample is a limit of epsilon numbers.
* `converse_iff_limit_of_epsilons`: the converse need only be shown for walls with such an index. -/
namespace LogicUnity.CrossRepo.RoadWalls3EpsLaw
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa (evN push_lt_N push_ge_N eval_congrN definableN)
open RnGeneralCarlsonRecurrence (rowsN_le rowsN_refl rowsN_mono rowsN_trans rowsN_laws1 rowsN_closed1 mainStructuralLemmaN
  min1_shiftN_iff hardWall_shiftN lhB kappaB thetaB lhB_strictMono lhB_wall lhB_lt_B kappaB_spec lhB_add
  exists_index_of_mem_wallsBelow coreBoundN_add_indecomp secondRecurrenceN_of_mem_canonicalRange_below lhB_lt_kappaB_of_lt
  iSup_lhB_eq_kappaB_limit lhB_zero hardWallN_zero)
open DotWallsPositiveCode (posMinSet_eq_canonicalRange)
open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open Walls3GlobalBoundBarrier Walls3CaseBElimination Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
open Walls3LaneMin1Source (not_min1_of_rowTwo)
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

theorem mul_succ_left (L : O) (k : ℕ) : L * ((k + 1 : ℕ) : O) = L + L * (k : O) := by
  rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
theorem mul_succ_right (L : O) (k : ℕ) : L * ((k + 1 : ℕ) : O) = L * (k : O) + L := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]

theorem lt_mul_nat {x : O} (h : x < L * ω) : ∃ k : ℕ, x < L * (k : O) := by
  obtain ⟨c, hc, hx⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).1 h
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hc
  exact ⟨k, hx⟩

namespace Base

theorem n1 (B : Base R n L) : 1 ≤ n := by have := B.hn; omega

theorem mul_lt (B : Base R n L) (k : ℕ) : L * (k : O) < L * ω :=
  (mul_lt_mul_iff_right₀ B.pos).2 (Ordinal.natCast_lt_omega0 k)

theorem mul_mono (_B : Base R n L) {j k : ℕ} (h : j ≤ k) : L * (j : O) ≤ L * (k : O) :=
  mul_le_mul_right (by exact_mod_cast h) L

theorem add_lt_top (B : Base R n L) {k : ℕ} {a : O} (h : a < L * ω) : L * (k : O) + a < L * ω := by
  obtain ⟨j, hj⟩ := lt_mul_nat h
  refine ((add_lt_add_iff_left _).2 hj).trans ?_
  rw [← mul_add, ← Nat.cast_add]; exact B.mul_lt _

theorem L_lt_top (B : Base R n L) : L < L * ω := by simpa using B.mul_lt 1

theorem two_one (B : Base R n L) {x y : O} (h : R 2 x y) : R 1 x y := rowsN_mono B.hR le_rfl (by decide) B.hn h

/-- No second-row relation crosses a multiple of `L`. -/
theorem cut (B : Base R n L) (k : ℕ) : ∀ x < L * (k : O), ∀ z, L * (k : O) ≤ z → ¬ R 2 x z := by
  induction k with
  | zero => intro x h; simp at h
  | succ k ih =>
    intro x hx z hz h
    rw [mul_succ_left] at hx hz
    have Lz : L ≤ z := le_self_add.trans hz
    rcases lt_trichotomy x L with l | l | l
    · exact B.m x l ((rowsN_laws1 B.hR B.n1).between (B.two_one h) l.le Lz)
    · exact not_min1_of_rowTwo B.hR B.hn (hx.trans_le hz) h (l ▸ B.m)
    · obtain ⟨x, rfl⟩ := exists_add_of_le l.le
      obtain ⟨z, rfl⟩ := exists_add_of_le Lz
      rw [add_lt_add_iff_left] at hx
      rw [add_le_add_iff_left] at hz
      exact ih x hx z hz ((min1_shiftN_iff B.hR B.hn B.m (by simpa using l) (hx.trans_le hz).le (by decide) B.hn).1 h)

theorem cut_top (B : Base R n L) : ∀ x < L * ω, ∀ z, L * ω ≤ z → ¬ R 2 x z := fun x hx z hz => by
  obtain ⟨k, hk⟩ := lt_mul_nat hx
  exact B.cut k x hk z ((B.mul_lt k).le.trans hz)

theorem up (B : Base R n L) (k : ℕ) {a b : O} (a0 : 0 < a) (ab : a ≤ b) {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) :
    R j (L * (k : O) + a) (L * (k : O) + b) ↔ R j a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_succ_left, add_assoc, add_assoc, min1_shiftN_iff B.hR B.hn B.m (a0.trans_le le_add_self)
      ((add_le_add_iff_left _).2 ab) j1 jn, ih]

theorem up_root (B : Base R n L) (k : ℕ) (b : O) {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) :
    R j (L * ((k + 1 : ℕ) : O)) (L * ((k + 1 : ℕ) : O) + b) ↔ R j L (L + b) := by
  rw [mul_succ_right, add_assoc]; exact B.up k B.pos le_self_add j1 jn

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

theorem reach_mul (B : Base R n L) (k : ℕ) : R 1 L (L * ((k + 1 : ℕ) : O)) := by
  induction k with
  | zero => simpa using rowsN_refl B.hR B.n1 L
  | succ k ih =>
    refine rowsN_trans B.hR le_rfl B.n1 ih ?_
    rw [mul_succ_right L (k + 1)]
    exact (B.up_root k L le_rfl B.n1).2 (B.close le_rfl B.reach)

theorem reach_lt (B : Base R n L) {z : O} (h : L ≤ z) (hz : z < L * ω) : R 1 L z := by
  obtain ⟨k, hk⟩ := lt_mul_nat hz
  cases k with
  | zero => simp at hk
  | succ k => exact (rowsN_laws1 B.hR B.n1).between (B.reach_mul k) h hk.le

theorem reach_top (B : Base R n L) : R 1 L (L * ω) := by
  refine rowsN_closed1 B.hR B.n1 L _ B.L_lt_top.le fun p hp => ?_
  obtain ⟨k, hk⟩ := lt_mul_nat hp
  exact ⟨_, hk.trans_le (B.mul_mono (Nat.le_succ k)), B.mul_lt _, B.reach_mul k⟩

/-- First-row relations from below a multiple of `L` do not depend on the target, as far as `L` reaches. -/
theorem const (B : Base R n L) {b : O} (hb : ∀ z, L ≤ z → z < b → R 1 L z) (k : ℕ) :
    ∀ x < L * (k : O), ∀ z z', L * (k : O) ≤ z → L * (k : O) ≤ z' → z < b → z' < b → R 1 x z → R 1 x z' := by
  induction k with
  | zero => intro x h; simp at h
  | succ k ih =>
    intro x hx z z' hz hz' zb zb' h
    rw [mul_succ_left] at hx hz hz'
    have Lz : L ≤ z := le_self_add.trans hz
    have Lz' : L ≤ z' := le_self_add.trans hz'
    rcases lt_trichotomy x L with l | l | l
    · exact (B.m x l ((rowsN_laws1 B.hR B.n1).between h l.le Lz)).elim
    · exact l ▸ hb z' Lz' zb'
    · obtain ⟨x, rfl⟩ := exists_add_of_le l.le
      obtain ⟨z, rfl⟩ := exists_add_of_le Lz
      obtain ⟨z', rfl⟩ := exists_add_of_le Lz'
      rw [add_lt_add_iff_left] at hx
      rw [add_le_add_iff_left] at hz hz'
      have x0 : 0 < x := by simpa using l
      exact (min1_shiftN_iff B.hR B.hn B.m x0 (hx.trans_le hz').le le_rfl B.n1).2
        (ih x hx z z' hz hz' (le_add_self.trans_lt zb) (le_add_self.trans_lt zb')
          ((min1_shiftN_iff B.hR B.hn B.m x0 (hx.trans_le hz).le le_rfl B.n1).1 h))

theorem const_all (B : Base R n L) {b : O} (hb : ∀ z, L ≤ z → z < b → R 1 L z) {k : ℕ} {x z z' : O}
    (hx : x < L * (k : O)) (hz : L * (k : O) ≤ z) (hz' : L * (k : O) ≤ z') (zb : z < b) (zb' : z' < b)
    {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) : R j x z ↔ R j x z' := by
  rcases j1.lt_or_eq with h | rfl
  · exact iff_of_false (fun r => B.cut k x hx z hz (rowsN_mono B.hR (by decide) h jn r))
      (fun r => B.cut k x hx z' hz' (rowsN_mono B.hR (by decide) h jn r))
  · exact ⟨B.const hb k x hx z z' hz hz' zb zb', B.const hb k x hx z' z hz' hz zb' zb⟩

end Base

/-- `[A, A + c)` looks like `[0, c)`, except that `A` reaches all of it in the first row and nothing in the second. -/
structure Blk (R : Rows) (n : ℕ) (A c : O) : Prop where
  shift : ∀ a b, 0 < a → a ≤ b → b < c → ∀ j, 1 ≤ j → j ≤ n → (R j (A + a) (A + b) ↔ R j a b)
  one : ∀ b, 0 < b → b < c → R 1 A (A + b)
  two : ∀ b, 0 < b → b < c → ¬ R 2 A (A + b)

theorem Base.blk (B : Base R n L) (k : ℕ) : Blk R n (L * ((k + 1 : ℕ) : O)) (L * ω) where
  shift a b a0 ab _ j j1 jn := B.up _ a0 ab j1 jn
  one b _ hb := (B.up_root k b le_rfl B.n1).2 (B.reach_lt le_self_add (by simpa using B.add_lt_top (k := 1) hb))
  two b b0 _ h := not_min1_of_rowTwo B.hR B.hn (lt_add_of_pos_right L b0) ((B.up_root k b (by decide) B.hn).1 h) B.m

/-- Fix everything below `A` and carry the block above `A` to the one above `A'`. -/
noncomputable def carry (A A' : O) (g : O → O) (t : O) : O := if t < A then t else A' + g (t - A)

theorem carry_low {A A' : O} {g : O → O} {t : O} (h : t < A) : carry A A' g t = t := if_pos h
theorem carry_high {A A' : O} {g : O → O} {a : O} : carry A A' g (A + a) = A' + g a := by
  rw [carry, if_neg (not_lt.2 le_self_add), Ordinal.add_sub_cancel]

theorem Base.carry_pair (B : Base R n L) {b : O} (hb : ∀ z, L ≤ z → z < b → R 1 L z) {k : ℕ} {A A' c c' : O}
    (H : Blk R n A c) (H' : Blk R n A' c') (kA : L * (k : O) ≤ A) (kA' : L * (k : O) ≤ A') (cb : A + c ≤ b)
    (cb' : A' + c' ≤ b) {g : O → O} {S : Finset O} (S0 : 0 ∈ S) (g0 : g 0 = 0) (gc : ∀ a ∈ S, g a < c')
    (gi : IsIsoOnN R n S g) {t t' : O} (tt : t < t') (low : t < A → t < L * (k : O))
    (ht : A ≤ t → ∃ a ∈ S, t = A + a) (ht' : A ≤ t' → ∃ a ∈ S, a < c ∧ t' = A + a) :
    carry A A' g t < carry A A' g t' ∧
      ∀ j, 1 ≤ j → j ≤ n → (R j (carry A A' g t) (carry A A' g t') ↔ R j t t') := by
  rcases lt_or_ge t' A with h' | h'
  · rw [carry_low (tt.trans h'), carry_low h']; exact ⟨tt, fun _ _ _ => Iff.rfl⟩
  obtain ⟨a', aS', ac', rfl⟩ := ht' h'
  rcases lt_or_ge t A with h | h
  · rw [carry_low h, carry_high]
    refine ⟨(low h).trans_le (kA'.trans le_self_add), fun j j1 jn => ?_⟩
    exact B.const_all hb (low h) (kA'.trans le_self_add) (kA.trans le_self_add)
      (((add_lt_add_iff_left _).2 (gc a' aS')).trans_le cb') (((add_lt_add_iff_left _).2 ac').trans_le cb) j1 jn
  · obtain ⟨a, aS, rfl⟩ := ht h
    rw [carry_high, carry_high]
    have aa : a < a' := (add_lt_add_iff_left _).1 tt
    have gg : g a < g a' := gi.1 aS aS' aa
    refine ⟨(add_lt_add_iff_left _).2 gg, fun j j1 jn => ?_⟩
    rcases eq_zero_or_pos a with rfl | a0
    · rw [g0] at gg ⊢
      rw [add_zero, add_zero]
      rcases j1.lt_or_eq with h | rfl
      · exact iff_of_false (fun r => H'.two _ gg (gc a' aS') (rowsN_mono B.hR (by decide) h jn r))
          (fun r => H.two _ aa ac' (rowsN_mono B.hR (by decide) h jn r))
      · exact iff_of_true (H'.one _ gg (gc a' aS')) (H.one _ aa ac')
    · have ga0 : 0 < g a := by have := gi.1 S0 aS a0; rwa [g0] at this
      rw [H'.shift _ _ ga0 gg.le (gc a' aS') j j1 jn, H.shift _ _ a0 aa.le ac' j j1 jn]
      exact gi.2 a aS a' aS' j j1 jn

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

/-- `L * ω` has no second-row target in the next `L` points. -/
theorem no_short (B : Base R n L) : ∀ e, 0 < e → e < L → ¬ R 2 (L * ω) (L * ω + e) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro e0 eL h
    have N : NoRow2Across R (L * ω) e := by
      intro u hu y uy ye r
      rcases hu.lt_or_eq with l | rfl
      · exact B.cut_top u l y uy.le r
      · obtain ⟨d, rfl⟩ := exists_add_of_le uy.le
        have de := (add_lt_add_iff_left _).1 ye
        exact ih d de (by simpa using uy) (de.trans eL) r
    obtain ⟨W, ⟨q, D, ⟨w, sat, wW⟩, least⟩, eW, WL⟩ := B.lim e eL
    let P : (ℕ → O) → Prop := fun v => v (q + 1) < v 0 ∧ SatPos R n q D (fun i => v i.val)
    obtain ⟨χ, χs, χP⟩ := definableN (rows := R) (level := n) (N := q + 1 + 1) (by omega) Set.univ P (by
      intro u _ v _ s
      have lt : ∀ i < q + 1 + 1, ∀ j < q + 1 + 1, (u i < u j ↔ v i < v j) := fun i hi j hj => by
        rw [← not_le, ← not_le, (s j hj i hi).1]
      refine and_congr (lt _ (by omega) _ (by omega)) (and_congr ?_ ?_)
      · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
          lt _ (by omega) _ (by omega)
      · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun r => imp_congr_right fun _ =>
          (s i (by omega) j (by omega)).2 _ (by omega) (by omega))
    have key := ((B.hR.2 2 (by decide) B.hn _ _).1 h).2 [1, q + 1] le_rfl 0 (.neg χ)
      (by simpa [OriginalProblems.Patterns.Matrix.inScope, Nat.add_comm, Nat.add_left_comm] using χs)
      (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
    rw [sigma_two, sigma_two] at key
    have ev : ∀ (y : Fin (q + 1) → O) (x : Fin 1 → O),
        (OriginalProblems.Patterns.Matrix.neg χ).eval R (· ≤ n) false (push (q + 1) y (push 1 x fun _ => 0)) ↔
          ¬ (x 0 < y 0 ∧ SatPos R n q D y) := by
      intro y x
      refine not_congr ((χP _ trivial).trans ?_)
      have e1 : push (q + 1) y (push 1 x fun _ => 0) (q + 1) = x 0 := by
        rw [push_ge_N _ _ le_rfl, Nat.sub_self, push_lt_N _ _ Nat.one_pos]; rfl
      have e2 : (fun i : Fin (q + 1) => push (q + 1) y (push 1 x fun _ => 0) i.val) = y := by
        funext i; rw [push_lt_N _ _ i.2]
      have e3 : push (q + 1) y (push 1 x fun _ => 0) 0 = y 0 := by rw [push_lt_N _ _ (Nat.succ_pos q)]; rfl
      show _ ∧ _ ↔ _
      rw [e1, e2, e3]
    obtain ⟨x, xM, hx⟩ := key.2 ⟨fun _ => L * ω, fun _ => lt_add_of_pos_right _ e0, fun y yM => by
      rw [ev]
      rintro ⟨y0, ysat⟩
      have ge : ∀ i, L * ω ≤ y i := fun i => y0.le.trans (ysat.1.monotone (Fin.zero_le i))
      have gt : ∀ i, L * ω < y i := fun i => y0.trans_le (ysat.1.monotone (Fin.zero_le i))
      have ye : ∀ i, L * ω + (y i - L * ω) = y i := fun i => Ordinal.add_sub_cancel_of_le (ge i)
      have small : ∀ i, y i - L * ω < e := fun i => (add_lt_add_iff_left (L * ω)).1 (by rw [ye]; exact yM i)
      have mono : StrictMono fun i => y i - L * ω := fun i j ij =>
        (add_lt_add_iff_left (L * ω)).1 (by simp only [ye]; exact ysat.1 ij)
      refine (least (fun i => y i - L * ω) ⟨mono, fun i j r d => ?_⟩).not_gt ((small _).trans eW)
      have rel := ysat.2 i j r d
      have le := rowsN_le B.hR (by omega) rel
      rw [← ye i, ← ye j] at rel
      exact (mainStructuralLemmaN B.hR B.hn e N _ _ ((add_lt_add_iff_left (L * ω)).1 (by simpa [ye] using gt i))
        ((add_le_add_iff_left (L * ω)).1 (by rwa [ye, ye])) (small j).le _ (by omega) (by omega)).1 rel⟩
    obtain ⟨k, hk⟩ := lt_mul_nat (xM 0)
    have wL : ∀ i, 1 + w i < L := fun i =>
      B.one_add_lt (((sat.1.monotone (Fin.le_last i)).trans_eq wW).trans_lt WL)
    refine (ev _ x).1 (hx (fun i => L * (k : O) + (1 + w i)) fun i => B.add_lt_top ((wL i).trans B.L_lt_top)) ⟨?_, ?_, ?_⟩
    · exact hk.trans_le le_self_add
    · exact fun i j ij => (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ij))
    · intro i j r d
      have rel := sat.2 i j r d
      have le := rowsN_le B.hR (by omega) rel
      exact (B.up k (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 le) (by omega) (by omega)).2
        ((hardWall_shiftN B.hR B.hn B.wall_one le (by omega) (by omega)).2 rel)

theorem no_across (B : Base R n L) : NoRow2Across R (L * ω) L := by
  intro u hu y uy yL r
  rcases hu.lt_or_eq with l | rfl
  · exact B.cut_top u l y uy.le r
  · obtain ⟨d, rfl⟩ := exists_add_of_le uy.le
    exact B.no_short d (by simpa using uy) ((add_lt_add_iff_left _).1 yL) r

/-- The points up to `L` above `L * ω` look like those up to `L`. -/
theorem shift_top (B : Base R n L) {a b : O} (a0 : 0 < a) (ab : a ≤ b) (bL : b ≤ L) {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) :
    R j (L * ω + a) (L * ω + b) ↔ R j a b :=
  mainStructuralLemmaN B.hR B.hn L B.no_across a b a0 ab bL j j1 jn

theorem top_step (B : Base R n L) : ∀ d ≤ L, R 1 (L * ω) (L * ω + d) := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro dL
    have H' : Blk R n (L * ω) d := ⟨fun a b a0 ab bd j j1 jn => B.shift_top a0 ab (bd.le.trans dL) j1 jn,
      fun b _ bd => ih b bd (bd.le.trans dL), fun b b0 bd => B.no_short b b0 (bd.trans_le dL)⟩
    have hb : ∀ z, L ≤ z → z < L * ω + d → R 1 L z := by
      intro z Lz zd
      rcases lt_or_ge z (L * ω) with l | l
      · exact B.reach_lt Lz l
      · obtain ⟨e, rfl⟩ := exists_add_of_le l
        have ed := (add_lt_add_iff_left _).1 zd
        exact rowsN_trans B.hR le_rfl B.n1 B.reach_top (ih e ed (ed.le.trans dL))
    rw [rows1_iff_isoReflects B.hR B.n1 le_self_add]
    intro X Y hX hY
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ x ∈ X, x < L * (k : O) := by
      clear hY
      induction X using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a X _ hi =>
        obtain ⟨k, hk⟩ := hi fun x hx => hX x (Finset.mem_insert_of_mem hx)
        obtain ⟨j, hj⟩ := lt_mul_nat (hX a (Finset.mem_insert_self a X))
        refine ⟨max j k, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hj.trans_le (B.mul_mono (le_max_left _ _))
        · exact (hk x hx).trans_le (B.mul_mono (le_max_right _ _))
    let S : Finset O := insert 0 (Y.image fun y => y - L * ω)
    have idS : IsIsoOnN R n S id := ⟨strictMonoOn_id, fun _ _ _ _ _ _ _ => Iff.rfl⟩
    have offs : ∀ y ∈ Y, y - L * ω ∈ S ∧ y - L * ω < d ∧ y = L * ω + (y - L * ω) := fun y hy => by
      have e := Ordinal.add_sub_cancel_of_le (hY y hy).1
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy),
        (add_lt_add_iff_left (L * ω)).1 (by rw [e]; exact (hY y hy).2), e.symm⟩
    have LM : d < L * ω := dL.trans_lt B.L_lt_top
    have kM : L * ((k + 1 : ℕ) : O) + L ≤ L * ω := by rw [← mul_succ_right]; exact (B.mul_lt _).le
    rcases eq_zero_or_pos d with rfl | d0
    · refine ⟨id, ⟨strictMonoOn_id, fun _ _ _ _ _ _ _ => Iff.rfl⟩, fun _ _ => rfl, fun y hy => ?_⟩
      have := hY y hy; rw [add_zero] at this; exact absurd this.2 this.1.not_gt
    refine ⟨carry (L * ω) (L * ((k + 1 : ℕ) : O)) id, iso_of_pairs B.hR ?_, fun x hx => carry_low (hX x hx), ?_⟩
    · intro t ht t' ht' tt
      have mem : ∀ t ∈ X ∪ Y, L * ω ≤ t → t ∈ Y := fun t ht h =>
        (Finset.mem_union.1 ht).resolve_left fun hx => (hX t hx).not_ge h
      have H : Blk R n (L * ((k + 1 : ℕ) : O)) d := ⟨fun a b a0 ab bd => (B.blk k).shift a b a0 ab (bd.trans LM),
        fun b b0 bd => (B.blk k).one b b0 (bd.trans LM), fun b b0 bd => (B.blk k).two b b0 (bd.trans LM)⟩
      refine B.carry_pair hb (k := k) H' H (B.mul_lt k).le (B.mul_mono (Nat.le_succ k)) le_rfl
        (((add_le_add_iff_left _).2 dL).trans (kM.trans le_self_add)) (S := S) (Finset.mem_insert_self _ _) rfl ?_ idS tt ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact d0
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha; exact (offs y hy).2.1
      · intro h
        exact hk t ((Finset.mem_union.1 ht).resolve_right fun hy => (hY t hy).1.not_gt h)
      · intro h; obtain ⟨p, _, e⟩ := offs t (mem t ht h); exact ⟨_, p, e⟩
      · intro h; obtain ⟨p, q, e⟩ := offs t' (mem t' ht' h); exact ⟨_, p, q, e⟩
    · intro y hy
      obtain ⟨_, q, e⟩ := offs y hy
      rw [e, carry_high]
      exact ((add_lt_add_iff_left _).2 (q.trans_le dL)).trans_le kM

/-- `L ≤₁ L * ω + L`. -/
theorem rowOne_top (B : Base R n L) : R 1 L (L * ω + L) :=
  rowsN_trans B.hR le_rfl B.n1 B.reach_top (B.top_step L le_rfl)

/-- `L * ω ≤₂ L * ω + L`. -/
theorem rowTwo_top (B : Base R n L) : R 2 (L * ω) (L * ω + L) := by
  refine (B.hR.2 2 (by decide) B.hn _ _).2 ⟨le_self_add, ?_⟩
  intro blocks len N p hp v hv
  have one := ((B.hR.2 1 (by decide) B.n1 _ _).1 (B.top_step L le_rfl)).2
  obtain ⟨k1, k2, rfl⟩ | short : (∃ k1 k2, blocks = [k1, k2]) ∨ blocks.length ≤ 1 := by
    match blocks, len with
    | [], _ => exact Or.inr (by simp)
    | [_], _ => exact Or.inr le_rfl
    | [a, b], _ => exact Or.inl ⟨a, b, rfl⟩
  swap
  · exact one blocks short N p hp v hv
  have hp' : p.inScope (k2 + (k1 + N)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp
  have vtop : ∀ i < N, v i < L * ω + L := fun i hi => (hv i hi).trans_le le_self_add
  rw [sigma_two, sigma_two]
  constructor
  · rintro ⟨x, xM, hx⟩
    refine ⟨x, fun t => (xM t).trans_le le_self_add, ?_⟩
    have par : ∀ i < k1 + N, push k1 x v i < L * ω := fun i hi => by
      by_cases h : i < k1
      · rw [push_lt_N _ _ h]; exact xM _
      · rw [push_ge_N _ _ (by omega)]; exact hv _ (by omega)
    have t := one [k2] le_rfl (k1 + N) p (by simpa using hp') (push k1 x v) par
    simp only [sigma] at t
    by_contra! no
    obtain ⟨y, yb, ny⟩ := no
    obtain ⟨y', yb', ny'⟩ := t.2 ⟨y, yb, ny⟩
    exact ny' (hx y' yb')
  · rintro ⟨x, xb, hx⟩
    -- a multiple of `L` above all parameters and all small points of the witness
    let V : Finset O := (Finset.univ.image x ∪ (Finset.range N).image v)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ t ∈ V, t < L * ω → t < L * (k : O) := by
      induction V using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a X _ hi =>
        obtain ⟨k, hk⟩ := hi
        by_cases ha : a < L * ω
        · obtain ⟨j, hj⟩ := lt_mul_nat ha
          refine ⟨max j k, fun x hx lx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hj.trans_le (B.mul_mono (le_max_left _ _))
          · exact (hk x hx lx).trans_le (B.mul_mono (le_max_right _ _))
        · refine ⟨k, fun x hx lx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact absurd lx ha
          · exact hk x hx lx
    have xV : ∀ i, x i ∈ V := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have vV : ∀ i < N, v i ∈ V := fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
    set A : O := L * ((k + 1 : ℕ) : O) with hA
    have kA : L * (k : O) ≤ A := B.mul_mono (Nat.le_succ k)
    have AM : A < L * ω := B.mul_lt _
    have below : ∀ t ∈ V, t < L * ω → t < A := fun t ht h => (hk t ht h).trans_le kA
    let x' : Fin k1 → O := fun i => carry (L * ω) A id (x i)
    have xoff : ∀ i, L * ω ≤ x i → x i - L * ω < L ∧ x i = L * ω + (x i - L * ω) := fun i h => by
      have e := Ordinal.add_sub_cancel_of_le h
      exact ⟨(add_lt_add_iff_left (L * ω)).1 (by rw [e]; exact xb i), e.symm⟩
    refine ⟨x', fun i => ?_, fun y yM => ?_⟩
    · rcases lt_or_ge (x i) (L * ω) with h | h
      · show carry _ _ _ _ < _
        rw [carry_low h]; exact h
      · show carry _ _ _ _ < _
        obtain ⟨q, e⟩ := xoff i h
        rw [e, carry_high]; exact B.add_lt_top (q.trans B.L_lt_top)
    -- carry the point `y` below `L * ω` up
    let S : Finset O := insert 0 ((Finset.univ.image y ∪ Finset.univ.image x').image fun t => t - A)
    have SM : ∀ a ∈ S, a < L * ω := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact B.pos.trans B.L_lt_top
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
        refine (Ordinal.sub_le_self _ _).trans_lt ?_
        rcases Finset.mem_union.1 ht with ht | ht
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht; exact yM i
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht
          show carry _ _ _ _ < _
          rcases lt_or_ge (x i) (L * ω) with h | h
          · rw [carry_low h]; exact h
          · obtain ⟨q, e⟩ := xoff i h
            rw [e, carry_high]; exact B.add_lt_top (q.trans B.L_lt_top)
    obtain ⟨g, gi, gX, gY⟩ := (rows1_iff_isoReflects B.hR B.n1 B.L_lt_top.le).1 B.reach_top
      (S.filter (· < L)) (S.filter (L ≤ ·)) (fun a h => (Finset.mem_filter.1 h).2)
      (fun a h => ⟨(Finset.mem_filter.1 h).2, SM a (Finset.mem_filter.1 h).1⟩)
    have SU : S.filter (· < L) ∪ S.filter (L ≤ ·) = S := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases lt_or_ge a L with l | l
        · exact Or.inl ⟨h, l⟩
        · exact Or.inr ⟨h, l⟩
    rw [SU] at gi
    have S0 : (0 : O) ∈ S := Finset.mem_insert_self _ _
    have gfix : ∀ a ∈ S, a < L → g a = a := fun a h l => gX a (Finset.mem_filter.2 ⟨h, l⟩)
    have gL : ∀ a ∈ S, g a < L := fun a h => by
      rcases lt_or_ge a L with l | l
      · rw [gfix a h l]; exact l
      · exact gY a (Finset.mem_filter.2 ⟨h, l⟩)
    let U : Finset O := Finset.univ.image y ∪ Finset.univ.image x' ∪ (Finset.range N).image v
    let F : O → O := carry A (L * ω) g
    have UM : ∀ t ∈ U, A ≤ t → t - A ∈ S ∧ t = A + (t - A) := by
      intro t ht h
      refine ⟨?_, (Ordinal.add_sub_cancel_of_le h).symm⟩
      rcases Finset.mem_union.1 ht with ht | ht
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        have hi := Finset.mem_range.1 hi
        exact absurd h (below _ (vV i hi) (hv i hi)).not_ge
    have hb : ∀ z, L ≤ z → z < L * ω + L → R 1 L z := fun z Lz zl =>
      (rowsN_laws1 B.hR B.n1).between B.rowOne_top Lz zl.le
    have H' : Blk R n (L * ω) L := ⟨fun a b a0 ab bd j j1 jn => B.shift_top a0 ab bd.le j1 jn,
      fun b _ bd => B.top_step b bd.le, B.no_short⟩
    have iso : IsIsoOnN R n U F := iso_of_pairs B.hR fun t ht t' ht' tt =>
      B.carry_pair hb (k := k + 1) (B.blk k) H' le_rfl AM.le
        ((show A + L * ω ≤ L * ω + L from by
          have : A + L * ω = L * ω := by
            rw [hA, ← mul_add, Ordinal.natCast_add_omega0]
          rw [this]; exact le_self_add)) le_rfl S0 (gfix 0 S0 B.pos) gL gi tt (fun h => h)
        (fun h => ⟨_, (UM t ht h).1, (UM t ht h).2⟩) (fun h => ⟨_, (UM t' ht' h).1, SM _ (UM t' ht' h).1, (UM t' ht' h).2⟩)
    have Fx : ∀ i, F (x' i) = x i := by
      intro i
      show carry A (L * ω) g (carry (L * ω) A id (x i)) = x i
      rcases lt_or_ge (x i) (L * ω) with h | h
      · rw [carry_low h, carry_low (below _ (xV i) h)]
      · obtain ⟨q, e⟩ := xoff i h
        have mem : x i - L * ω ∈ S := by
          have : x' i - A = x i - L * ω := by
            show carry (L * ω) A id (x i) - A = _
            conv_lhs => rw [e, carry_high, Ordinal.add_sub_cancel]
            rfl
          rw [← this]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        conv_lhs => rw [e, carry_high, carry_high]
        rw [id, gfix _ mem q]; exact e.symm
    have Fv : ∀ i < N, F (v i) = v i := fun i hi => carry_low (below _ (vV i hi) (hv i hi))
    have Fy : ∀ i, F (y i) < L * ω + L := by
      intro i
      show carry A (L * ω) g (y i) < _
      rcases lt_or_ge (y i) A with h | h
      · rw [carry_low h]; exact (h.trans AM).trans_le le_self_add
      · obtain ⟨p, e⟩ := UM (y i) (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) h
        rw [e, carry_high]; exact (add_lt_add_iff_left _).2 (gL _ p)
    have mem : ∀ i < k2 + (k1 + N), push k2 y (push k1 x' v) i ∈ U := by
      intro i hi
      by_cases h : i < k2
      · rw [push_lt_N _ _ h]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · rw [push_ge_N _ _ (by omega)]
        by_cases h' : i - k2 < k1
        · rw [push_lt_N _ _ h']
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        · rw [push_ge_N _ _ (by omega)]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
    have eq : ∀ i < k2 + (k1 + N), F (push k2 y (push k1 x' v) i) = push k2 (fun t => F (y t)) (push k1 x v) i := by
      intro i hi
      by_cases h : i < k2
      · rw [push_lt_N _ _ h, push_lt_N _ _ h]
      · rw [push_ge_N y _ (by omega), push_ge_N (fun t => F (y t)) _ (by omega)]
        by_cases h' : i - k2 < k1
        · rw [push_lt_N x' _ h', push_lt_N x _ h', Fx]
        · rw [push_ge_N x' _ (by omega), push_ge_N x _ (by omega), Fv _ (by omega)]
    refine (eval_congrN B.hR p _ _ _ hp' (sameType_of_iso iso mem)).2 ?_
    exact (RnGeneralWallShiftKappa.eval_congrN_eq B.hR p hp' eq).2 (hx _ Fy)

end Base

/-! ### Nested pairs -/

/-- `x ≤₂ y` with a copy of the demand `D` strictly inside. -/
def Nested (R : Rows) (n q : ℕ) (D : PosDemand n q) (x y : O) : Prop :=
  R 2 x y ∧ ∃ w : Fin (q + 1) → O, SatPos R n q D w ∧ x < w 0 ∧ w (Fin.last q) < y

/-- The demand: a copy of `D` at the places `1, …, q + 1` and the second-row pair `(0, q + 2)`. -/
noncomputable def nestedDemand (n q : ℕ) (D : PosDemand n q) : PosDemand n (q + 2) := fun i j r =>
  open Classical in decide ((i.val = 0 ∧ j.val = q + 2 ∧ r.val = 1) ∨
    ∃ a b : Fin (q + 1), i.val = a.val + 1 ∧ j.val = b.val + 1 ∧ D a b r = true)

/-- The least end of a nested pair is the value of a finite pattern. -/
theorem nested_value (hn : 2 ≤ n) {q : ℕ} {D : PosDemand n q} (h : ∃ x y, Nested R n q D x y) :
    ∃ v ∈ PosMinSet R n, (∃ x, Nested R n q D x v) ∧ ∀ x y, Nested R n q D x y → v ≤ y := by
  let V : Set O := {y | ∃ x, Nested R n q D x y}
  have ne : V.Nonempty := by obtain ⟨x, y, h⟩ := h; exact ⟨y, x, h⟩
  have low : ∀ x y, Nested R n q D x y → sInf V ≤ y := fun x y h => csInf_le' ⟨x, h⟩
  refine ⟨sInf V, ⟨q + 2, nestedDemand n q D, ?_, ?_⟩, csInf_mem ne, low⟩
  · obtain ⟨x, two, w, sat, x0, wy⟩ : ∃ x, Nested R n q D x (sInf V) := csInf_mem ne
    refine ⟨fun i => if i.val = 0 then x else if h : i.val - 1 < q + 1 then w ⟨i.val - 1, h⟩ else sInf V, ⟨?_, ?_⟩, ?_⟩
    · have xw : ∀ a, x < w a := fun a => x0.trans_le (sat.1.monotone (Fin.zero_le a))
      have wv : ∀ a, w a < sInf V := fun a => (sat.1.monotone (Fin.le_last a)).trans_lt wy
      intro i j ij
      have ij : i.val < j.val := ij
      have := j.2
      dsimp only
      split_ifs <;> first
        | omega
        | exact xw _
        | exact wv _
        | exact (xw 0).trans (wv 0)
        | exact sat.1 (by show _ - 1 < _ - 1; omega)
    · intro i j r d
      rcases of_decide_eq_true d with ⟨hi, hj, hr⟩ | ⟨a, b, hi, hj, d⟩
      · have : ¬ j.val - 1 < q + 1 := by omega
        simp only [hi, hr, if_true, show j.val ≠ 0 by omega, if_false, this, dif_neg, not_false_eq_true]
        exact two
      · have ha := a.2
        have hb := b.2
        have e : ∀ c : Fin (q + 1), (⟨c.val + 1 - 1, by omega⟩ : Fin (q + 1)) = c := fun c => Fin.ext (by simp)
        simp only [hi, hj, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ha, hb, dif_pos]
        exact sat.2 a b r d
    · simp
  · intro u sat
    refine low (u 0) _ ⟨sat.2 0 (Fin.last _) ⟨1, by omega⟩ (decide_eq_true (Or.inl ⟨rfl, rfl, rfl⟩)),
      fun a => u ⟨a.val + 1, by omega⟩, ⟨fun a b ab => sat.1 (by show a.val + 1 < b.val + 1; have : a.val < b.val := ab; omega),
        fun a b r d => sat.2 _ _ r (decide_eq_true (Or.inr ⟨a, b, rfl, rfl, d⟩))⟩, sat.1 (by show 0 < _; simp), sat.1 ?_⟩
    show q + 1 < q + 2; omega

theorem Base.nested_top (B : Base R n L) {q : ℕ} {D : PosDemand n q} {w : Fin (q + 1) → O} (sat : SatPos R n q D w)
    (wL : w (Fin.last q) < L) : Nested R n q D (L * ω) (L * ω + L) := by
  have le : ∀ i, w i ≤ w (Fin.last q) := fun i => sat.1.monotone (Fin.le_last i)
  refine ⟨B.rowTwo_top, fun i => L * ω + (1 + w i), ⟨fun i j ij => ?_, fun i j r d => ?_⟩, ?_, ?_⟩
  · exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ij))
  · have rel := sat.2 i j r d
    have ij := rowsN_le B.hR (by omega) rel
    exact (B.shift_top (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 ij)
      (B.one_add_lt ((le j).trans_lt wL)).le (by omega) (by omega)).2
        ((hardWall_shiftN B.hR B.hn B.wall_one ij (by omega) (by omega)).2 rel)
  · exact lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)
  · exact (add_lt_add_iff_left _).2 (B.one_add_lt wL)

/-! ### The least counterexample -/

theorem base_of_least (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {H₀ : O} (hmin : IsLeastNonPosWall R n H₀) :
    Base R n (prevWallSup R H₀) := by
  have hn1 : 1 ≤ n := by omega
  have lim := leastNonPosWall_sup_isLimitOfHardWalls hR hn1 hmin
  have lt := leastNonPosWall_sup_lt hR hn1 hmin
  refine ⟨hR, hn, leastNonPosWall_sup_min1 hR hn1 hmin, lim.1, fun x hx => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨W, a, b, c⟩ := lim.2 x hx
    exact ⟨W, hmin.2.2 W (b.trans lt) c, a, b⟩
  · refine (rowsN_laws1 hR hn1).between (leastNonPosWall_isLh hR hn1 hmin).1 le_self_add ?_
    refine le_trans ?_ (leastNonPosWall_absorb_sup hR hn1 hmin).2.2
    calc prevWallSup R H₀ + ρ ≤ prevWallSup R H₀ * ((2 : ℕ) : O) := by
          rw [mul_succ_left]; simpa using hρ.le
      _ ≤ _ := ((mul_lt_mul_iff_right₀ lim.1).2 (Ordinal.natCast_lt_omega0 2)).le

/-- A least counterexample `H₀` is above `δ * ω + δ`, with `δ` the supremum of the earlier walls. -/
theorem least_ge (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {H₀ : O} (hmin : IsLeastNonPosWall R n H₀) :
    prevWallSup R H₀ * ω + prevWallSup R H₀ ≤ H₀ :=
  (leastNonPosWall_isLh hR (by omega) hmin).2 (base_of_least hR hn hmin).rowOne_top

/-- Below `δ` every demand of an earlier wall occurs strictly inside a second-row pair. -/
theorem nested_below (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {H₀ : O} (hmin : IsLeastNonPosWall R n H₀)
    {q : ℕ} {D : PosDemand n q} {w : Fin (q + 1) → O} (sat : SatPos R n q D w) (wδ : w (Fin.last q) < prevWallSup R H₀) :
    ∃ x y, y < prevWallSup R H₀ ∧ Nested R n q D x y := by
  have hn1 : 1 ≤ n := by omega
  have top := (base_of_least hR hn hmin).nested_top sat wδ
  obtain ⟨v, vP, ⟨x, hx⟩, low⟩ := nested_value (R := R) hn ⟨_, _, top⟩
  refine ⟨x, v, ?_, hx⟩
  by_contra! ge
  have le : v ≤ H₀ := (low _ _ top).trans (least_ge hR hn hmin)
  rcases le.lt_or_eq with l | rfl
  · exact leastNonPosWall_no_hardWall_between hR hn1 hmin ge l
      (signedMinSet_subset_hardWall hR hn1 (posMinSet_subset_signedMinSet R n vP))
  · exact hmin.2.1 vP

theorem Nested.shift_wall (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {H : O} (hw : HardWall R H) {q : ℕ}
    {D : PosDemand n q} {x y : O} (h : Nested R n q D (H + x) (H + y)) : Nested R n q D x y := by
  obtain ⟨two, w, sat, x0, wy⟩ := h
  have ge : ∀ i, H + (w i - H) = w i := fun i => Ordinal.add_sub_cancel_of_le
    (le_self_add.trans (x0.le.trans (sat.1.monotone (Fin.zero_le i))))
  refine ⟨(hardWall_shiftN hR hn hw ((add_le_add_iff_left H).1 (rowsN_le hR hn two)) (by decide) hn).1 two,
    fun i => w i - H, ⟨fun i j ij => ?_, fun i j r d => ?_⟩, ?_, ?_⟩
  · exact (add_lt_add_iff_left H).1 (by simp only [ge]; exact sat.1 ij)
  · have rel := sat.2 i j r d
    rw [← ge i, ← ge j] at rel
    exact (hardWall_shiftN hR hn hw ((add_le_add_iff_left H).1 (rowsN_le hR (by omega) rel)) (by omega) (by omega)).1 rel
  · exact (add_lt_add_iff_left H).1 (by rwa [ge])
  · exact (add_lt_add_iff_left H).1 (by rwa [ge])

theorem Nested.shift_min (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {κ : O} (hκ : Min1 (R 1) κ) {q : ℕ}
    {D : PosDemand n q} {x y : O} (p0 : 0 < x) (h : Nested R n q D (κ + x) (κ + y)) : Nested R n q D x y := by
  obtain ⟨two, w, sat, x0, wy⟩ := h
  have gt : ∀ i, κ + x < w i := fun i => x0.trans_le (sat.1.monotone (Fin.zero_le i))
  have ge : ∀ i, κ + (w i - κ) = w i := fun i => Ordinal.add_sub_cancel_of_le (le_self_add.trans (gt i).le)
  have pos : ∀ i, 0 < w i - κ := fun i => p0.trans ((add_lt_add_iff_left κ).1 (by rw [ge]; exact gt i))
  refine ⟨(min1_shiftN_iff hR hn hκ p0 ((add_le_add_iff_left κ).1 (rowsN_le hR hn two)) (by decide) hn).1 two,
    fun i => w i - κ, ⟨fun i j ij => ?_, fun i j r d => ?_⟩, ?_, ?_⟩
  · exact (add_lt_add_iff_left κ).1 (by simp only [ge]; exact sat.1 ij)
  · have rel := sat.2 i j r d
    rw [← ge i, ← ge j] at rel
    exact (min1_shiftN_iff hR hn hκ (pos i) ((add_le_add_iff_left κ).1 (rowsN_le hR (by omega) rel)) (by omega) (by omega)).1 rel
  · exact (add_lt_add_iff_left κ).1 (by rwa [ge])
  · exact (add_lt_add_iff_left κ).1 (by rwa [ge])

/-- If no epsilon number lies strictly between `b` and `i`, and the walls before `i` are values, then no pair below
the walls before `i` has the demand of wall number `b` strictly inside. -/
theorem no_nested (hn : 2 ≤ n) {b i : O} (bi : b < i) (iB : i < thetaB (canon (· ≤ n) false) (coreBoundN n))
    (earlier : ∀ j < i, lhB (canon (· ≤ n) false) (coreBoundN n) j ∈ canonicalRange n)
    (gap : ∀ j, b < j → j < i → ω ^ j ≠ j) {q : ℕ} {D : PosDemand n q}
    (hD : IsPosMinOf (canon (· ≤ n) false) n q D (lhB (canon (· ≤ n) false) (coreBoundN n) b)) :
    ∀ y x, (∃ j < i, y ≤ lhB (canon (· ≤ n) false) (coreBoundN n) j) → ¬ Nested (canon (· ≤ n) false) n q D x y := by
  have hn1 : 1 ≤ n := by omega
  set R := canon (· ≤ n) false with hRdef
  set C := coreBoundN n
  have hR : presents (· ≤ n) false R := presents_canon _ _
  have hC := coreBoundN_add_indecomp hn1
  have L1 := rowsN_laws1 hR hn1
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro x ex h
    obtain ⟨j, ⟨ji, yj⟩, jmin⟩ : ∃ j, (j < i ∧ y ≤ lhB R C j) ∧ ∀ k < j, ¬ (k < i ∧ y ≤ lhB R C k) := by
      let J : Set O := {j | j < i ∧ y ≤ lhB R C j}
      have ne : J.Nonempty := by obtain ⟨j, a, b⟩ := ex; exact ⟨j, a, b⟩
      exact ⟨sInf J, csInf_mem ne, fun k hk m => (notMem_of_lt_csInf' hk) m⟩
    have before : ∀ k < j, lhB R C k < y := fun k hk => by
      by_contra! no; exact jmin k hk ⟨hk.trans ji, no⟩
    have jB := ji.trans iB
    have one : R 1 x y := rowsN_mono hR le_rfl (by decide) hn h.1
    obtain ⟨two, w, sat, x0, wy⟩ := id h
    have xy : x < y := x0.trans_le ((sat.1.monotone (Fin.zero_le _)).trans wy.le)
    have bj : b < j := by
      by_contra! le
      refine ((hD.2 w sat).trans_lt wy).not_ge (yj.trans ?_)
      rcases le.lt_or_eq with l | rfl
      · exact (lhB_strictMono l (bi.trans iB)).le
      · exact le_rfl
    obtain ⟨γ, α, ej, pj⟩ := exists_add_opow_last j (zero_le.trans_lt bj)
    have γj : γ ≤ j := by rw [ej]; exact le_self_add
    have pB := pj.trans_lt jB
    rcases lt_or_ge γ (ω ^ α) with l | l
    · -- a principal index
      have jp : j = ω ^ α := by
        rw [ej]; exact Ordinal.add_of_omega0_opow_le (by simpa using l) le_rfl
      have αj : α < j := by
        refine lt_of_le_of_ne (by rw [jp]; exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0) fun e => ?_
        exact gap j bj ji (by rw [← e] at jp ⊢; exact jp.symm)
      have rc := secondRecurrenceN_of_mem_canonicalRange_below hn α (by rwa [← jp]) fun ξ hξ => earlier ξ (hξ.trans_lt (αj.trans ji))
      rw [← jp] at rc
      have κy : kappaB R C j ≤ y := by
        rcases eq_zero_or_pos α with rfl | α0
        · have j1 : j = 1 := by simpa using jp
          have b0 : b = 0 := Order.lt_one_iff.1 (j1 ▸ bj)
          have k0 : lhB R C 0 = 0 := lhB_zero hR hn1 hC.1
          -- `κ₁ ≤ 1` and `y ≥ 1`
          have κ1 : kappaB R C j ≤ 1 := by
            have s := (kappaB_spec hR hn1 jB)
            by_contra! c
            have w1 : HardWall R 1 := by
              have := add_one_mem_posMinSet hR hn1 (Walls3GlobalBoundBarrier.zero_mem_posMinSet hR hn1)
              rw [zero_add] at this
              exact signedMinSet_subset_hardWall hR hn1 (posMinSet_subset_signedMinSet R n this)
            have l1 : 1 < lhB R C j := c.trans_le (L1.le s.2.1)
            obtain ⟨k, kB, ek⟩ := exists_index_of_mem_wallsBelow (rows := R) (B := C) ⟨l1.trans (lhB_lt_B jB), w1⟩
            have kj : k < j := by
              by_contra! no
              rcases no.lt_or_eq with h | h
              · exact (lhB_strictMono h kB).not_gt (ek ▸ l1)
              · exact l1.ne (by rw [h, ek])
            have : k = 0 := Order.lt_one_iff.1 (j1 ▸ kj)
            rw [this, k0] at ek; exact zero_ne_one ek
          exact κ1.trans (Order.one_le_iff_pos.2 (zero_le.trans_lt xy))
        · have lim : Order.IsSuccLimit j := by
            rw [jp]; exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 α0.ne'
          rw [← iSup_lhB_eq_kappaB_limit hR hn1 lim jB]
          exact ciSup_le' fun k => (before k.1 k.2).le
      have spec := (kappaB_spec hR hn1 jB).1
      rcases lt_trichotomy x (kappaB R C j) with a | a | a
      · exact spec x a (L1.between one a.le κy)
      · exact not_min1_of_rowTwo hR hn xy two (a ▸ spec)
      · obtain ⟨x, rfl⟩ := exists_add_of_le a.le
        obtain ⟨y, rfl⟩ := exists_add_of_le κy
        rw [rc, add_le_add_iff_left] at yj
        have small := yj.trans_lt (lhB_lt_kappaB_of_lt hR hn1 αj jB)
        exact ih y (small.trans_le le_self_add) x ⟨α, αj.trans ji, yj⟩ (h.shift_min hR hn spec (by simpa using a))
    · -- a proper sum
      have p0 : 0 < ω ^ α := Ordinal.opow_pos α Ordinal.omega0_pos
      have γl : γ < j := by conv_rhs => rw [ej]
                            exact lt_add_of_pos_right _ p0
      have γB := γl.trans jB
      have wall := lhB_wall γB
      have γy := before γ γl
      have γx : lhB R C γ < x := by by_contra! no; exact wall x no y γy one
      obtain ⟨x, rfl⟩ := exists_add_of_le γx.le
      obtain ⟨y, rfl⟩ := exists_add_of_le γy.le
      rw [ej, lhB_add hR hn hC γB pB, add_le_add_iff_left] at yj
      have pi : ω ^ α < i := pj.trans_lt ji
      have le : lhB R C (ω ^ α) ≤ lhB R C γ := by
        rcases l.lt_or_eq with l | l
        · exact (lhB_strictMono l γB).le
        · rw [l]
      exact ih y ((yj.trans le).trans_lt γy) x ⟨_, pi, yj⟩ (h.shift_wall hR hn wall)

/-- **The index of a least counterexample is a limit of epsilon numbers.** -/
theorem least_missing_index_limit_of_epsilons (hn : 2 ≤ n) {H₀ : O} (hB : H₀ < coreBoundN n)
    (hmin : IsLeastNonPosWall (canon (· ≤ n) false) n H₀) :
    ∃ i < thetaB (canon (· ≤ n) false) (coreBoundN n), lhB (canon (· ≤ n) false) (coreBoundN n) i = H₀ ∧
      ω ^ i = i ∧ ∀ b < i, ∃ j, b < j ∧ j < i ∧ ω ^ j = j := by
  have hn1 : 1 ≤ n := by omega
  have hR : presents (· ≤ n) false (canon (· ≤ n) false) := presents_canon _ _
  obtain ⟨i, iB, e, eps⟩ := DotWalls3Transfinite.least_missing_wall_index_epsilon hn hB hmin
  refine ⟨i, iB, e, eps, fun b bi => ?_⟩
  by_contra! gap
  have earlier : ∀ j < i, lhB (canon (· ≤ n) false) (coreBoundN n) j ∈ PosMinSet (canon (· ≤ n) false) n := fun j ji =>
    hmin.2.2 _ (e ▸ lhB_strictMono ji iB) (lhB_wall (ji.trans iB))
  have δle : ∀ y < prevWallSup (canon (· ≤ n) false) H₀, ∃ j < i, y ≤ lhB (canon (· ≤ n) false) (coreBoundN n) j := by
    intro y hy
    obtain ⟨W, yW, Wδ, hW⟩ := (leastNonPosWall_sup_isLimitOfHardWalls hR hn1 hmin).2 y hy
    have WH := Wδ.trans (leastNonPosWall_sup_lt hR hn1 hmin)
    obtain ⟨j, jB, rfl⟩ := exists_index_of_mem_wallsBelow (rows := canon (· ≤ n) false) (B := coreBoundN n) ⟨WH.trans hB, hW⟩
    refine ⟨j, ?_, yW.le⟩
    by_contra! no
    rcases no.lt_or_eq with h | rfl
    · exact (lhB_strictMono h jB).not_gt (e ▸ WH)
    · exact WH.ne e
  obtain ⟨q, D, hD⟩ := earlier b bi
  obtain ⟨w, sat, wb⟩ := hD.1
  have bδ : w (Fin.last q) < prevWallSup (canon (· ≤ n) false) H₀ := by
    rw [wb]
    by_contra! no
    exact leastNonPosWall_no_hardWall_between hR hn1 hmin no (e ▸ lhB_strictMono bi iB) (lhB_wall (bi.trans iB))
  obtain ⟨x, y, yδ, nest⟩ := nested_below hR hn hmin sat bδ
  exact no_nested hn bi iB (fun j ji => by rw [← posMinSet_eq_canonicalRange hn1 hR]; exact earlier j ji) gap hD y x (δle y yδ) nest

/-- The converse need only be shown for walls whose number is a limit of epsilon numbers. -/
theorem converse_iff_limit_of_epsilons (hn : 2 ≤ n) :
    HardWallConverseN n ↔ ∀ i < thetaB (canon (· ≤ n) false) (coreBoundN n),
      (0 < i ∧ ∀ b < i, ∃ j, b < j ∧ j < i ∧ ω ^ j = j) →
      lhB (canon (· ≤ n) false) (coreBoundN n) i ∈ canonicalRange n := by
  constructor
  · intro h i hi _
    exact h _ (RnGeneralCarlsonRecurrence.lhB_mem hi).1 (lhB_wall hi)
  · intro h
    by_contra hno
    obtain ⟨H₀, hB, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by omega) hno
    obtain ⟨i, hi, e, eps, lim⟩ := least_missing_index_limit_of_epsilons hn hB hmin
    apply hmin.2.1
    rw [posMinSet_eq_canonicalRange (by omega) (presents_canon (· ≤ n) false), ← e]
    exact h i hi ⟨pos_iff_ne_zero.2 fun h0 => by rw [h0, Ordinal.opow_zero] at eps; exact one_ne_zero eps, lim⟩

#print axioms Base.rowOne_top
#print axioms Base.rowTwo_top
#print axioms nested_below
#print axioms least_missing_index_limit_of_epsilons
#print axioms converse_iff_limit_of_epsilons
end LogicUnity.CrossRepo.RoadWalls3EpsLaw
