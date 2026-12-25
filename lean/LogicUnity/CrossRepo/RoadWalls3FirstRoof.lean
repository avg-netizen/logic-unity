import LogicUnity.CrossRepo.DotWalls3TransfiniteComponentNoChain
import LogicUnity.CrossRepo.DotWalls3TransfiniteFirstIndex
import LogicUnity.CrossRepo.Walls3LaneTopType

/-! What is left of `HardWallConverseN 3` after Dot's modules `DotWalls3Transfinite*`.
Names: `T` the least target of a proper third-row pair, `L = epsilonRoot T`, `H = lhB R (coreBoundN 3) boostLimit`,
the first hard wall at or above `L`.
* `converse_iff_epsilon`: for `n ≥ 2` the converse need only be shown for walls whose index is an epsilon number.
* `converse_three_iff`: for `n = 3` only for such indices from `boostLimit` on.
* `nested_ge`: a second-row pair with a proper third-row pair strictly inside ends at or above `L * ω`.
* `first_roof_le_nested`: so `H` is at most the value of the pattern `nest`, which is such a pair.
* `first_roof_gt`: `H` is above `L * ω`.
* `first_roof_eq_nested`: `H` is that value if no hard wall lies in `(L * ω, value)`; then it is no counterexample. -/
namespace LogicUnity.CrossRepo.RoadWalls3FirstRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open Walls3Complete3pt4ptElimination
open DotWalls3Transfinite
open scoped Ordinal

abbrev O := Ordinal.{0}

theorem converse_iff_epsilon {n : ℕ} (hn : 2 ≤ n) :
    HardWallConverseN n ↔ ∀ i < thetaB (canon (· ≤ n) false) (coreBoundN n), ω ^ i = i →
      lhB (canon (· ≤ n) false) (coreBoundN n) i ∈ canonicalRange n := by
  constructor
  · intro h i hi _
    exact h _ (lhB_mem hi).1 (lhB_wall hi)
  · intro h
    by_contra hno
    obtain ⟨H₀, hB, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by omega) hno
    obtain ⟨i, hi, e, eps⟩ := least_missing_wall_index_epsilon hn hB hmin
    apply hmin.2.1
    rw [posMinSet_eq_canonicalRange (by omega) (presents_canon (· ≤ n) false), ← e]
    exact h i hi eps

theorem converse_three_iff :
    HardWallConverseN 3 ↔ ∀ i < thetaB (canon (· ≤ 3) false) (coreBoundN 3), boostLimit ≤ i → ω ^ i = i →
      lhB (canon (· ≤ 3) false) (coreBoundN 3) i ∈ canonicalRange 3 := by
  constructor
  · intro h i hi _ _
    exact h _ (lhB_mem hi).1 (lhB_wall hi)
  · intro h
    by_contra hno
    obtain ⟨H₀, hB, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by omega) hno
    obtain ⟨T, a, first, aT, edge⟩ := exists_first_row3_pair_of_leastNonPosWall (presents_canon _ _) hmin
    obtain ⟨i, hi, e, Ci, eps⟩ := least_missing_R3_index_strictly_above_R2 first aT edge hB hmin
    apply hmin.2.1
    rw [posMinSet_eq_canonicalRange (by omega) (presents_canon (· ≤ 3) false), ← e]
    exact h i hi (boostLimit_le_every_larger_epsilon Ci eps) eps

variable {R : Rows}

/-- `y` is no target of a second-row pair around a proper third-row pair. -/
def Clear (R : Rows) (x y : O) : Prop := R 2 x y → ∀ a t, x < a → a < t → t < y → ¬ R 3 a t

theorem global_clear (hR : presents (· ≤ 3) false R) {T z x y : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) {v : RowAnswer} (tr : GlobalRead T x y v) : Clear R x y := by
  have d1 : ∀ {p q : O}, R 2 p q → R 1 p q := fun h => presented_row_down hR (by decide) (by decide) (by decide) h
  induction tr with
  | base xy yt => intro _ a t _ at' ty e; exact (first a t at' e).not_gt (ty.trans_le yt)
  | hardCut mark xb by' => intro h; exact (mark.hard hR first zt edge _ xb _ by' (d1 h)).elim
  | @hardShift b x y v mark xp xy inner ih =>
    intro h a t xa at' ty e
    have hw := mark.hard hR first zt edge
    obtain ⟨a, rfl⟩ := exists_add_of_le (le_self_add.trans xa.le)
    obtain ⟨t, rfl⟩ := exists_add_of_le (le_self_add.trans at'.le)
    rw [add_lt_add_iff_left] at xa at' ty
    exact ih ((shift_iff_N hR (by decide) hw y x xy.le 2 (by decide) (by decide)).1 h) a t xa at' ty
      ((shift_iff_N hR (by decide) hw t a at'.le 3 (by decide) (by decide)).1 e)
  | minCut ap ae xm my =>
    intro h; exact ((boost_stage hR first zt edge ap ae).min1 _ xm (rowOne_between hR (by decide) xm.le my (d1 h))).elim
  | minRoot ap ae eval my yw =>
    intro h; exact (Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) my h (boost_stage hR first zt edge ap ae).min1).elim
  | @minShift i x y v ap ae xp xy inner ih =>
    intro h a t xa at' ty e
    have m : Min1 (R 1) (towerM T i) := (boost_stage hR first zt edge ap ae).min1
    obtain ⟨a, rfl⟩ := exists_add_of_le (le_self_add.trans xa.le)
    obtain ⟨t, rfl⟩ := exists_add_of_le (le_self_add.trans at'.le)
    rw [add_lt_add_iff_left] at xa at' ty
    exact ih ((min1_shift_iff_N_all hR (by decide) m (by decide : 1 ≤ 2) (by decide) xp (xp.trans xy)).1 h) a t xa at' ty
      ((min1_shift_iff_N_all hR (by decide) m (by decide : 1 ≤ 3) (by decide) (xp.trans xa) ((xp.trans xa).trans at')).1 e)

theorem component_clear (hR : presents (· ≤ 3) false R) {T z x y : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) {v : RowAnswer} (tr : ComponentRead T x y v) : Clear R x y := by
  have d1 : ∀ {p q : O}, R 2 p q → R 1 p q := fun h => presented_row_down hR (by decide) (by decide) (by decide) h
  have m : Min1 (R 1) (epsilonRoot T) := boost_frontier_min1 hR first zt edge
  induction tr with
  | old _ tr => exact global_clear hR first zt edge tr
  | cut xl ly => intro h; exact (m _ xl (rowOne_between hR (by decide) xl.le ly (d1 h))).elim
  | root ly _ => intro h; exact (Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) ly h m).elim
  | @shift x y v xp xy inner ih =>
    intro h a t xa at' ty e
    obtain ⟨a, rfl⟩ := exists_add_of_le (le_self_add.trans xa.le)
    obtain ⟨t, rfl⟩ := exists_add_of_le (le_self_add.trans at'.le)
    rw [add_lt_add_iff_left] at xa at' ty
    exact ih ((min1_shift_iff_N_all hR (by decide) m (by decide : 1 ≤ 2) (by decide) xp (xp.trans xy)).1 h) a t xa at' ty
      ((min1_shift_iff_N_all hR (by decide) m (by decide : 1 ≤ 3) (by decide) (xp.trans xa) ((xp.trans xa).trans at')).1 e)

/-- A second-row pair with a proper third-row pair strictly inside ends at or above `L * ω`. -/
theorem nested_ge (hR : presents (· ≤ 3) false R) {T z x a t y : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) (xa : x < a) (at' : a < t) (ty : t < y) (h : R 2 x y) (e : R 3 a t) : epsilonRoot T * ω ≤ y := by
  by_contra! lt
  obtain ⟨v, tr⟩ := ComponentRead.total (zero_le.trans_lt zt) y lt x ((xa.trans at').trans ty)
    (GlobalRead.total hR first zt edge)
  exact component_clear hR first zt edge tr h a t xa at' ty e

/-! ### The pattern -/

/-- Four points 0 < 1 < 2 < 3 with 0 ≤₂ 3 and 1 ≤₃ 2 (and what follows from this). -/
def nestRel (k i j : ℕ) : Bool :=
  decide (i ≤ j) && (decide (k = 0) || decide (i = j) || (decide (i = 0) && (decide (k = 1) || (decide (k = 2) && decide (j = 3))))
    || (decide (i = 1) && decide (j = 2)))
def nest : ℕ := RnPatternWQODichotomy.encodePattern 3 4 nestRel

theorem nest_size : size nest = 4 := RnPatternWQODichotomy.encodePattern_size _ _ _

theorem nest_rel {k i j : ℕ} (a : k ≤ 3) (p : i < 4) (q : j < 4) : rel nest k i j ↔ nestRel k i j = true := by
  cases k with
  | zero => simp [nestRel, rel]
  | succ k => simp [nest, RnPatternWQODichotomy.encodePattern_rel (Nat.succ_pos _) a p q]

theorem bool_law : ∀ a b c d e f : Bool, (a && (!b || c) && (!b || !d || e) && (!c || !f || !e || b)) = true →
    a = true ∧ (b = true → c = true) ∧ (b = true → d = true → e = true) ∧ (c = true → f = true → e = true → b = true) := by
  decide

theorem nest_check : ∀ (k : Fin 3) (i j l : Fin 4), (nestRel (k+1) i i && (!nestRel (k+1) i j || nestRel k i j) &&
    (!nestRel (k+1) i j || !nestRel (k+1) j l || nestRel (k+1) i l) &&
    (!nestRel k i j || !nestRel k j l || !nestRel (k+1) i l || nestRel (k+1) i j)) = true := by decide

theorem nest_pattern : pattern 3 nest := by
  refine ⟨by rw [nest_size]; decide, ?_⟩
  intro k a x i y j z l
  rw [nest_size] at i j l
  simp only [nest_rel a i i, nest_rel a i j, nest_rel a j l, nest_rel a i l,
    nest_rel (le_of_lt a) i j, nest_rel (le_of_lt a) j l]
  exact bool_law _ _ _ _ _ _ (nest_check ⟨k, a⟩ ⟨x, i⟩ ⟨y, j⟩ ⟨z, l⟩)

/-- The value of the pattern is at least `L * ω`. -/
theorem nest_ge (hR : presents (· ≤ 3) false R) {T z : O} (first : RowTargetsAbove R 3 T) (zt : z < T) (edge : R 3 z T) :
    epsilonRoot T * ω ≤ canonicalValue 3 nest := by
  obtain ⟨f, cov, great⟩ := (canonicalValue_spec nest_pattern).1
  have s := nest_size
  let p : Fin 4 → Fin (size nest) := fun i => ⟨i, by omega⟩
  have cb := canonicalValue_lt_coreBoundN nest_pattern
  have agree := all_row_coreAgreement_N hR (by decide : 1 ≤ 3) (fun _ _ h => h)
  have r : ∀ k, 1 ≤ k → k ≤ 3 → ∀ i j : Fin 4, nestRel k i j = true → R k (f (p i)) (f (p j)) := fun k k1 k3 i j h =>
    (agree (f (p j)) ((great.2 (Set.mem_range_self _)).trans cb.le) k k3 _).2.2 (cov.2 k k3 _ _ ((nest_rel k3 i.2 j.2).2 h))
  have lt : ∀ i j : Fin 4, i < j → f (p i) < f (p j) := fun i j h => cov.1 h
  exact (nested_ge hR first zt edge (lt 0 1 (by decide)) (lt 1 2 (by decide)) (lt 2 3 (by decide))
    (r 2 (by decide) (by decide) 0 3 (by decide)) (r 3 (by decide) (by decide) 1 2 (by decide))).trans
    (great.2 (Set.mem_range_self _))

/-! ### The first new wall -/

theorem frontier_lt (hR : presents (· ≤ 3) false R) {T z : O} (first : RowTargetsAbove R 3 T) (zt : z < T) (edge : R 3 z T) :
    T * boostLimit < epsilonRoot T * ω := by
  have lp := (boost_frontier_limitWalls hR first zt edge).1
  simpa [epsilonRoot] using (Ordinal.isNormal_mul_right lp).strictMono Ordinal.one_lt_omega0

/-- `L * ω` has no second-row predecessor. -/
theorem no_two_below (hR : presents (· ≤ 3) false R) {T z : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) : ∀ q < epsilonRoot T * ω, ¬ R 2 q (epsilonRoot T * ω) := by
  have m : Min1 (R 1) (epsilonRoot T) := boost_frontier_min1 hR first zt edge
  have L0 : 0 < epsilonRoot T := (boost_frontier_limitWalls hR first zt edge).1
  have Lw : epsilonRoot T < epsilonRoot T * ω := frontier_lt hR first zt edge
  have fix : epsilonRoot T + epsilonRoot T * ω = epsilonRoot T * ω := by
    conv_lhs => rw [← mul_one_add, Ordinal.one_add_omega0]
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro hq h
    rcases lt_trichotomy q (epsilonRoot T) with l | l | l
    · exact m q l (rowOne_between hR (by decide) l.le Lw.le (presented_row_down hR (by decide) (by decide) (by decide) h))
    · exact Walls3LaneMin1Source.not_min1_of_rowTwo hR (by decide) hq h (l ▸ m)
    · obtain ⟨p, rfl⟩ := exists_add_of_le l.le
      have p0 : 0 < p := by simpa using l
      have pq : p < epsilonRoot T + p := by
        by_contra! no
        exact (left_translation_fixed_ge_omega L0 (le_antisymm no le_add_self)).not_gt (le_add_self.trans_lt hq)
      exact ih p pq (pq.trans hq) ((min1_shift_iff_N_all hR (by decide) m (by decide : 1 ≤ 2) (by decide) p0
        (L0.trans Lw)).1 (by rwa [fix]))

/-- The first new wall is above `L * ω`. -/
theorem first_roof_gt (hR : presents (· ≤ 3) false R) {T z : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) : epsilonRoot T * ω < lhB R (coreBoundN 3) boostLimit := by
  have L0 : 0 < epsilonRoot T := (boost_frontier_limitWalls hR first zt edge).1
  refine (boost_first_roof_ge_root_omega hR first zt edge).lt_of_ne fun e => ?_
  have hw : HardWall R (epsilonRoot T * ω) := by
    have := lhB_wall (boost_frontier_in_domain hR first zt edge); rwa [← e] at this
  have lim : Order.IsSuccLimit (epsilonRoot T * ω) :=
    Ordinal.isSuccLimit_mul_right L0 Ordinal.isSuccLimit_omega0
  exact hw _ le_rfl _ (lt_add_one _) (Walls3LaneTopType.rowOne_succ_of_noRowTwoPred hR (by decide)
    lim.bot_lt (fun b hb => ⟨Order.succ b, Order.lt_succ b, lim.succ_lt hb⟩) (no_two_below hR first zt edge))

/-- The first new wall is at most the value of the pattern. -/
theorem first_roof_le_nested (hR : presents (· ≤ 3) false R) {T z : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) : lhB R (coreBoundN 3) boostLimit ≤ canonicalValue 3 nest := by
  have hw : HardWall R (canonicalValue 3 nest) := canonical_hardWall_N (by decide) hR ⟨_, _, nest_pattern, rfl⟩
  have idx := boost_frontier_in_domain hR first zt edge
  have spec := (kappaB_spec hR (by decide) idx).2
  rw [boost_frontier_kappa_unconditional hR first zt edge] at spec
  by_contra! lt
  exact hw _ ((frontier_lt hR first zt edge).le.trans (nest_ge hR first zt edge)) _ lt spec.1

/-- If no hard wall lies between `L * ω` and the value of the pattern, the first new wall is this value. -/
theorem first_roof_eq_nested (hR : presents (· ≤ 3) false R) {T z : O} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) (gap : ∀ y, epsilonRoot T * ω < y → y < canonicalValue 3 nest → ¬ HardWall R y) :
    lhB R (coreBoundN 3) boostLimit = canonicalValue 3 nest ∧ lhB R (coreBoundN 3) boostLimit ∈ canonicalRange 3 := by
  have e : lhB R (coreBoundN 3) boostLimit = canonicalValue 3 nest := by
    refine (first_roof_le_nested hR first zt edge).eq_of_not_lt fun lt => ?_
    exact gap _ (first_roof_gt hR first zt edge) lt (lhB_wall (boost_frontier_in_domain hR first zt edge))
  exact ⟨e, by rw [e]; exact ⟨_, nest_pattern, rfl⟩⟩

/-- If the first new wall is a value, a least counterexample has an epsilon number above `boostLimit` as index. -/
theorem next_missing {T z H₀ : O} (first : RowTargetsAbove (canon (· ≤ 3) false) 3 T) (zt : z < T)
    (edge : canon (· ≤ 3) false 3 z T) (ok : lhB (canon (· ≤ 3) false) (coreBoundN 3) boostLimit ∈ canonicalRange 3)
    (hB : H₀ < coreBoundN 3) (hmin : IsLeastNonPosWall (canon (· ≤ 3) false) 3 H₀) :
    ∃ i < thetaB (canon (· ≤ 3) false) (coreBoundN 3), lhB (canon (· ≤ 3) false) (coreBoundN 3) i = H₀ ∧
      boostLimit < i ∧ ω ^ i = i := by
  obtain ⟨i, hi, e, Ci, eps⟩ := least_missing_R3_index_strictly_above_R2 first zt edge hB hmin
  refine ⟨i, hi, e, (boostLimit_le_every_larger_epsilon Ci eps).lt_of_ne fun h => hmin.2.1 ?_, eps⟩
  rw [posMinSet_eq_canonicalRange (by omega) (presents_canon (· ≤ 3) false), ← e, ← h]
  exact ok

#print axioms converse_iff_epsilon
#print axioms converse_three_iff
#print axioms nested_ge
#print axioms nest_ge
#print axioms first_roof_gt
#print axioms first_roof_le_nested
#print axioms first_roof_eq_nested
#print axioms next_missing
end LogicUnity.CrossRepo.RoadWalls3FirstRoof
