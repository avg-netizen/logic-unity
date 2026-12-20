import LogicUnity.CrossRepo.JointPinsClosureFiniteEndAdvance
import LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy

/-!
# High-Roof Proper-Pin Failing-Row Elimination, Sharp Roof Trapping, and an `ω`-Chain of Finite-End Stuck Limits

Building directly on `JointPinsClosureFiniteEndAdvance`, `JointPinsClosureFailingRowAnatomy`,
and `JointPinsClosureStrictDropRestart` for the `E`-side of `JOINTPINS` (Active Target 2),
we prove two main results:

## 1. Complete elimination of high-roof (`r < y n < δ`) proper-pin failing rows at `M*`
At any least stuck limit `d = M*` with `D : FiniteEndBand hreg q d a p t t δ b r`
(`b = a ∨ p ⋖ b`, `b ⋖ r`) and `J : LeastObstructionBound δ`:
- Every row `e : E n x y` with `r < y n < δ` and ANY proper pin `j < n` with `d ≤ y j`
  satisfies `FixThrough d n x y` unconditionally (no `y j ≤ c` assumption is needed because
  `t ⋖ s' ⋖ δ` forces `y j ≤ t`, no `ForcedDrop` assumption is needed, and the roof
  threshold is tightened from `a + 3` to the exact band top `r ∈ {a + 1, a + 2}`).
  Moreover, `a ≤ y j` yields `FixThrough a n x y`, while `d ≤ y j < a` yields
  `x j = y j ∧ FixThrough d n x y`.
- Consequently, every failing row (`¬FixThrough d n x y`) with `r < y n < δ` has NO proper
  pins at or above `d` (`∀ j < n, y j < d`); if it is isolated (`∀ c < d, FixThrough c n x y`),
  then `x n < y n` is forced and every proper pin is fixed strictly below `d`.
- Applied to the isolated failing row with a proper pin `d < y k₀` from
  `stuck_regionLimit_failing_row_refined`, this forces `y n ≤ r < t`: both the top-roof
  branch `x n = s' ∧ y n = s'` and the entire open interval `(r, t]` are eliminated.
- **Sharpness**: `D.first : Motion (o) p d a` is itself an explicit isolated failing row at `d`
  with proper pin `y 1 = a > d` and roof `y 2 = p ≤ r` (with `p = r` when `b = a`), so the
  roof bound `y n ≤ r` is tight.

## 2. Reusable finite-end advance step and an `ω`-chain of stuck limits strictly below `x i`
- Given any `Region q t δ` below a moving witness `e : E n x y` (`t < x n`, `y n < δ`,
  `q < x i < y i ≤ t`) at `MinimalMixed t δ` and `LeastObstructionBound δ`, passing to the
  least `StuckLimit q M* t δ` yields a `QuietObstruction q M* t δ`, a `FiniteEndBand` at
  `c = t`, a `RestartRegion a r t δ`, and a strictly higher `Region w t δ` with
  `q < M* < a ≤ r < w < x i`.
- Iterating this step from `S < C` yields a strictly increasing `ω`-chain
  `q₀ < M*₀ < w₀ < M*₁ < w₁ < ⋯ < x i < t` of least stuck limits and `FiniteEndBand`s
  at the same `(t, δ)`, bounded above by a genuine `RegionLimit q₀ M_ω t δ` with `M_ω < x i`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure JointPinsClosureStrictDropRestart
  JointPinsClosureLeastBoundTower JointPinsClosureFailingRowAnatomy
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosureStuckLimit
  (QuietObstruction StuckLimit BelowStuckLimitDichotomy
   least_stuck_limit_dichotomy stuck_limit_quietObstruction)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t δ : Ω} {m n i : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-! ## Section 1: High-roof proper-pin failing-row elimination at a `FiniteEndBand` -/

/-- At a `FiniteEndBand` with `c = t` and `LeastObstructionBound δ`, every row `E n x y` with
roof `r < y n < δ` and any proper pin `j < n` satisfying `d ≤ y j` automatically satisfies
`FixThrough d n x y`. Moreover, `a ≤ y j` yields `FixThrough a n x y`, and `d ≤ y j < a`
yields `x j = y j ∧ FixThrough d n x y`. -/
theorem finiteEnd_fixThrough_of_proper_pin
    (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ)
    (e : E n x y) (hr : r < y n) (hyn : y n < δ)
    (j : i < n) (hdy : d ≤ y i) :
    FixThrough d n x y ∧
      (a ≤ y i → FixThrough a n x y) ∧
      (y i < a → x i = y i) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s', ws'⟩ := exists_covBy_of_noMaxOrder t
  have hs'δ : s' ⋖ δ := (finite_end_bound hreg D.stuck J).2 s' ws'
  have hyn_le : y n ≤ s' := hs'δ.le_of_lt hyn
  have hyi_le_t : y i ≤ t := ws'.le_of_lt ((e.shape.right i n j le_rfl).trans_le hyn_le)
  rcases lt_or_ge (y i) a with hlt | hge
  · have hdx : d ≤ x i := D.stuck.limit.floor e hyn j hdy hyi_le_t
    have hxr : x i ≤ r :=
      ((e.shape.le i j.le).trans_lt hlt).le.trans (D.layer_top hreg).le
    obtain ⟨hxy, hfix⟩ := D.touch hreg e hyn hr j hdx hxr hyi_le_t
    exact ⟨hfix, fun ha => (hlt.not_ge ha).elim, fun _ => hxy⟩
  · have hfix_a : FixThrough a n x y :=
      D.fixed hreg ws' e hr hyn (Or.inl hyn_le) j hge hyi_le_t
    have hfix_d : FixThrough d n x y := fixThrough_mono_left D.first.1.le hfix_a
    exact ⟨hfix_d, fun _ => hfix_a, fun hlt => (hlt.not_ge hge).elim⟩

/-- Any row failing `FixThrough d` with roof `r < y n < δ` has no proper pins at or above `d`. -/
theorem finiteEnd_failing_row_no_proper_pin_ge
    (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ)
    (e : E n x y) (hr : r < y n) (hyn : y n < δ)
    (hfail : ¬FixThrough d n x y) :
    ∀ k < n, y k < d := by
  intro k hk
  by_contra! hge
  exact hfail (finiteEnd_fixThrough_of_proper_pin hreg D J e hr hyn hk hge).1

/-- Any isolated failing row at `d` (`∀ c < d, FixThrough c n x y` and `¬FixThrough d n x y`)
with roof `r < y n < δ` must strictly move its roof (`x n < y n`) and fix every proper pin
strictly below `d`. -/
theorem finiteEnd_isolated_failing_row_of_roof_gt_r
    (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ)
    (e : E n x y) (hr : r < y n) (hyn : y n < δ)
    (hbelow : ∀ c < d, FixThrough c n x y)
    (hfail : ¬FixThrough d n x y) :
    x n < y n ∧ ∀ k < n, x k = y k ∧ y k < d := by
  have hall_lt : ∀ k < n, y k < d :=
    finiteEnd_failing_row_no_proper_pin_ge hreg D J e hr hyn hfail
  have hall_fix : ∀ k < n, x k = y k ∧ y k < d := fun k hk =>
    fixThrough_below_pin_fixed e hbelow hk ((e.shape.le k hk.le).trans_lt (hall_lt k hk))
  have hstrict : x n < y n := by
    refine (e.shape.le n le_rfl).lt_of_ne ?_
    intro heq
    have hdyn : d < y n := fixThrough_below_lt_roof e hbelow hfail
    obtain ⟨k, hkn, hdxk, hlt⟩ :=
      fixThrough_below_exists_proper_moving_ge e hbelow hfail (heq.symm ▸ hdyn.le) heq
    exact (hall_lt k hkn).not_ge (hdxk.trans hlt.le)
  exact ⟨hstrict, hall_fix⟩

/-- Every failing row at `d` with a proper pin `d ≤ y k` and `y n < δ` must have roof `y n ≤ r`
(strictly below `t`). -/
theorem finiteEnd_failing_row_with_proper_pin_roof_le_r
    (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ)
    (e : E n x y) (hyn : y n < δ) (hk : i < n) (hdy : d ≤ y i)
    (hfail : ¬FixThrough d n x y) :
    y n ≤ r ∧ y n < t := by
  have hle : y n ≤ r := le_of_not_gt fun hr =>
    hfail (finiteEnd_fixThrough_of_proper_pin hreg D J e hr hyn hk hdy).1
  exact ⟨hle, hle.trans_lt D.below⟩

/-- Refined failing-row anatomy at a `FiniteEndBand` stuck limit `d`: the isolated failing row
from `stuck_regionLimit_failing_row_refined` is trapped strictly below `t` with roof `y n ≤ r`
(where `b = a ∨ p ⋖ b` and `b ⋖ r`), completely eliminating both the `x n = s' ∧ y n = s'`
branch and the entire `(r, t]` interval. -/
theorem finiteEnd_stuck_failing_row_trapped_le_r
    (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ) :
    ∃ (m : ℕ) (u v : ℕ → Ω) (k₀ : ℕ),
      E m u v ∧ k₀ < m ∧
      u 0 ≤ d ∧
      (∀ k < k₀, u k = v k ∧ v k < d) ∧
      (∀ k, k₀ ≤ k → k < m → d ≤ u k ∧ d < v k) ∧
      d < v k₀ ∧ v k₀ < v m ∧ v m ≤ r ∧ v m < t ∧
      d < u m ∧
      (∃ k ≤ m, d ≤ u k ∧ u k < v k) ∧
      (∀ c < d, FixThrough c m u v) ∧
      ¬FixThrough d m u v ∧
      ((ForcedDrop m u v d ∨ CanSlideBelowRoof m u v d) ∧
       ¬(ForcedDrop m u v d ∧ CanSlideBelowRoof m u v d)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s', ws'⟩ := exists_covBy_of_noMaxOrder t
  have hs'δ : s' ⋖ δ := (finite_end_bound hreg D.stuck J).2 s' ws'
  obtain ⟨m, u, v, k₀, e, hvm, hk₀m, hu0, hlow, hhigh, hdv, _, hroof, hmov, _,
    hbelow, hfail, hdich, _, _⟩ :=
    stuck_regionLimit_failing_row_refined hreg D.stuck.base D.stuck.limit D.stuck.lt
      D.stuck.stuck ws' hs'δ
  obtain ⟨hvm_le_r, hvm_lt_t⟩ :=
    finiteEnd_failing_row_with_proper_pin_roof_le_r hreg D J e hvm hk₀m hdv.le hfail
  have hdu : d < u m := by
    rcases hroof with ⟨hdu, _⟩ | ⟨_, hvms'⟩
    · exact hdu
    · exact absurd (hvms' ▸ hvm_lt_t) ws'.lt.asymm
  exact ⟨m, u, v, k₀, e, hk₀m, hu0, hlow, hhigh, hdv,
    e.shape.right k₀ m hk₀m le_rfl, hvm_le_r, hvm_lt_t, hdu, hmov, hbelow, hfail, hdich⟩

/-- **Sharpness of the `y n ≤ r` bound**: `D.first : Motion (o) p d a` is itself an explicit
isolated failing row at `d` with proper pin `y 1 = a > d` and roof `y 2 = p ≤ r` (with `p = r`
when `b = a`). -/
theorem finiteEnd_first_motion_is_isolated_failing_row
    (D : FiniteEndBand hreg q d a p t t δ b r)
    (N : b = a ∨ p ⋖ b) :
    E 2 (triple (o) d p) (triple (o) a p) ∧
      p ≤ r ∧
      (b = a → p = r) ∧
      (∀ c < d, FixThrough c 2 (triple (o) d p) (triple (o) a p)) ∧
      ¬FixThrough d 2 (triple (o) d p) (triple (o) a p) := by
  have hp_eq_r : b = a → p = r := fun hba =>
    D.band.step.unique_right (hba ▸ D.step)
  have hp_le_r : p ≤ r := by
    rcases N with hba | hpb
    · exact (hp_eq_r hba).le
    · exact (hpb.lt.trans D.step.lt).le
  have hbelow : ∀ c < d, FixThrough c 2 (triple (o) d p) (triple (o) a p) := by
    intro c hcd
    obtain ⟨w, hcw, hwd, _, Rw⟩ := D.stuck.limit.2 c hcd
    have hpδ : p < δ := (hp_le_r.trans_lt D.below).trans D.stuck.base.bound
    have ha_le_t : a ≤ t := (D.layer_top hreg).le.trans D.below.le
    have hfix_w : FixThrough w 2 (triple (o) d p) (triple (o) a p) :=
      Rw.fixed 2 (triple (o) d p) (triple (o) a p) D.first.2 hpδ 1 (by decide)
        (hwd.trans D.first.1).le ha_le_t
    exact fixThrough_mono_left hcw.le hfix_w
  have hfail : ¬FixThrough d 2 (triple (o) d p) (triple (o) a p) := by
    intro hfix
    obtain ⟨f, hf, hfix_f⟩ := hfix {d, a} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact D.first.1.trans D.band.step.lt
      · exact D.band.step.lt)
    have hfd : f d = d := hfix_f d (by simp) le_rfl
    have hfa : f a = d := hf.pin 1 (by decide) (show a ∈ ({d, a} : Finset Ω) by simp)
    have hmono : f d < f a := hf.mono d (by simp) a (by simp) D.first.1
    rw [hfd, hfa] at hmono
    exact lt_irrefl d hmono
  exact ⟨D.first.2, hp_le_r, hp_eq_r, hbelow, hfail⟩

/-! ## Section 2: Reusable finite-end advance step and `ω`-chain of stuck limits -/

include hreg in
/-- Helper: at `LeastObstructionBound δ`, the supremum `M` from `regionLimit_of_minimalMixed`
traps every `RestartObstruction` starting below `M`, yielding a `StuckLimit q M t δ`. -/
theorem stuckLimit_of_region_and_witness
    (J : LeastObstructionBound δ) (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ M, StuckLimit q M t δ ∧ M < x i ∧
      (∀ w, q ≤ w → Region w t δ → w < x i → w < M) := by
  obtain ⟨M, L, M_lt, hM, M_stuck⟩ :=
    regionLimit_of_minimalMixed hreg K T e h v j g l u
  have M_reach : Reach M t := (L.reach hreg (M_lt.trans (l.trans_le u)).le).2
  have trap : ∀ b' d', q ≤ b' → b' < M → RestartObstruction b' d' t δ → d' < M := by
    intro b' d' _ b'M U'
    have d'_le : d' ≤ M := by
      by_contra hgt
      have Md' : M < d' := lt_of_not_ge hgt
      obtain ⟨r', _, R', _, _, _, _⟩ := U'.next M b'M.le Md' M_reach
      exact M_stuck r' R'
    refine d'_le.lt_of_ne ?_
    intro hd'
    subst d'
    obtain ⟨a', p', w', d'', B', _, _, Rw', _, _, da', pb', w'd'', d''_lt⟩ :=
      least_obstruction_bound_advance_witness hreg J U' e h v j M_lt l u
    have Mw' : M < w' := da'.trans (B'.step.lt.trans pb')
    exact (hM w' (L.1.le.trans Mw'.le) Rw' (w'd''.trans d''_lt)).not_ge Mw'.le
  exact ⟨M, ⟨L, M_stuck, trap⟩, M_lt, hM⟩

/-- Reusable step theorem: given any `Region q t δ` below a moving witness `e : E n x y` at
`LeastObstructionBound δ` and `MinimalMixed t δ`, there exist a least stuck limit `M*`, a
`QuietObstruction q M* t δ`, a `FiniteEndBand` at `c = t`, a `RestartRegion a r t δ`, and a
strictly higher `Region w t δ` with `q < M* < a ≤ r < w < x i`. -/
theorem stuck_limit_finiteEnd_step
    (J : LeastObstructionBound δ) (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ M' a p b r w,
      q < M' ∧ M' < a ∧ a ≤ r ∧ r < w ∧ w < x i ∧
      StuckLimit q M' t δ ∧
      BelowStuckLimitDichotomy hreg q M' t δ ∧
      QuietObstruction q M' t δ ∧
      FiniteEndBand hreg q M' a p t t δ b r ∧
      (b = a ∨ p ⋖ b) ∧
      RestartRegion a r t δ ∧
      RestartChild a r w t t δ ∧
      Region w t δ := by
  obtain ⟨M, SM, M_lt, _⟩ :=
    stuckLimit_of_region_and_witness hreg J K T e h v j g l u
  obtain ⟨M', M'_le, SM', dich⟩ :=
    least_stuck_limit_dichotomy hreg J K T e h v j l u SM M_lt
  have M'_lt : M' < x i := M'_le.trans_lt M_lt
  have Q : QuietObstruction q M' t δ :=
    stuck_limit_quietObstruction hreg K T e h v j g l u SM' M'_lt dich
  obtain ⟨a, p, b, r, D, N, R⟩ := finite_end_at_stuck hreg Q J dich
  obtain ⟨w, A, Rw, w_lt⟩ := D.advance hreg J e h v j M'_lt l u
  exact ⟨M', a, p, b, r, w, SM'.limit.1, D.first.1, (D.layer_top hreg).le, A.past, w_lt,
    SM', dich, Q, D, N, R, A, Rw⟩

/-- Unconditional `ω`-chain of `FiniteEndBand` stuck limits strictly below `x i < t` in any
stage-one gap `S < C`, together with a genuine `RegionLimit q₀ M_ω t δ` above the entire chain
(still strictly below `x i`). -/
theorem omega_stuck_limit_finiteEnd_chain_in_gap (gap : S < C) :
    ∃ (δ t : Ω) (n i : ℕ) (x y : ℕ → Ω) (qseq Mseq : ℕ → Ω) (Mω : Ω),
      δ ≤ S ∧
      LeastObstructionBound δ ∧
      MinimalMixed t δ ∧
      E n x y ∧ t < x n ∧ y n < δ ∧ i < n ∧ x i < y i ∧ y i ≤ t ∧
      StrictMono qseq ∧
      StrictMono Mseq ∧
      (∀ k, qseq k < Mseq k ∧ Mseq k < qseq (k + 1) ∧ qseq k < x i) ∧
      (∀ k, Region (qseq k) t δ) ∧
      (∀ k, ∃ a p b r,
        StuckLimit (qseq k) (Mseq k) t δ ∧
        BelowStuckLimitDichotomy hreg (qseq k) (Mseq k) t δ ∧
        QuietObstruction (qseq k) (Mseq k) t δ ∧
        FiniteEndBand hreg (qseq k) (Mseq k) a p t t δ b r ∧
        (b = a ∨ p ⋖ b) ∧
        RestartRegion a r t δ ∧
        RestartChild a r (qseq (k + 1)) t t δ ∧
        Mseq k < a ∧ a ≤ r ∧ r < qseq (k + 1)) ∧
      RegionLimit (qseq 0) Mω t δ ∧
      Mω < x i ∧
      (∀ k, qseq k < Mω ∧ Mseq k < Mω) := by
  classical
  obtain ⟨δ, q₀, t, _, n, x, y, i, hδ, J, K, T₀, e, h, v, j, g, l, u, _, _, _, _, _⟩ :=
    unconditional_same_max_tower_in_gap hreg gap
  let StepState := {q : Ω // Region q t δ ∧ q < x i}
  have step : ∀ s : StepState,
      ∃ s' : StepState, ∃ M' a p b r,
        s.1 < M' ∧ M' < a ∧ a ≤ r ∧ r < s'.1 ∧
        StuckLimit s.1 M' t δ ∧
        BelowStuckLimitDichotomy hreg s.1 M' t δ ∧
        QuietObstruction s.1 M' t δ ∧
        FiniteEndBand hreg s.1 M' a p t t δ b r ∧
        (b = a ∨ p ⋖ b) ∧
        RestartRegion a r t δ ∧
        RestartChild a r s'.1 t t δ := by
    intro s
    obtain ⟨M', a, p, b, r, w, hqM, hMa, har, hrw, hwxi, SM', dich, Q, D, N, R, A, Rw⟩ :=
      stuck_limit_finiteEnd_step hreg J K s.2.1 e h v j s.2.2 l u
    exact ⟨⟨w, Rw, hwxi⟩, M', a, p, b, r, hqM, hMa, har, hrw, SM', dich, Q, D, N, R, A⟩
  let st : ℕ → StepState := Nat.rec ⟨q₀, T₀, g⟩ (fun _ s => (step s).choose)
  let qseq : ℕ → Ω := fun k => (st k).1
  let Mseq : ℕ → Ω := fun k => (step (st k)).choose_spec.choose
  have hstep : ∀ k, ∃ a p b r,
      qseq k < Mseq k ∧ Mseq k < a ∧ a ≤ r ∧ r < qseq (k + 1) ∧
      StuckLimit (qseq k) (Mseq k) t δ ∧
      BelowStuckLimitDichotomy hreg (qseq k) (Mseq k) t δ ∧
      QuietObstruction (qseq k) (Mseq k) t δ ∧
      FiniteEndBand hreg (qseq k) (Mseq k) a p t t δ b r ∧
      (b = a ∨ p ⋖ b) ∧
      RestartRegion a r t δ ∧
      RestartChild a r (qseq (k + 1)) t t δ := by
    intro k
    exact (step (st k)).choose_spec.choose_spec
  have hlink : ∀ k, qseq k < Mseq k ∧ Mseq k < qseq (k + 1) ∧ qseq k < x i := by
    intro k
    obtain ⟨a, p, b, r, h1, h2, h3, h4, _⟩ := hstep k
    exact ⟨h1, h2.trans (h3.trans_lt h4), (st k).2.2⟩
  have hq_mono : StrictMono qseq :=
    strictMono_nat_of_lt_succ fun k => (hlink k).1.trans (hlink k).2.1
  have hM_mono : StrictMono Mseq :=
    strictMono_nat_of_lt_succ fun k => (hlink k).2.1.trans (hlink (k + 1)).1
  have hReg : ∀ k, Region (qseq k) t δ := fun k => (st k).2.1
  let Bset : Set Ω := {m | ∀ k, qseq k < m}
  have hxi_mem : x i ∈ Bset := fun k => (hlink k).2.2
  obtain ⟨Mω, hMω_mem, hMω_min⟩ := (@wellFounded_lt Ω _ _).has_min Bset ⟨x i, hxi_mem⟩
  have hMω_le : Mω ≤ x i := le_of_not_gt (hMω_min (x i) hxi_mem)
  have hLω : RegionLimit (qseq 0) Mω t δ := by
    refine ⟨hMω_mem 0, ?_⟩
    intro z hz
    have hnot : ¬ ∀ k, qseq k < z := fun H => hMω_min z H hz
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    exact ⟨qseq (k + 1), hk.trans_lt (hq_mono (Nat.lt_succ_self k)),
      hMω_mem (k + 1), (hq_mono.monotone (Nat.zero_le (k + 1))), hReg (k + 1)⟩
  obtain ⟨s, _⟩ := K.local_lower hreg (hReg 0) e h v j (hlink 0).2.2 l u
  have hZ := hLω.no_finite hreg (hMω_le.trans_lt (l.trans_le u)) (hReg 0).bound e j
    hMω_le l s (h.trans_le (e.shape.le n le_rfl))
  have hMω_lt : Mω < x i := hMω_le.lt_of_ne (fun heq => hZ (NearLayer.of_le heq.ge))
  refine ⟨δ, t, n, i, x, y, qseq, Mseq, Mω, hδ, J, K, e, h, v, j, l, u,
    hq_mono, hM_mono, hlink, hReg, ?_, hLω, hMω_lt, fun k =>
      ⟨hMω_mem k, (hlink k).2.1.trans (hMω_mem (k + 1))⟩⟩
  intro k
  obtain ⟨a, p, b, r, _, hMa, har, hrq, SM', dich, Q, D, N, R, A⟩ := hstep k
  exact ⟨a, p, b, r, SM', dich, Q, D, N, R, A, hMa, har, hrq⟩

end LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim

#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.finiteEnd_fixThrough_of_proper_pin
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.finiteEnd_failing_row_no_proper_pin_ge
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.finiteEnd_isolated_failing_row_of_roof_gt_r
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.finiteEnd_failing_row_with_proper_pin_roof_le_r
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.finiteEnd_stuck_failing_row_trapped_le_r
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.finiteEnd_first_motion_is_isolated_failing_row
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.stuckLimit_of_region_and_witness
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.stuck_limit_finiteEnd_step
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteEndFailingElim.omega_stuck_limit_finiteEnd_chain_in_gap
