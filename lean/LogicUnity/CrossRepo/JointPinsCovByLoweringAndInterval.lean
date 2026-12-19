import LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
import LogicUnity.CrossRepo.JointPinsQFreeResetReduction
import LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
import LogicUnity.CrossRepo.JointPinsSuccessorInterval
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Universal `covBy`/`IterSucc` Top-Lowering, Limit-Roof `w1Thresh` Bounds,
and Direct `IntervalAt` Obstructions

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All results are **unconditional in ZFC** (arbitrary well-order `Ω` with `[LinearOrder Ω] [WellFoundedLT Ω]`,
no normal measure, no large-cardinal hypothesis, no `NoMaxOrder`, no `sorry`, no `native_decide`).

## Main results

1. **Universal `covBy` / `IterSucc` top-lowering laws across arbitrary-width `E m`-rows** (`Part 1`):
   - `iterSucc_mono_base`: in any linear order, `a ≤ c → IterSucc k a a' → IterSucc k c c' → a' ≤ c'`.
   - `E_lower_terminal_fixed_covBy` / `E_lower_terminal_fixed_iterSucc`: if `E m u v` (`m ≥ 1`) has
     terminal fixed coordinate `u m = v m = b` with `IterSucc k a b` and `v (m - 1) < a`, then
     lowering the terminal fixed coordinate from `b` to `a` preserves `E m`.
   - `E_lower_top_pair_covBy` / `E_lower_top_pair_iterSucc`: if `E m u v` (`m ≥ 1`) has
     `IterSucc k a (u m)`, `IterSucc k c (v m)`, `u (m - 1) < a`, `v (m - 1) < c`, and `a ≤ c`,
     then lowering the top pair `(u m, v m)` simultaneously to `(a, c)` preserves `E m`.
   - `E_lower_top_source_iterSucc_of_limit`: generalizes `E_lower_top_source_covBy_of_limit`
     from 1 step to arbitrary finite `IterSucc k a b` at any limit roof `v m > b`.
   - `E_lower_top_source_lt_add_omega_of_limit_ordinal`: on `Ordinal`, if `a ≤ u m < a + ω` and
     `u m < v m` with `v m` a limit and `u (m - 1) < a`, then lowering `u m` to `a` preserves `E m`.

2. **Limit-roof `w1Thresh` monotonicity bounds & concrete `ε₀ + 1 + k` instantiation** (`Part 2`):
   - `E1_lower_top_source_iterSucc_of_limit` & `E1_of_E1_limit_iterSucc`: for `IterSucc k a b`,
     `r < a`, and limit `c > b`, `E 1 (r, b) (r, c)` implies `E 1 (r, a) (r, c)` and `E 1 (r, a) (r, b)`.
   - `w1Thresh_limit_le_covBy` & `w1Thresh_limit_le_iterSucc`: for `q ⋖ p`, `IterSucc k p b`, and
     limit `c > b`, `HasFailParam q p` implies `HasFailParam b c` with `w1Thresh (b, c) ≤ w1Thresh (q, p)`.
   - `not_E1_eps0_add_succ_limit` & `w1Thresh_eps0_add_succ_limit_le`: for every `k : ℕ` and every
     limit ordinal `c > ε₀ + 1 + k`, `¬ E 1 (ε₀, ε₀ + 1 + k) (ε₀, c)` and
     `w1Thresh (ε₀ + 1 + k, c) ≤ ε₀`.

3. **Direct `IntervalAt` obstructions & cofinal row sliding (no `NoMaxOrder`)** (`Part 3`):
   - `not_reach_of_force_up` & `not_E1_of_force_up`: any finite test `B` below `y` forcing `p < f p`
     on every `Copy a p B f` directly refutes `Reach p y` (for `p ≤ a`) and
     `E 1 (p, d') (p, y)` (for `d' ≤ a`).
   - `IntervalAt.slide_row_cofinal`: generalizes `IntervalAt.moving_source` to simultaneously slide
     every coordinate of an `E n`-row lying in `[p, d)` cofinally into `(t, d)` while fixing all
     coordinates `< p` and keeping `f (y n) < a`.
   - `IntervalAt.no_finiteGap_to_p` & `IntervalAt.no_covBy_to_p`: direct `IntervalAt` refutation
     (without `NoMaxOrder`) of any `E n`-row with `j < n`, `IterSucc (k + 1) (x j) (x (j + 1))`,
     `x (j + 1) < p`, `y j < p`, and `y (j + 1) = p`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** (`Part 4`).

## Honest scope

This file does **not** settle `S_E = C_E`, does **not** rule out all successor candidates for
`p* = leastFailParam`, and does **not** discharge Case B4 of `QFreeResetKeepLe` above `ε₀ · ω`
(lowering a terminal fixed pin from `p` to `q` does not lift a reset at `q` back to `p`).
-/

namespace LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsQFreeResetReduction
open LogicUnity.CrossRepo.JointPinsSuccessorInterval
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: Universal `covBy` / `IterSucc` Top-Lowering Laws -/

section TopLowering

variable {Ω : Type u} [LinearOrder Ω]

/-- Base monotonicity of `IterSucc`: if `a ≤ c` and `a'`, `c'` are `k` immediate-successor steps
above `a` and `c` respectively, then `a' ≤ c'`. -/
theorem iterSucc_mono_base : ∀ {k : ℕ} {a a' c c' : Ω},
    a ≤ c → IterSucc k a a' → IterSucc k c c' → a' ≤ c'
  | 0, _, _, _, _, hac, ha, hc => ha ▸ hc ▸ hac
  | _ + 1, _, _, _, _, hac, ⟨a₁, ha₁, hcovA⟩, ⟨c₁, hc₁, hcovC⟩ => by
    have hle := iterSucc_mono_base hac ha₁ hc₁
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_of_eq (covBy_unique_right hcovA hcovC)
    · exact (hcovA.ge_of_gt hlt).trans hcovC.le

variable [WellFoundedLT Ω]

/-- **Universal `covBy` terminal-fixed lowering:**
if `E m u v` (`m ≥ 1`) has terminal fixed coordinate `u m = v m = p` with `q ⋖ p` and
`v (m - 1) < q`, then lowering the terminal fixed coordinate from `p` to `q` preserves `E m`. -/
theorem E_lower_terminal_fixed_covBy {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hE : E m u v)
    (hum : u m = p) (hvm : v m = p) (hprev : v (m - 1) < q) :
    E m (Function.update u m q) (Function.update v m q) := by
  classical
  have hu_ne : ∀ i < m, Function.update u m q i = u i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hv_ne : ∀ i < m, Function.update v m q i = v i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hv_lt_q : ∀ i < m, v i < q := by
    intro i hi
    rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
    · exact hprev
    · exact (hE.shape.right i (m - 1) hilt (by omega)).trans hprev
  have hu_lt_q : ∀ i < m, u i < q := fun i hi =>
    (hE.shape.le i hi.le).trans_lt (hv_lt_q i hi)
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hjm
    rw [hu_ne i (by omega)]
    rcases hjm.eq_or_lt with rfl | hjlt
    · rw [Function.update_self]; exact hu_lt_q i (by omega)
    · rw [hu_ne j hjlt]; exact hE.shape.left i j hij hjm
  · intro i j hij hjm
    rw [hv_ne i (by omega)]
    rcases hjm.eq_or_lt with rfl | hjlt
    · rw [Function.update_self]; exact hv_lt_q i (by omega)
    · rw [hv_ne j hjlt]; exact hE.shape.right i j hij hjm
  · intro i him
    rcases him.eq_or_lt with rfl | hilt
    · simp [Function.update_self]
    · rw [hu_ne i hilt, hv_ne i hilt]; exact hE.shape.le i him
  · rw [Function.update_self] at hlow
    let G : Finset Ω := insert q F
    have hFG : F ⊆ G := Finset.subset_insert q F
    have hqG : q ∈ G := Finset.mem_insert_self q F
    have hlowG : ∀ z ∈ G, z < v m := by
      intro z hz
      rw [hvm]
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact hqp.lt
      · exact (hlow z hzF).trans hqp.lt
    obtain ⟨f, rf⟩ := hE.respond G hlowG
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun a ha b hb hab => rf.mono a (hFG ha) b (hFG hb) hab
    · intro z hz hzu0
      rw [hu_ne 0 hm0] at hzu0
      exact rf.fix z (hFG hz) hzu0
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hilt
      · rw [Function.update_self] at hvi
        exact absurd (hlow q hvi) (lt_irrefl q)
      · rw [hv_ne i hilt] at hvi
        rw [hu_ne i hilt, hv_ne i hilt]
        exact rf.pin i hi (hFG hvi)
    · intro z hz
      rw [Function.update_self]
      have hfq_lt : f q < p := hum ▸ rf.bound q hqG
      have hfq_le : f q ≤ q := hqp.le_of_lt hfq_lt
      exact (rf.mono z (hFG hz) q hqG (hlow z hz)).trans_le hfq_le
    · exact fun k a b hrow hab =>
        rf.keep k a b hrow fun i hi => ⟨hFG (hab i hi).1, hFG (hab i hi).2⟩

/-- **Universal `IterSucc` terminal-fixed lowering:**
lowering a terminal fixed coordinate across `k` immediate-successor steps preserves `E m`. -/
theorem E_lower_terminal_fixed_iterSucc : ∀ {k : ℕ} {a b : Ω}, IterSucc k a b →
    ∀ {m : ℕ}, 0 < m → ∀ {u v : ℕ → Ω}, E m u v →
      u m = b → v m = b → v (m - 1) < a →
      E m (Function.update u m a) (Function.update v m a)
  | 0, a, b, h0, m, _, u, v, hE, hum, hvm, _ => by
    obtain rfl : a = b := h0
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self, hum]
      · simp [Function.update_of_ne hilt.ne]
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self, hvm]
      · simp [Function.update_of_ne hilt.ne]
  | k + 1, a, b, ⟨c, hk, hcb⟩, m, hm0, u, v, hE, hum, hvm, hprev => by
    have hstep : E m (Function.update u m c) (Function.update v m c) :=
      E_lower_terminal_fixed_covBy hcb hm0 hE hum hvm (hprev.trans_le (iterSucc_le hk))
    have hprev' : Function.update v m c (m - 1) < a := by
      rw [Function.update_of_ne (by omega : m - 1 ≠ m)]
      exact hprev
    have hih := E_lower_terminal_fixed_iterSucc hk hm0 hstep
      (by simp) (by simp) hprev'
    refine hih.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self]
      · simp [Function.update_of_ne hilt.ne]
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self]
      · simp [Function.update_of_ne hilt.ne]

/-- **Universal `covBy` simultaneous top-pair lowering:**
if `E m u v` (`m ≥ 1`) has `q ⋖ u m`, `w ⋖ v m`, `u (m - 1) < q`, `v (m - 1) < w`, and `q ≤ w`,
then lowering `(u m, v m)` simultaneously to `(q, w)` preserves `E m`. -/
theorem E_lower_top_pair_covBy {q p w c : Ω} (hqp : q ⋖ p) (hwc : w ⋖ c)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hE : E m u v)
    (hum : u m = p) (hvm : v m = c)
    (huprev : u (m - 1) < q) (hvprev : v (m - 1) < w) (hqw : q ≤ w) :
    E m (Function.update u m q) (Function.update v m w) := by
  classical
  have hu_ne : ∀ i < m, Function.update u m q i = u i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hv_ne : ∀ i < m, Function.update v m w i = v i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hu_lt_q : ∀ i < m, u i < q := by
    intro i hi
    rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
    · exact huprev
    · exact (hE.shape.left i (m - 1) hilt (by omega)).trans huprev
  have hv_lt_w : ∀ i < m, v i < w := by
    intro i hi
    rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
    · exact hvprev
    · exact (hE.shape.right i (m - 1) hilt (by omega)).trans hvprev
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hjm
    rw [hu_ne i (by omega)]
    rcases hjm.eq_or_lt with rfl | hjlt
    · rw [Function.update_self]; exact hu_lt_q i (by omega)
    · rw [hu_ne j hjlt]; exact hE.shape.left i j hij hjm
  · intro i j hij hjm
    rw [hv_ne i (by omega)]
    rcases hjm.eq_or_lt with rfl | hjlt
    · rw [Function.update_self]; exact hv_lt_w i (by omega)
    · rw [hv_ne j hjlt]; exact hE.shape.right i j hij hjm
  · intro i him
    rcases him.eq_or_lt with rfl | hilt
    · simpa [Function.update_self] using hqw
    · rw [hu_ne i hilt, hv_ne i hilt]; exact hE.shape.le i him
  · rw [Function.update_self] at hlow
    let G : Finset Ω := insert w F
    have hFG : F ⊆ G := Finset.subset_insert w F
    have hwG : w ∈ G := Finset.mem_insert_self w F
    have hlowG : ∀ z ∈ G, z < v m := by
      intro z hz
      rw [hvm]
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact hwc.lt
      · exact (hlow z hzF).trans hwc.lt
    obtain ⟨f, rf⟩ := hE.respond G hlowG
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun a ha b hb hab => rf.mono a (hFG ha) b (hFG hb) hab
    · intro z hz hzu0
      rw [hu_ne 0 hm0] at hzu0
      exact rf.fix z (hFG hz) hzu0
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hilt
      · rw [Function.update_self] at hvi
        exact absurd (hlow w hvi) (lt_irrefl w)
      · rw [hv_ne i hilt] at hvi
        rw [hu_ne i hilt, hv_ne i hilt]
        exact rf.pin i hi (hFG hvi)
    · intro z hz
      rw [Function.update_self]
      have hfw_lt : f w < p := hum ▸ rf.bound w hwG
      have hfw_le : f w ≤ q := hqp.le_of_lt hfw_lt
      exact (rf.mono z (hFG hz) w hwG (hlow z hz)).trans_le hfw_le
    · exact fun k a b hrow hab =>
        rf.keep k a b hrow fun i hi => ⟨hFG (hab i hi).1, hFG (hab i hi).2⟩

/-- **Universal `IterSucc` simultaneous top-pair lowering:**
simultaneously lowering both `u m` and `v m` by `k` immediate-successor steps preserves `E m`. -/
theorem E_lower_top_pair_iterSucc : ∀ {k : ℕ} {a b c d : Ω},
    IterSucc k a b → IterSucc k c d →
    ∀ {m : ℕ}, 0 < m → ∀ {u v : ℕ → Ω}, E m u v →
      u m = b → v m = d → u (m - 1) < a → v (m - 1) < c → a ≤ c →
      E m (Function.update u m a) (Function.update v m c)
  | 0, a, b, c, d, h0a, h0c, m, _, u, v, hE, hum, hvm, _, _, _ => by
    obtain rfl : a = b := h0a
    obtain rfl : c = d := h0c
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self, hum]
      · simp [Function.update_of_ne hilt.ne]
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self, hvm]
      · simp [Function.update_of_ne hilt.ne]
  | k + 1, a, b, c, d, ⟨a', ha', ha'b⟩, ⟨c', hc', hc'd⟩, m, hm0, u, v, hE, hum, hvm,
      huprev, hvprev, hac => by
    have ha'c' : a' ≤ c' := iterSucc_mono_base hac ha' hc'
    have hstep : E m (Function.update u m a') (Function.update v m c') :=
      E_lower_top_pair_covBy ha'b hc'd hm0 hE hum hvm
        (huprev.trans_le (iterSucc_le ha')) (hvprev.trans_le (iterSucc_le hc')) ha'c'
    have huprev' : Function.update u m a' (m - 1) < a := by
      rw [Function.update_of_ne (by omega : m - 1 ≠ m)]; exact huprev
    have hvprev' : Function.update v m c' (m - 1) < c := by
      rw [Function.update_of_ne (by omega : m - 1 ≠ m)]; exact hvprev
    have hih := E_lower_top_pair_iterSucc ha' hc' hm0 hstep
      (by simp) (by simp) huprev' hvprev' hac
    refine hih.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self]
      · simp [Function.update_of_ne hilt.ne]
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [Function.update_self]
      · simp [Function.update_of_ne hilt.ne]

/-- **Universal `IterSucc` top-source lowering at a limit roof:**
generalizes `E_lower_top_source_covBy_of_limit` to arbitrary finite successor chains `IterSucc k a b`. -/
theorem E_lower_top_source_iterSucc_of_limit : ∀ {k : ℕ} {a b : Ω}, IterSucc k a b →
    ∀ {m : ℕ}, 0 < m → ∀ {u v : ℕ → Ω}, E m u v →
      u m = b → b < v m → u (m - 1) < a →
      (∀ z < v m, ∃ w, z < w ∧ w < v m) →
      E m (Function.update u m a) v
  | 0, a, b, h0, m, _, u, v, hE, hum, _, _, _ => by
    obtain rfl : a = b := h0
    refine hE.congr (fun i hi => ?_) (fun _ _ => rfl)
    rcases hi.eq_or_lt with rfl | hilt
    · simp [Function.update_self, hum]
    · simp [Function.update_of_ne hilt.ne]
  | k + 1, a, b, ⟨c, hk, hcb⟩, m, hm0, u, v, hE, hum, hbv, hprev, hlim => by
    have hstep : E m (Function.update u m c) v :=
      E_lower_top_source_covBy_of_limit hcb hm0 hE hum hbv
        (hprev.trans_le (iterSucc_le hk)) hlim
    have hprev' : Function.update u m c (m - 1) < a := by
      rw [Function.update_of_ne (by omega : m - 1 ≠ m)]; exact hprev
    have hih := E_lower_top_source_iterSucc_of_limit hk hm0 hstep
      (by simp) (hcb.lt.trans hbv) hprev' hlim
    refine hih.congr (fun i hi => ?_) (fun _ _ => rfl)
    rcases hi.eq_or_lt with rfl | hilt
    · simp [Function.update_self]
    · simp [Function.update_of_ne hilt.ne]

/-- **Ordinal specialization:** at any limit roof `v m > u m`, if `a ≤ u m < a + ω` and
`u (m - 1) < a`, then lowering `u m` to `a` preserves `E m`. -/
theorem E_lower_top_source_lt_add_omega_of_limit_ordinal
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ordinal.{u}} {a : Ordinal.{u}}
    (hE : E m u v) (hau : a ≤ u m) (huw : u m < a + ω) (huv : u m < v m)
    (hprev : u (m - 1) < a) (hlim : ∀ z < v m, ∃ w, z < w ∧ w < v m) :
    E m (Function.update u m a) v := by
  have hd_lt : u m - a < ω := by
    by_contra hge
    have hle : ω ≤ u m - a := not_lt.mp hge
    have hadd : a + ω ≤ a + (u m - a) := add_le_add_right hle a
    rw [Ordinal.add_sub_cancel_of_le hau] at hadd
    exact (not_le.mpr huw) hadd
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hd_lt
  have hiter : IterSucc k a (u m) := by
    rw [iterSucc_ordinal_iff, ← hk, Ordinal.add_sub_cancel_of_le hau]
  exact E_lower_top_source_iterSucc_of_limit hiter hm0 hE rfl huv hprev hlim

end TopLowering

/-! ## Part 2: Limit-Roof `w1Thresh` Monotonicity Bounds & `ε₀ + 1 + k` Instantiation -/

section LimitRoofThreshold

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Width-1 specialization of `E_lower_top_source_iterSucc_of_limit`. -/
theorem E1_lower_top_source_iterSucc_of_limit {k : ℕ} {r a b c : Ω}
    (hiter : IterSucc k a b) (hra : r < a) (hbc : b < c)
    (hlim : ∀ z < c, ∃ w, z < w ∧ w < c)
    (hE : E 1 (cons r (fun _ => b)) (cons r (fun _ => c))) :
    E 1 (cons r (fun _ => a)) (cons r (fun _ => c)) := by
  have hlow := E_lower_top_source_iterSucc_of_limit hiter (m := 1) Nat.zero_lt_one hE
    (by simp [cons]) (by simpa [cons] using hbc) (by simpa [cons] using hra)
    (by simpa [cons] using hlim)
  refine hlow.congr (fun i hi => ?_) (fun _ _ => rfl)
  rcases i with _ | i
  · simp [Function.update, cons]
  · obtain rfl : i = 0 := by omega
    simp [Function.update, cons]

/-- At a limit roof `c > b` with `IterSucc k a b`, `E 1 (r, b) (r, c)` also lowers to
`E 1 (r, a) (r, b)`. -/
theorem E1_of_E1_limit_iterSucc {k : ℕ} {r a b c : Ω}
    (hiter : IterSucc k a b) (hra : r < a) (hbc : b < c)
    (hlim : ∀ z < c, ∃ w, z < w ∧ w < c)
    (hE : E 1 (cons r (fun _ => b)) (cons r (fun _ => c))) :
    E 1 (cons r (fun _ => a)) (cons r (fun _ => b)) := by
  have h1 := E1_lower_top_source_iterSucc_of_limit hiter hra hbc hlim hE
  have hlow := E_lower_roof h1 (by simpa [cons] using iterSucc_le hiter)
    (by simpa [cons] using hbc.le)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [cons] using hra.trans_le (iterSucc_le hiter))
  refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
  rcases i with _ | i
  · simp [Function.update, cons]
  · obtain rfl : i = 0 := by omega
    simp [Function.update, cons]

/-- **Limit-roof `w1Thresh` monotonicity (1-step `covBy`):**
for `q ⋖ p < c` with `c` a limit, any failing parameter for `(q, p)` also fails `(p, c)`,
so `w1Thresh (p, c) ≤ w1Thresh (q, p)`. -/
theorem w1Thresh_limit_le_covBy {q p c : Ω} (hqp : q ⋖ p) (hpc : p < c)
    (hlim : ∀ z < c, ∃ w, z < w ∧ w < c) (hqp_fail : HasFailParam q p) :
    ∃ hpc_fail : HasFailParam p c, w1Thresh hpc_fail ≤ w1Thresh hqp_fail := by
  set r := w1Thresh hqp_fail
  have hrq : r < q := w1Thresh_lt_left hqp_fail
  have hnot : ¬ E 1 (cons r (fun _ => p)) (cons r (fun _ => c)) := by
    intro hE
    exact w1Thresh_not_E1 hqp_fail
      (E1_of_E1_limit_iterSucc (iterSucc_one.mpr hqp) hrq hpc hlim hE)
  have hpc_fail : HasFailParam p c := ⟨r, hrq.trans hqp.lt, hnot⟩
  refine ⟨hpc_fail, ?_⟩
  by_contra hlt
  exact hnot (E1_of_lt_w1Thresh hpc_fail (not_le.mp hlt))

/-- **Limit-roof `w1Thresh` monotonicity (arbitrary finite `IterSucc`):**
for `q ⋖ p`, `IterSucc k p b`, and limit `c > b`, `HasFailParam q p` implies `HasFailParam b c`
with `w1Thresh (b, c) ≤ w1Thresh (q, p)`. -/
theorem w1Thresh_limit_le_iterSucc {k : ℕ} {q p b c : Ω} (hqp : q ⋖ p)
    (hpb : IterSucc k p b) (hbc : b < c) (hlim : ∀ z < c, ∃ w, z < w ∧ w < c)
    (hqp_fail : HasFailParam q p) :
    ∃ hbc_fail : HasFailParam b c, w1Thresh hbc_fail ≤ w1Thresh hqp_fail := by
  set r := w1Thresh hqp_fail
  have hrq : r < q := w1Thresh_lt_left hqp_fail
  have hqb : IterSucc (1 + k) q b := iterSucc_add.mpr ⟨p, iterSucc_one.mpr hqp, hpb⟩
  have hnot : ¬ E 1 (cons r (fun _ => b)) (cons r (fun _ => c)) := by
    intro hE
    have hqc := E1_lower_top_source_iterSucc_of_limit hqb hrq hbc hlim hE
    have hlow := E_lower_roof hqc (by simpa [cons] using hqp.le)
      (by simpa [cons] using (iterSucc_le hpb).trans hbc.le)
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa [cons] using hrq.trans hqp.lt)
    have hEqp : E 1 (cons r (fun _ => q)) (cons r (fun _ => p)) := by
      refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
      rcases i with _ | i
      · simp [Function.update, cons]
      · obtain rfl : i = 0 := by omega
        simp [Function.update, cons]
    exact w1Thresh_not_E1 hqp_fail hEqp
  have hbc_fail : HasFailParam b c :=
    ⟨r, hrq.trans (iterSucc_lt_of_pos (Nat.add_pos_left Nat.zero_lt_one k) hqb), hnot⟩
  refine ⟨hbc_fail, ?_⟩
  by_contra hlt
  exact hnot (E1_of_lt_w1Thresh hbc_fail (not_le.mp hlt))

end LimitRoofThreshold

section ConcreteEps0LimitRoof

/-- **Concrete `Ordinal.{0}` instantiation:**
for every `k : ℕ` and every limit ordinal `c > ε₀ + 1 + k`,
`¬ E 1 (ε₀, ε₀ + 1 + k) (ε₀, c)` and `w1Thresh (ε₀ + 1 + k, c) ≤ ε₀`. -/
theorem w1Thresh_eps0_add_succ_limit_le (k : ℕ) {c : Ordinal.{0}}
    (hc : (eps0 : Ordinal.{0}) + 1 + (k : Ordinal.{0}) < c)
    (hlim : ∀ z < c, ∃ w, z < w ∧ w < c) :
    ∃ hbc : HasFailParam ((eps0 : Ordinal.{0}) + 1 + (k : Ordinal.{0})) c,
      w1Thresh hbc ≤ (eps0 : Ordinal.{0}) := by
  obtain ⟨h12, hw12⟩ := w1Thresh_eps0_eq
  cases k with
  | zero =>
    have hc1 : (eps0 : Ordinal.{0}) + 1 < c := by simpa using hc
    have hcov12 : (eps0 : Ordinal.{0}) + 1 ⋖ (eps0 : Ordinal.{0}) + 2 := by
      have h2 : (eps0 : Ordinal.{0}) + 2 = Order.succ ((eps0 : Ordinal.{0}) + 1) := by
        rw [Order.succ_eq_add_one, add_assoc]; norm_num
      rw [h2]; exact Order.covBy_succ _
    have h2le : (eps0 : Ordinal.{0}) + 2 ≤ c := hcov12.ge_of_gt hc1
    have hnot : ¬ E 1 (cons (eps0 : Ordinal.{0}) (fun _ => (eps0 : Ordinal.{0}) + 1))
                      (cons (eps0 : Ordinal.{0}) (fun _ => c)) := by
      intro hE
      have hlow := E_lower_roof (a := (eps0 : Ordinal.{0}) + 2) hE
        (by simp [cons, hcov12.le]) (by simpa [cons] using h2le)
        (fun i hi => by
          obtain rfl : i = 0 := by omega
          simp [cons, (lt_add_one (eps0 : Ordinal.{0})).trans hcov12.lt])
      have hE12 : E 1 (cons (eps0 : Ordinal.{0}) (fun _ => (eps0 : Ordinal.{0}) + 1))
                      (cons (eps0 : Ordinal.{0}) (fun _ => (eps0 : Ordinal.{0}) + 2)) := by
        refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
        rcases i with _ | i
        · simp [Function.update, cons]
        · obtain rfl : i = 0 := by omega
          simp [Function.update, cons]
      exact (hw12 ▸ w1Thresh_not_E1 h12) hE12
    have hfail : HasFailParam ((eps0 : Ordinal.{0}) + 1 + ((0 : ℕ) : Ordinal.{0})) c :=
      ⟨(eps0 : Ordinal.{0}), by simp, by simpa using hnot⟩
    refine ⟨hfail, ?_⟩
    by_contra hlt
    have hE := E1_of_lt_w1Thresh hfail (not_le.mp hlt)
    exact hnot (by simpa using hE)
  | succ k' =>
    have hcov12 : (eps0 : Ordinal.{0}) + 1 ⋖ (eps0 : Ordinal.{0}) + 2 := by
      have h2 : (eps0 : Ordinal.{0}) + 2 = Order.succ ((eps0 : Ordinal.{0}) + 1) := by
        rw [Order.succ_eq_add_one, add_assoc]; norm_num
      rw [h2]; exact Order.covBy_succ _
    have hiter : IterSucc k' ((eps0 : Ordinal.{0}) + 2)
        ((eps0 : Ordinal.{0}) + 1 + ((k' + 1 : ℕ) : Ordinal.{0})) := by
      rw [iterSucc_ordinal_iff, Nat.cast_succ]
      have h11 : ((1 : Ordinal.{0}) + (k' : Ordinal.{0}) + 1) = (2 : Ordinal.{0}) + (k' : Ordinal.{0}) := by
        norm_cast; omega
      calc
        (eps0 : Ordinal.{0}) + 1 + ((k' : Ordinal.{0}) + 1)
            = (eps0 : Ordinal.{0}) + (1 + (k' : Ordinal.{0}) + 1) := by rw [add_assoc, add_assoc]
        _ = (eps0 : Ordinal.{0}) + (2 + (k' : Ordinal.{0})) := by rw [h11]
        _ = (eps0 : Ordinal.{0}) + 2 + (k' : Ordinal.{0}) := by rw [← add_assoc]
    obtain ⟨hbc, hle⟩ := w1Thresh_limit_le_iterSucc hcov12 hiter hc hlim h12
    exact ⟨hbc, hle.trans_eq hw12⟩

theorem not_E1_eps0_add_succ_limit (k : ℕ) {c : Ordinal.{0}}
    (hc : (eps0 : Ordinal.{0}) + 1 + (k : Ordinal.{0}) < c)
    (hlim : ∀ z < c, ∃ w, z < w ∧ w < c) :
    ¬ E 1 (cons (eps0 : Ordinal.{0}) (fun _ => (eps0 : Ordinal.{0}) + 1 + (k : Ordinal.{0})))
          (cons (eps0 : Ordinal.{0}) (fun _ => c)) := by
  obtain ⟨hbc, hle⟩ := w1Thresh_eps0_add_succ_limit_le k hc hlim
  intro hE
  have hlt := (E1_iff_lt_w1Thresh hbc).mp hE
  exact (not_le.mpr hlt) hle

end ConcreteEps0LimitRoof

/-! ## Part 3: Direct `IntervalAt` Obstructions & Cofinal Row Sliding (No `NoMaxOrder`) -/

section DirectIntervalObstructions

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Any finite test `B` below `y` forcing `p < f p` on every `Copy a p B f` directly refutes
`Reach p y` (provided `p ≤ a`). -/
theorem not_reach_of_force_up {a p y : Ω} {B : Finset Ω}
    (hpB : p ∈ B) (hBy : ∀ z ∈ B, z < y)
    (hforce : ∀ f, Copy a p B f → p < f p) (hpa : p ≤ a) :
    ¬ Reach p y := by
  intro hR
  obtain ⟨f, rf⟩ := hR.respond B hBy
  have hcopy : Copy a p B f :=
    ⟨rf.mono, rf.fix, fun z hz => (rf.bound z hz).trans_le hpa, rf.keep⟩
  have hlt : p < f p := hforce f hcopy
  exact (not_lt.mpr (rf.bound p hpB).le) hlt

/-- Any finite test `B` below `y` forcing `p < f p` on every `Copy a p B f` directly refutes
`E 1 (p, d') (p, y)` for every `d' ≤ a`. -/
theorem not_E1_of_force_up {a p d' y : Ω} {B : Finset Ω}
    (hpB : p ∈ B) (hBy : ∀ z ∈ B, z < y)
    (hforce : ∀ f, Copy a p B f → p < f p) (hda : d' ≤ a) :
    ¬ E 1 (cons p (fun _ => d')) (cons p (fun _ => y)) := by
  intro hE1
  obtain ⟨f, rf⟩ := hE1.respond B (by simpa [cons] using hBy)
  have hcopy : Copy a p B f :=
    ⟨rf.mono, fun z hz hzp => rf.fix z hz (by simpa [cons] using hzp),
     fun z hz => (show f z < d' by simpa [cons] using rf.bound z hz).trans_le hda,
     rf.keep⟩
  have hlt : p < f p := hforce f hcopy
  have hpin : f p = p := by
    simpa [cons] using rf.pin 0 (Nat.zero_le 1) (by simpa [cons] using hpB)
  rw [hpin] at hlt
  exact lt_irrefl p hlt

/-- **Cofinal row sliding inside `IntervalAt a p d`:**
generalizes `IntervalAt.moving_source` to simultaneously slide EVERY coordinate of an `E n`-row
lying in `[p, d)` into `(t, d)` while fixing all coordinates `< p` and keeping `f (y n) < a`. -/
theorem IntervalAt.slide_row_cofinal (h : IntervalAt a p d) {n : ℕ} {x y : ℕ → Ω}
    (e : E n x y) {t : Ω} (ht : t < d) :
    ∃ f : Ω → Ω,
      E n (f ∘ x) (f ∘ y) ∧
      (∀ i ≤ n, x i < p → f (x i) = x i) ∧
      (∀ i ≤ n, y i < p → f (y i) = y i) ∧
      (∀ i ≤ n, p ≤ x i → x i < d → t < f (x i) ∧ f (x i) < d) ∧
      (∀ i ≤ n, p ≤ y i → y i < d → t < f (y i) ∧ f (y i) < d) ∧
      f (y n) < a := by
  classical
  let I := Finset.range (n + 1)
  let G := I.image x ∪ I.image y
  have mem : ∀ j ≤ n, x j ∈ G ∧ y j ∈ G := fun j hj => by
    have hj' : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem x hj'),
           Finset.mem_union_right _ (Finset.mem_image_of_mem y hj')⟩
  obtain ⟨f, hf, move⟩ := h.slide G ht
  refine ⟨f, hf.keep n x y e mem,
    fun i hi hlt => hf.fix _ (mem i hi).1 hlt,
    fun i hi hlt => hf.fix _ (mem i hi).2 hlt,
    fun i hi hge hlt => move _ (mem i hi).1 hge hlt,
    fun i hi hge hlt => move _ (mem i hi).2 hge hlt,
    hf.bound _ (mem n le_rfl).2⟩

/-- **Direct `IntervalAt` finite-gap exclusion (no `NoMaxOrder` needed):**
inside any `IntervalAt a p d`, there is NO `E n`-row (of any width `n`, with any roof `y n` in `Ω`)
having `j < n`, `IterSucc (k + 1) (x j) (x (j + 1))`, `x (j + 1) < p`, `y j < p`, and `y (j + 1) = p`. -/
theorem IntervalAt.no_finiteGap_to_p (h : IntervalAt a p d)
    {n j k : ℕ} {x y : ℕ → Ω} (e : E n x y) (hj : j < n)
    (hgap : IterSucc (k + 1) (x j) (x (j + 1)))
    (hxj1 : x (j + 1) < p) (hyj : y j < p) (hyj1 : y (j + 1) = p) :
    False := by
  classical
  have hfin : Set.Finite {u : Ω | ∃ k' ≤ k + 1, IterSucc k' (y j) u} :=
    iterSucc_finite (k + 1) (y j)
  let S : Finset Ω := hfin.toFinset
  let L : Finset Ω := (insert p S).filter (· < d)
  have hLne : L.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_insert_self p S, h.lt⟩⟩
  let t : Ω := L.max' hLne
  have ht_lt : t < d := (Finset.mem_filter.mp (L.max'_mem hLne)).2
  obtain ⟨f, hEf, hfx, hfy, _, hslideY, _⟩ := IntervalAt.slide_row_cofinal h e ht_lt
  have hxj_lt : x j < p := (e.shape.left j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)).trans hxj1
  have hfxj : f (x j) = x j := hfx j (le_of_lt hj) hxj_lt
  have hfxj1 : f (x (j + 1)) = x (j + 1) := hfx (j + 1) (Nat.succ_le_of_lt hj) hxj1
  have hfyj : f (y j) = y j := hfy j (le_of_lt hj) hyj
  have hgap' : IterSucc (k + 1) ((f ∘ x) j) ((f ∘ x) (j + 1)) := by
    simpa only [Function.comp_apply, hfxj, hfxj1] using hgap
  obtain ⟨k', hk'le, hk'⟩ := iterSucc_target_of_source hEf hj hgap'
  have hk'_at_yj : IterSucc (k' + 1) (y j) (f p) := by
    simpa only [Function.comp_apply, hfyj, hyj1] using hk'
  have hfp_mem_S : f p ∈ S :=
    hfin.mem_toFinset.mpr ⟨k' + 1, Nat.succ_le_succ hk'le, hk'_at_yj⟩
  have hslide_p : t < f p ∧ f p < d := by
    simpa only [hyj1] using hslideY (j + 1) (Nat.succ_le_of_lt hj) (by rw [hyj1]) (by rw [hyj1]; exact h.lt)
  have hfp_mem_L : f p ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hfp_mem_S, hslide_p.2⟩
  exact (not_le.mpr hslide_p.1) (L.le_max' (f p) hfp_mem_L)

/-- Immediate-successor (`k = 0`) specialization of `IntervalAt.no_finiteGap_to_p`. -/
theorem IntervalAt.no_covBy_to_p (h : IntervalAt a p d)
    {n j : ℕ} {x y : ℕ → Ω} (e : E n x y) (hj : j < n)
    (hcov : x j ⋖ x (j + 1))
    (hxj1 : x (j + 1) < p) (hyj : y j < p) (hyj1 : y (j + 1) = p) :
    False :=
  IntervalAt.no_finiteGap_to_p h e hj (iterSucc_one.mpr hcov) hxj1 hyj hyj1

end DirectIntervalObstructions

/-! ## Part 4: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaTwo : ONote := ONote.oadd oOne 2 oZero
private def oOmegaTwoPlusOne : ONote := ONote.oadd oOne 2 oOne
private def oOmegaTwoPlusTwo : ONote := ONote.oadd oOne 2 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusOmega : ONote := ONote.oadd oTwo 1 oOmega
private def oOmegaSqPlusOmegaPlusOne : ONote := ONote.oadd oTwo 1 oOmegaPlusOne
private def oOmegaSqPlusOmegaPlusTwo : ONote := ONote.oadd oTwo 1 oOmegaPlusTwo

/-- Concrete `< ε₀` limit-roof and successor-gap checks via `R1Calculator.endpoint` and
`R1Calculator.intervalCheck` (`by decide`):
- `endpoint (ω · 2) = ω · 2 + 1`, with sharp cutoff (`ω · 2 + 1` true, `ω · 2 + 2` false);
- `endpoint (ω² + ω) = ω² + ω + 1`, with sharp cutoff (`+1` true, `+2` false);
- `endpoint (ω²) = ω² + 2`, while `endpoint (ω² + 1) = ω² + 1` (successor cannot reach `ω² + 2`);
- `endpoint (ω + 1) = ω + 1` and `intervalCheck (ω + 1) (ω · 2) = false`. -/
theorem r1calc_limit_roof_and_succ_checks :
    endpoint oOmegaTwo = oOmegaTwoPlusOne ∧
    intervalCheck ⟨oOmegaTwo, by decide⟩ ⟨oOmegaTwoPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaTwo, by decide⟩ ⟨oOmegaTwoPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSqPlusOmega = oOmegaSqPlusOmegaPlusOne ∧
    intervalCheck ⟨oOmegaSqPlusOmega, by decide⟩ ⟨oOmegaSqPlusOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSqPlusOmega, by decide⟩ ⟨oOmegaSqPlusOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    intervalCheck ⟨oOmegaSqPlusOne, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaPlusOne = oOmegaPlusOne ∧
    intervalCheck ⟨oOmegaPlusOne, by decide⟩ ⟨oOmegaTwo, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval

open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms iterSucc_mono_base
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E_lower_terminal_fixed_covBy
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E_lower_terminal_fixed_iterSucc
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E_lower_top_pair_covBy
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E_lower_top_pair_iterSucc
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E_lower_top_source_iterSucc_of_limit
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E_lower_top_source_lt_add_omega_of_limit_ordinal
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E1_lower_top_source_iterSucc_of_limit
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms E1_of_E1_limit_iterSucc
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms w1Thresh_limit_le_covBy
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms w1Thresh_limit_le_iterSucc
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms w1Thresh_eps0_add_succ_limit_le
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms not_E1_eps0_add_succ_limit
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms not_reach_of_force_up
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms not_E1_of_force_up
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms IntervalAt.slide_row_cofinal
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms IntervalAt.no_finiteGap_to_p
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms IntervalAt.no_covBy_to_p
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval in
#print axioms r1calc_limit_roof_and_succ_checks
