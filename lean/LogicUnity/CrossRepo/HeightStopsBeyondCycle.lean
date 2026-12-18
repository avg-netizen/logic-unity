import LogicUnity.CrossRepo.DotWilkenHeightBeyondCycles
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): Unconditional Native `Stops`, `OpenWall`, and `κ`-Fixity Across All Finite-Power Cycles `ω^(α · ω^ω)`

Target: `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, `Stops` priority).

Main results (all sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Successor-Grid `rel1` Barrier & Wall Lifting (`no_proper_rel1_from_succ_multiple`,
   `wall_succ_grid_of_wall_in_cell`):**
   For any `1 < ρ` and `q : O`, no successor multiple `ρ * (q + 1)` has a proper outgoing `rel1 ρ`
   edge. Consequently, any `Wall (rel1 ρ) W` in `(ρ * q, ρ * (q + 1)]` lifts to
   `Wall (rel1 ρ) (ρ * (q + 1))`.
2. **Infinite Finite-Power Relative Cycle Wall Tower (`cycleWall α k`, `cycleLimit α k`):**
   For every epsilon ordinal `α` (`ω ^ α = α`) and every `k : ℕ`:
   - `cycleLimit α k = α * (α * ω ^ (k + 1))` and `cycleWall α (k + 1) = α * (α * ω ^ (k + 1) + 2)`;
   - `Wall (rel1 α) (cycleWall α k)`;
   - `Min1 (rel1 α) (cycleLimit α k)`,
     `IsLh (rel1 α) (cycleLimit α k) (cycleLimit α k + α + (k + 1))`, and
     `Wall (rel1 α) (cycleLimit α k + α + (k + 1))`;
   - **Uniform `rel2 α` barrier up to `α * (α * ω ^ ω)` (`no_relative_rowTwo_poly_cycles`):**
     for all `x < y ≤ α * (α * ω ^ ω)`, `¬ rel2 α x y`.
3. **General Periodic `powerCap` Shift & Uniform Finite-Power `powerCap`/`terminalCap` Envelopes:**
   - `powerCap_periodic_shift`: if `α ∣ d`, `Wall (rel1 α) d`, and `powerCap R α ζ = d` at a limit
     `ζ ≥ ω`, then `powerCap R α (ζ + j) = d + α * j` for finite `j : ℕ` and
     `powerCap R α (ζ + σ) = d + powerCap R α σ` for all `ω ≤ σ`.
   - `powerCap_cycleN` and `terminalCap_cycleN`: for every `k : ℕ`,
     `terminalCap R α η < cycleWall α (k + 1)` for all `η ≤ α * ω ^ (k + 1)`, and
     `terminalCap R α η < α * (α * ω ^ ω)` for all `η < α * ω ^ ω`.
4. **Unconditional Native `Stops`, `OpenWall`, and `κ`-Fixity Through `FirstChartBeyondPolyCycles R`:**
   - Every `(n + 2)`-point `rel2 α` grid chain forces `(ω : O) ^ (α * ω ^ (k + 1)) < muVal R α`
     for all `k : ℕ`, hence `(ω : O) ^ (α * ω ^ ω) ≤ muVal R α`.
   - `FirstChartBeyondCycle R = FirstChartBeyondCycleN R 0 ≤ FirstChartBeyondCycleN R k ≤ FirstChartBeyondPolyCycles R ≤ nativeChainIndex 1`.
   - For **every** epsilon ordinal `β ≤ FirstChartBeyondPolyCycles R`:
     `kappaVal R β = β ∧ Min1 (R 1) β ∧ OpenWall R β ∧ RoadmapHeight.Stops R β ∧ β ≤ coreBound`.
   - `crossing_requires_poly_cycles`: any `s < A` with `A ≤ lhVal s` requires an epsilon `α ≤ s`
     with `(ω : O) ^ (α * ω ^ ω) ≤ muVal R α`.
5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsBeyondCycle

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.DotWilkenHeight
open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel2_le rel2_le_rel1 rel1_refl
  admissible_epsilon native_kappa_gt_one proper_rel1_dvd)
open RnKappaIndex (Min1 IsLh Wall)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence RnCarlson2016Part1Sec2
open RnCoreBoundEpsilonClosure (canonicalAnswer_two_mul_lt)
open Alexander313.Carlson (coreBound)
open RnTopPointUnconditional (OpenWall)
open HeightCoreThetaDichotomy (min1_iff_openWall stops_of_min1_of_isSuccLimit)
open scoped Ordinal

/-! ### 1. Successor-Grid `rel1` Barrier and Wall Lifting -/

/-- No successor multiple `ρ * (q + 1)` (with `1 < ρ`) has a proper outgoing `rel1 ρ` edge. -/
theorem no_proper_rel1_from_succ_multiple {ρ q y : O} (hρ : 1 < ρ)
    (hy : ρ * (q + 1) < y) : ¬ rel1 ρ (ρ * (q + 1)) y := by
  have p : 0 < ρ := zero_lt_one.trans hρ
  intro hrel
  have hpull := DotAnswerCoreWall.rel1_spec.1 hrel
  let X : Finset O := {ρ * q}
  let Y : Finset O := {ρ * (q + 1)}
  have hXlt : ∀ x ∈ X, x < ρ * (q + 1) := by
    intro x hx
    simp only [X, Finset.mem_singleton] at hx
    rw [hx]
    exact (mul_lt_mul_iff_right₀ p).2 (lt_add_one q)
  have hYrange : ∀ z ∈ Y, ρ * (q + 1) ≤ z ∧ z < y := by
    intro z hz
    simp only [Y, Finset.mem_singleton] at hz
    rw [hz]
    exact ⟨le_rfl, hy⟩
  have hclosed : IsRhoClosed ρ ((↑(X ∪ Y) : Set O)) := by
    apply (lemma_2_2_3_f0 p).2
    intro z hz
    have hmem : z = ρ * q ∨ z = ρ * (q + 1) := by
      simpa [X, Y] using hz
    rcases hmem with rfl | rfl
    · rwa [(fOp_zero_eq_self_iff_dvd p).2 (dvd_mul_right ρ q)]
    · rwa [(fOp_zero_eq_self_iff_dvd p).2 (dvd_mul_right ρ (q + 1))]
  obtain ⟨g, hcov, hglt⟩ := hpull.2 X Y hXlt hYrange hclosed
  have hmX : ρ * q ∈ X ∪ Y := by simp [X]
  have hmY : ρ * (q + 1) ∈ X ∪ Y := by simp [Y]
  have hgX : g (ρ * q) = ρ * q := hcov.2 (ρ * q) (by simp [X])
  have hg_gt : ρ * q < g (ρ * (q + 1)) := by
    rw [← hgX]
    exact hcov.1.2.1.1 hmX hmY ((mul_lt_mul_iff_right₀ p).2 (lt_add_one q))
  have hg_lt : g (ρ * (q + 1)) < ρ * (q + 1) := hglt.2.1 (ρ * (q + 1)) (by simp [Y])
  have hrem := (cover_pin_rem p hcov hmY).2
  have hdvd : ρ ∣ g (ρ * (q + 1)) :=
    (rem_eq_zero_iff_dvd p).1 (hrem.trans ((rem_eq_zero_iff_dvd p).2 (dvd_mul_right ρ (q + 1))))
  exact no_grid_between_successive p hg_gt (by simpa [mul_add_one] using hg_lt) hdvd

/-- Any `Wall (rel1 ρ) W` in the half-open cell `(ρ * q, ρ * (q + 1)]` lifts to
`Wall (rel1 ρ) (ρ * (q + 1))`. -/
theorem wall_succ_grid_of_wall_in_cell {ρ q W : O} (hρ : 1 < ρ)
    (hW : Wall (rel1 ρ) W) (hlo : ρ * q < W) (hhi : W ≤ ρ * (q + 1)) :
    Wall (rel1 ρ) (ρ * (q + 1)) := by
  have p : 0 < ρ := zero_lt_one.trans hρ
  intro u hu y hy hr
  by_cases huW : u ≤ W
  · exact hW u huW y (hhi.trans_lt hy) hr
  · have hWu : W < u := lt_of_not_ge huW
    have hdvd : ρ ∣ u := proper_rel1_dvd p (hu.trans_lt hy) hr
    rcases hu.lt_or_eq with hlt | rfl
    · exact no_grid_between_successive p (hlo.trans hWu) (by rwa [mul_add_one] at hlt) hdvd
    · exact no_proper_rel1_from_succ_multiple hρ hy hr

/-! ### 2. Infinite Finite-Power Relative Cycle Wall Tower -/

/-- Recursive sequence of repeating period walls `d_k` for `rel1 α`:
`cycleWall α 0 = α * (α + 1)` and `cycleWall α (k + 1) = cycleWall α k * ω + α + α`. -/
noncomputable def cycleWall (α : O) : ℕ → O
  | 0 => α * (α + 1)
  | k + 1 => cycleWall α k * ω + α + α

/-- The `k`-th cycle limit `L_k = cycleWall α k * ω = α * (α * ω ^ (k + 1))`. -/
noncomputable def cycleLimit (α : O) (k : ℕ) : O :=
  cycleWall α k * ω

theorem cycleWall_dvd (α : O) : ∀ k : ℕ, α ∣ cycleWall α k
  | 0 => dvd_mul_right α (α + 1)
  | k + 1 =>
    dvd_add (dvd_add (dvd_mul_of_dvd_left (cycleWall_dvd α k) ω) (dvd_refl α)) (dvd_refl α)

theorem cycleLimit_dvd (α : O) (k : ℕ) : α ∣ cycleLimit α k :=
  dvd_mul_of_dvd_left (cycleWall_dvd α k) ω

theorem cycleWall_pos {α : O} (hα : 0 < α) : ∀ k : ℕ, 0 < cycleWall α k
  | 0 => mul_pos hα (zero_le.trans_lt (lt_add_one α))
  | k + 1 => (mul_pos (cycleWall_pos hα k) Ordinal.omega0_pos).trans_le
      (le_self_add.trans le_self_add)

theorem cycleLimit_pos {α : O} (hα : 0 < α) (k : ℕ) : 0 < cycleLimit α k :=
  mul_pos (cycleWall_pos hα k) Ordinal.omega0_pos

private lemma add_two_mul_omega_eq {x : O} (hlim : Order.IsSuccLimit x) :
    (x + 2) * ω = x * ω := by
  have hx2 : (2 : O) < x :=
    (Ordinal.natCast_lt_omega0 2).trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)
  have h2x : (2 : O) + x = x := by
    have hω : ω ≤ x := Ordinal.omega0_le_of_isSuccLimit hlim
    calc (2 : O) + x = 2 + (ω + (x - ω)) := by rw [Ordinal.add_sub_cancel_of_le hω]
      _ = ((2 : ℕ) : O) + ω + (x - ω) := by norm_num; rw [add_assoc]
      _ = ω + (x - ω) := by rw [Ordinal.natCast_add_omega0 2]
      _ = x := Ordinal.add_sub_cancel_of_le hω
  have hform : ∀ m : ℕ, (x + 2) * ((m + 1 : ℕ) : O) = x * ((m + 1 : ℕ) : O) + 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, mul_add_one, ih, add_assoc, ← add_assoc (2 : O), h2x,
        ← add_assoc, ← mul_add_one, ← Nat.cast_succ]
  refine le_antisymm ?_ (mul_le_mul_left (le_self_add : x ≤ x + 2) ω)
  rw [← Ordinal.iSup_mul_natCast (x + 2)]
  refine Ordinal.iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [hform m]
    have hle : x * ((m + 1 : ℕ) : O) + 2 ≤ x * ((m + 2 : ℕ) : O) := by
      have hcast : ((m + 2 : ℕ) : O) = ((m + 1 : ℕ) : O) + 1 := Nat.cast_succ (m + 1)
      rw [hcast, mul_add_one]
      exact (add_le_add_iff_left _).2 hx2.le
    exact hle.trans (mul_le_mul_right (Ordinal.natCast_lt_omega0 (m + 2)).le x)

private lemma mul_add_two_eq (a b : O) : a * b + a + a = a * (b + 2) := by
  rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc, mul_add, mul_add, mul_one]

theorem cycleLimit_eq {α : O} (ep : (ω : O) ^ α = α) :
    ∀ k : ℕ, cycleLimit α k = α * (α * ω ^ (k + 1 : ℕ))
  | 0 => by
    simp only [cycleLimit, cycleWall, Nat.zero_add, pow_one]
    exact relative_first_cycle_limit_ordinal ep
  | k + 1 => by
    have ih := cycleLimit_eq ep k
    have hlim : Order.IsSuccLimit (α * ω ^ (k + 1 : ℕ)) := by
      have hL : Order.IsSuccLimit (ω ^ (k + 1 : ℕ)) := by
        rw [← Ordinal.opow_natCast]
        exact isSuccLimit_omega0_opow (by exact_mod_cast Nat.zero_lt_succ k : (0 : O) < (k + 1 : ℕ))
      exact Ordinal.isSuccLimit_mul_right (zero_lt_one.trans (admissible_epsilon ep).1) hL
    have hwall : cycleWall α (k + 1) = α * (α * ω ^ (k + 1 : ℕ) + 2) := by
      simp only [cycleWall]
      change cycleLimit α k + α + α = _
      rw [ih, mul_add_two_eq]
    calc cycleLimit α (k + 1)
        = cycleWall α (k + 1) * ω := rfl
      _ = α * ((α * ω ^ (k + 1 : ℕ) + 2) * ω) := by rw [hwall, mul_assoc]
      _ = α * (α * ω ^ (k + 1 : ℕ) * ω) := by rw [add_two_mul_omega_eq hlim]
      _ = α * (α * ω ^ (k + 2 : ℕ)) := by rw [mul_assoc, ← pow_succ]

theorem cycleWall_succ_eq {α : O} (ep : (ω : O) ^ α = α) (k : ℕ) :
    cycleWall α (k + 1) = α * (α * ω ^ (k + 1 : ℕ) + 2) := by
  simp only [cycleWall]
  change cycleLimit α k + α + α = _
  rw [cycleLimit_eq ep k, mul_add_two_eq]

theorem cycleWall_lt_cycleLimit {α : O} (hα : 0 < α) (k : ℕ) :
    cycleWall α k < cycleLimit α k := by
  unfold cycleLimit
  simpa using (mul_lt_mul_iff_right₀ (cycleWall_pos hα k)).2 Ordinal.one_lt_omega0

theorem cycleLimit_lt_cycleWall_succ {α : O} (hα : 0 < α) (k : ℕ) :
    cycleLimit α k < cycleWall α (k + 1) := by
  simp only [cycleWall]
  exact (lt_add_of_pos_right _ hα).trans (lt_add_of_pos_right _ hα)

/-- Base `k = 0` relative `rel1 α` reach bound on `[0, α * (α + 1))`. -/
private lemma rel1_bound_cycle0 {α x y : O} (ep : (ω : O) ^ α = α)
    (hx : x < α * (α + 1)) (hr : rel1 α x y) : y ≤ x + α := by
  have a1 := (admissible_epsilon ep).1
  have p := zero_lt_one.trans a1
  rcases (rel1_le hr).lt_or_eq with hxy | rfl
  · have hdvd : α ∣ x := proper_rel1_dvd p hxy hr
    obtain ⟨j, rfl⟩ := hdvd
    have hj : j ≤ α := Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ p).1 hx)
    rcases hj.lt_or_eq with hlt | heq
    · by_contra hgt
      have hle : α * (j + 1) ≤ y := by
        rw [mul_add_one]
        exact (lt_of_not_ge hgt).le
      have hmid := relative_first_between (mul_le_mul_right (le_self_add : j ≤ j + 1) α) hle hr
      exact low_grid_is_minimum ep (Order.add_one_le_of_lt hlt) (α * j)
        ((mul_lt_mul_iff_right₀ p).2 (lt_add_one j)) hmid
    · rw [heq] at hr ⊢
      have hlim : Order.IsSuccLimit α := ep ▸ isSuccLimit_omega0_opow p
      obtain ⟨_, hLh, _⟩ := relative_first_crossing_cell hlim
      rw [ep] at hLh
      exact hLh.2 hr
  · exact le_self_add

private lemma rel1_bound_of_period {α d k : O} {n : ℕ} (p : 0 < α) (hD : α ∣ d)
    (hW : Wall (rel1 α) d)
    (hbound : ∀ x < d, ∀ y, rel1 α x y → y ≤ x + α + k)
    {x y : O} (hx : x < d * (n : O)) (hr : rel1 α x y) :
    y ≤ x + α + k := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero] at hx
    exact absurd hx (not_lt_of_ge zero_le)
  | succ m ih =>
    by_cases hxm : x < d * (m : O)
    · exact ih hxm
    · have hle : d * (m : O) ≤ x := le_of_not_gt hxm
      have hWm : Wall (rel1 α) (d * (m : O)) := relative_wall_nat_repeat p hD hW m
      have hDm : α ∣ d * (m : O) := dvd_mul_of_dvd_left hD _
      have hR := relative_grid_restart p hDm hWm
      have hy_le : d * (m : O) ≤ y := hle.trans (rel1_le hr)
      have hxE : d * (m : O) + (x - d * (m : O)) = x := Ordinal.add_sub_cancel_of_le hle
      have hyE : d * (m : O) + (y - d * (m : O)) = y := Ordinal.add_sub_cancel_of_le hy_le
      have hx_lt : x - d * (m : O) < d := by
        apply (add_lt_add_iff_left (d * (m : O))).1
        rw [hxE, ← mul_add_one, ← Nat.cast_succ]
        exact hx
      have hr' : rel1 α (x - d * (m : O)) (y - d * (m : O)) :=
        (hR _ _).1.1 (by rwa [hxE, hyE])
      have hb' := hbound _ hx_lt _ hr'
      calc y = d * (m : O) + (y - d * (m : O)) := hyE.symm
        _ ≤ d * (m : O) + ((x - d * (m : O)) + α + k) := (add_le_add_iff_left _).2 hb'
        _ = x + α + k := by rw [← add_assoc, ← add_assoc, hxE]

private lemma no_rel2_of_period {α d : O} (p : 0 < α) (dp : 0 < d) (hD : α ∣ d)
    (hW : Wall (rel1 α) d)
    (hno : ∀ x y, x < y → y ≤ d → ¬ rel2 α x y)
    {x y : O} (xy : x < y) (hb : y ≤ d * ω) : ¬ rel2 α x y := by
  have hfin : ∀ n : ℕ, ∀ u v, u < v → v ≤ d * (n : O) → ¬ rel2 α u v := by
    intro n
    induction n with
    | zero =>
      intro u v huv hv
      rw [Nat.cast_zero, mul_zero] at hv
      exact fun _ => huv.not_ge (hv.trans zero_le)
    | succ n ih =>
      intro u v huv hv hr
      by_cases hvn : v ≤ d * (n : O)
      · exact ih u v huv hvn hr
      · have hnv : d * (n : O) < v := lt_of_not_ge hvn
        have hWn := relative_wall_nat_repeat p hD hW n
        by_cases hun : u ≤ d * (n : O)
        · exact hWn u hun v hnv (rel2_le_rel1 hr)
        · have hnu : d * (n : O) < u := lt_of_not_ge hun
          have hDn : α ∣ d * (n : O) := dvd_mul_of_dvd_left hD _
          have hR := relative_grid_restart p hDn hWn
          have huE := Ordinal.add_sub_cancel_of_le hnu.le
          have hvE := Ordinal.add_sub_cancel_of_le hnv.le
          rw [Nat.cast_succ, mul_add_one] at hv
          exact hno (u - d * (n : O)) (v - d * (n : O))
            ((add_lt_add_iff_left (d * (n : O))).1 (huE.trans_lt (huv.trans_eq hvE.symm)))
            ((add_le_add_iff_left (d * (n : O))).1 (hvE.trans_le hv))
            ((hR _ _).2.1 (by rwa [huE, hvE]))
  intro hr
  rcases hb.lt_or_eq with hlt | heq
  · have hq := (Ordinal.lt_mul_iff_div_lt dp.ne').1 hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
    have hyn : y < d * (n : O) :=
      (Ordinal.lt_mul_iff_div_lt dp.ne').2 ((lt_add_one _).trans_eq hn)
    exact hfin n x y xy hyn.le hr
  · have hq := (Ordinal.lt_mul_iff_div_lt dp.ne').1 (xy.trans_eq heq)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
    have hxn : x < d * (n : O) :=
      (Ordinal.lt_mul_iff_div_lt dp.ne').2 ((lt_add_one _).trans_eq hn)
    have hny : d * (n : O) < y :=
      heq.symm ▸ (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 n)
    exact relative_wall_nat_repeat p hD hW n x hxn.le y hny (rel2_le_rel1 hr)

private lemma natCast_lt_eps {α : O} (ep : (ω : O) ^ α = α) (n : ℕ) : (n : O) < α := by
  have h1 := (admissible_epsilon ep).1
  have hω : ω < α := by
    have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, ep] at h
  exact (Ordinal.natCast_lt_omega0 n).trans hω

/-- Simultaneous inductive classification of the entire finite-power relative cycle tower
`cycleWall α k` and `cycleLimit α k` for any epsilon ordinal `α` (`ω ^ α = α`). -/
theorem cycle_rel1_tower {α : O} (ep : (ω : O) ^ α = α) :
    ∀ k : ℕ,
      Wall (rel1 α) (cycleWall α k) ∧
      (∀ x < cycleWall α k, ∀ y, rel1 α x y → y ≤ x + α + (k : O)) ∧
      (∀ x y, x < y → y ≤ cycleWall α k → ¬ rel2 α x y) ∧
      (Min1 (rel1 α) (cycleLimit α k) ∧
        IsLh (rel1 α) (cycleLimit α k) (cycleLimit α k + α + ((k + 1 : ℕ) : O)) ∧
        Wall (rel1 α) (cycleLimit α k + α + ((k + 1 : ℕ) : O))) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p : 0 < α := zero_lt_one.trans a1
  intro k
  induction k with
  | zero =>
    refine ⟨first_relative_cycle_wall ep, ?_, ?_, ?_⟩
    · intro x hx y hr
      simpa using rel1_bound_cycle0 ep hx hr
    · intro x y hxy hy
      exact no_relative_rowTwo_first_cycle ep hxy hy
    · simpa [cycleLimit, cycleWall] using relative_first_cycle_limit_exact_lh ep
  | succ k ih =>
    obtain ⟨hWk, hBdk, hNo2k, hMLk, hLhk, hWLhk⟩ := ih
    let Lk := cycleLimit α k
    let dk1 := cycleWall α (k + 1)
    let Lk1 := cycleLimit α (k + 1)
    have hDk : α ∣ cycleWall α k := cycleWall_dvd α k
    have hDpk : 0 < cycleWall α k := cycleWall_pos p k
    have hDLk : α ∣ Lk := cycleLimit_dvd α k
    have hDk1 : α ∣ dk1 := cycleWall_dvd α (k + 1)
    have hDpk1 : 0 < dk1 := cycleWall_pos p (k + 1)
    have hDLk1 : α ∣ Lk1 := cycleLimit_dvd α (k + 1)
    -- Step 1: Wall (rel1 α) dk1 by lifting Wall (rel1 α) (Lk + α + (k + 1)) across the cell
    have hWk1 : Wall (rel1 α) dk1 := by
      have hq : Lk + α = α * (α * ω ^ (k + 1 : ℕ) + 1) := by
        change cycleLimit α k + α = _
        rw [cycleLimit_eq ep k, mul_add_one]
      have hq1 : dk1 = α * ((α * ω ^ (k + 1 : ℕ) + 1) + 1) := by
        dsimp only [dk1]
        rw [cycleWall_succ_eq ep k, add_assoc, one_add_one_eq_two]
      have hlo : α * (α * ω ^ (k + 1 : ℕ) + 1) < Lk + α + ((k + 1 : ℕ) : O) := by
        rw [← hq]
        exact lt_add_of_pos_right _ (by exact_mod_cast Nat.zero_lt_succ k)
      have hhi : Lk + α + ((k + 1 : ℕ) : O) ≤ α * ((α * ω ^ (k + 1 : ℕ) + 1) + 1) := by
        rw [← hq1]
        change Lk + α + ((k + 1 : ℕ) : O) ≤ Lk + α + α
        exact (add_le_add_iff_left _).2 (natCast_lt_eps ep (k + 1)).le
      rw [hq1]
      exact wall_succ_grid_of_wall_in_cell a1 hWLhk hlo hhi
    -- Step 2: rel1 reach bound on [0, dk1)
    have hBdk1 : ∀ x < dk1, ∀ y, rel1 α x y → y ≤ x + α + ((k + 1 : ℕ) : O) := by
      intro x hx y hr
      by_cases hxL : x < Lk
      · have hq := (Ordinal.lt_mul_iff_div_lt hDpk.ne').1 hxL
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
        have hxn : x < cycleWall α k * (n : O) :=
          (Ordinal.lt_mul_iff_div_lt hDpk.ne').2 ((lt_add_one _).trans_eq hn)
        have hb := rel1_bound_of_period p hDk hWk hBdk hxn hr
        have hkle : ((k : ℕ) : O) ≤ ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.le_succ k
        exact hb.trans ((add_le_add_iff_left _).2 hkle)
      · have hLx : Lk ≤ x := le_of_not_gt hxL
        rcases hLx.lt_or_eq with hgt | rfl
        · rcases (rel1_le hr).lt_or_eq with hxy | rfl
          · have hdvd : α ∣ x := proper_rel1_dvd p hxy hr
            have hLk_eq : Lk = α * (α * ω ^ (k + 1 : ℕ)) := cycleLimit_eq ep k
            have hdk1_eq : dk1 = α * (α * ω ^ (k + 1 : ℕ) + 2) := cycleWall_succ_eq ep k
            have hx_eq : x = α * (α * ω ^ (k + 1 : ℕ) + 1) := by
              obtain ⟨j, rfl⟩ := hdvd
              have hlo : α * ω ^ (k + 1 : ℕ) < j :=
                (mul_lt_mul_iff_right₀ p).1 (hLk_eq ▸ hgt)
              have hhi : j < α * ω ^ (k + 1 : ℕ) + 2 :=
                (mul_lt_mul_iff_right₀ p).1 (hdk1_eq ▸ hx)
              have hle1 : α * ω ^ (k + 1 : ℕ) + 1 ≤ j := Order.add_one_le_of_lt hlo
              have hle2 : j ≤ α * ω ^ (k + 1 : ℕ) + 1 :=
                Order.le_of_lt_succ (by simpa only [Order.succ_eq_add_one, add_assoc,
                  one_add_one_eq_two] using hhi)
              rw [le_antisymm hle2 hle1]
            exact absurd hr (hx_eq ▸ no_proper_rel1_from_succ_multiple a1 (hx_eq ▸ hxy))
          · exact le_self_add.trans le_self_add
        · exact hLhk.2 hr
    -- Step 3: No rel2 on [0, dk1]
    have hNo2k1 : ∀ x y, x < y → y ≤ dk1 → ¬ rel2 α x y := by
      intro x y hxy hy hr
      by_cases hyL : y ≤ Lk
      · exact no_rel2_of_period p hDpk hDk hWk hNo2k hxy hyL hr
      · have hLy : Lk < y := lt_of_not_ge hyL
        have hLk_eq : Lk = α * (α * ω ^ (k + 1 : ℕ)) := cycleLimit_eq ep k
        have hdk1_eq : dk1 = α * (α * ω ^ (k + 1 : ℕ) + 2) := cycleWall_succ_eq ep k
        have hdvd : α ∣ y := by
          by_contra hnd
          have hyz : α * (y / α) + y % α = y := Ordinal.div_add_mod y α
          have hrem : 0 < y % α := pos_iff_ne_zero.2 fun h0 => by
            rw [h0, add_zero] at hyz
            exact hnd ⟨y / α, hyz.symm⟩
          exact no_rel2_in_cell p hxy ((lt_add_of_pos_right _ hrem).trans_eq hyz)
            (hyz.symm.trans_lt ((add_lt_add_iff_left _).2 (Ordinal.mod_lt _ p.ne'))) hr
        obtain ⟨j, rfl⟩ := hdvd
        have hlo : α * ω ^ (k + 1 : ℕ) < j := (mul_lt_mul_iff_right₀ p).1 (hLk_eq ▸ hLy)
        have hhi : j ≤ α * ω ^ (k + 1 : ℕ) + 2 := (mul_le_mul_iff_right₀ p).1 (hdk1_eq ▸ hy)
        have hle1 : α * ω ^ (k + 1 : ℕ) + 1 ≤ j := Order.add_one_le_of_lt hlo
        rcases hle1.lt_or_eq with hgt1 | rfl
        · have hj2 : j = (α * ω ^ (k + 1 : ℕ) + 1) + 1 := by
            apply le_antisymm
            · simpa only [add_assoc, one_add_one_eq_two] using hhi
            · exact Order.add_one_le_of_lt hgt1
          rw [hj2] at hxy hr
          exact no_proper_rel2_into_succ_multiple p hxy hr
        · exact no_proper_rel2_into_succ_multiple p hxy hr
    -- Step 4: Exact IsLh at Lk1 = dk1 * ω
    have hMLk1 : Min1 (rel1 α) Lk1 :=
      fun x hx => relative_period_limit_no_incoming p hDpk1 hDk1 hWk1 hx le_rfl
    have hrel_at : rel1 α Lk1 (Lk1 + α + ((k + 2 : ℕ) : O)) := by
      apply (relative_period_limit_pull_iff p hDpk1 hDk1 hWk1).2
      refine ⟨le_self_add.trans le_self_add, ?_⟩
      intro Y hYB hYC
      let g : O → O := fun z => Lk + (z - Lk1)
      have hYL (x : O) (hx : x ∈ Y) : Lk1 + (x - Lk1) = x :=
        Ordinal.add_sub_cancel_of_le (hYB x hx).1
      have hYle (x : O) (hx : x ∈ Y) : x ≤ Lk1 + α + ((k + 1 : ℕ) : O) := by
        have hlt := (hYB x hx).2
        rw [Nat.cast_succ, ← add_assoc] at hlt
        exact Order.le_of_lt_succ (by simpa only [Order.succ_eq_add_one] using hlt)
      have hgb (x : O) (hx : x ∈ Y) : g x ≤ dk1 := by
        have hsub : x - Lk1 ≤ α + ((k + 1 : ℕ) : O) :=
          (add_le_add_iff_left Lk1).1 (by rw [hYL x hx, ← add_assoc]; exact hYle x hx)
        calc g x = Lk + (x - Lk1) := rfl
          _ ≤ Lk + (α + ((k + 1 : ℕ) : O)) := (add_le_add_iff_left Lk).2 hsub
          _ = Lk + α + ((k + 1 : ℕ) : O) := by rw [add_assoc]
          _ ≤ Lk + α + α := (add_le_add_iff_left _).2 (natCast_lt_eps ep (k + 1)).le
          _ = dk1 := rfl
      refine ⟨g, ⟨hYC, ⟨?_, ?_⟩, ?_⟩, hgb⟩
      · intro x hx y hy hxy
        exact (add_lt_add_iff_left Lk).2 ((add_lt_add_iff_left Lk1).1
          ((hYL x hx).trans_lt (hxy.trans_eq (hYL y hy).symm)))
      · intro x hx y hy i _
        change fOp α i x = y ↔ fOp α i (Lk + (x - Lk1)) = Lk + (y - Lk1)
        conv_lhs => rw [← hYL x hx, ← hYL y hy]
        rw [relative_fOp_shift_grid p hDLk1, relative_fOp_shift_grid p hDLk,
          add_right_inj, add_right_inj]
      · intro x hx y hy
        constructor
        · intro hr
          rcases (rel1_le hr).lt_or_eq with hxy | rfl
          · have hdvd : α ∣ x := proper_rel1_dvd p hxy hr
            have hxL : x = Lk1 := by
              by_contra hne
              have hLk1_eq : Lk1 = α * (α * ω ^ (k + 2 : ℕ)) := cycleLimit_eq ep (k + 1)
              have hgt : Lk1 < x := (hYB x hx).1.lt_of_ne (Ne.symm hne)
              obtain ⟨j, rfl⟩ := hdvd
              have hlo : α * ω ^ (k + 2 : ℕ) < j := (mul_lt_mul_iff_right₀ p).1 (hLk1_eq ▸ hgt)
              have hhi : α * j < α * (α * ω ^ (k + 2 : ℕ) + 2) := by
                have h1 := hYle (α * j) hx
                have h2 : Lk1 + α + ((k + 1 : ℕ) : O) < Lk1 + α + α :=
                  (add_lt_add_iff_left _).2 (natCast_lt_eps ep (k + 1))
                have h3 : Lk1 + α + α = α * (α * ω ^ (k + 2 : ℕ) + 2) := by
                  rw [hLk1_eq, mul_add_two_eq]
                exact h1.trans_lt (h2.trans_eq h3)
              have hhi' : j < α * ω ^ (k + 2 : ℕ) + 2 := (mul_lt_mul_iff_right₀ p).1 hhi
              have hj : j = α * ω ^ (k + 2 : ℕ) + 1 :=
                le_antisymm
                  (Order.le_of_lt_succ (by simpa only [Order.succ_eq_add_one, add_assoc,
                    one_add_one_eq_two] using hhi'))
                  (Order.add_one_le_of_lt hlo)
              rw [hj] at hxy hr
              exact no_proper_rel1_from_succ_multiple a1 hxy hr
            change rel1 α (Lk + (x - Lk1)) (Lk + (y - Lk1))
            rw [hxL, Ordinal.sub_self, add_zero]
            have hy_sub : y - Lk1 ≤ α + ((k + 1 : ℕ) : O) :=
              (add_le_add_iff_left Lk1).1 (by rw [hYL y hy, ← add_assoc]; exact hYle y hy)
            have hgy : Lk + (y - Lk1) ≤ Lk + α + ((k + 1 : ℕ) : O) := by
              rw [add_assoc]
              exact (add_le_add_iff_left Lk).2 hy_sub
            exact relative_first_between le_self_add hgy hLhk.1
          · exact rel1_refl α _
        · intro hr
          rcases (rel2_le hr).lt_or_eq with hxy | rfl
          · have hLk1_eq : Lk1 = α * (α * ω ^ (k + 2 : ℕ)) := cycleLimit_eq ep (k + 1)
            have hLy : Lk1 < y := (hYB x hx).1.trans_lt hxy
            have hy_lt : y < Lk1 + α + α :=
              (hYle y hy).trans_lt ((add_lt_add_iff_left _).2 (natCast_lt_eps ep (k + 1)))
            have hdvd : α ∣ y := by
              by_contra hnd
              have hyz : α * (y / α) + y % α = y := Ordinal.div_add_mod y α
              have hrem : 0 < y % α := pos_iff_ne_zero.2 fun h0 => by
                rw [h0, add_zero] at hyz
                exact hnd ⟨y / α, hyz.symm⟩
              exact no_rel2_in_cell p hxy ((lt_add_of_pos_right _ hrem).trans_eq hyz)
                (hyz.symm.trans_lt ((add_lt_add_iff_left _).2 (Ordinal.mod_lt _ p.ne'))) hr
            obtain ⟨j, rfl⟩ := hdvd
            have hlo : α * ω ^ (k + 2 : ℕ) < j := (mul_lt_mul_iff_right₀ p).1 (hLk1_eq ▸ hLy)
            have hhi : j < α * ω ^ (k + 2 : ℕ) + 2 := by
              have h3 : Lk1 + α + α = α * (α * ω ^ (k + 2 : ℕ) + 2) := by
                rw [hLk1_eq, mul_add_two_eq]
              exact (mul_lt_mul_iff_right₀ p).1 (h3 ▸ hy_lt)
            have hj : j = α * ω ^ (k + 2 : ℕ) + 1 :=
              le_antisymm
                (Order.le_of_lt_succ (by simpa only [Order.succ_eq_add_one, add_assoc,
                  one_add_one_eq_two] using hhi))
                (Order.add_one_le_of_lt hlo)
            rw [hj] at hxy hr
            exact False.elim (no_proper_rel2_into_succ_multiple p hxy hr)
          · exact rel2_refl α _
    have hstop : ¬ rel1 α Lk1 (Lk1 + α + ((k + 2 : ℕ) : O) + 1) := by
      intro hreach
      let tail : Finset O := (Finset.range (k + 3)).image (fun j : ℕ => Lk1 + α + (j : O))
      let Y : Finset O := insert Lk1 tail
      have hmL : Lk1 ∈ Y := Finset.mem_insert_self _ _
      have hmt (j : ℕ) (hj : j < k + 3) : Lk1 + α + (j : O) ∈ Y :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
      have hDLa : α ∣ Lk1 + α := dvd_add hDLk1 (dvd_refl α)
      have hYB : ∀ x ∈ Y, Lk1 ≤ x ∧ x < Lk1 + α + ((k + 2 : ℕ) : O) + 1 := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hxt
        · refine ⟨le_rfl, ?_⟩
          have h1 : Lk1 < Lk1 + α := lt_add_of_pos_right Lk1 p
          exact h1.trans_le (le_self_add.trans le_self_add)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hxt
          have hjle : j ≤ k + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hjle' : (j : O) ≤ ((k + 2 : ℕ) : O) := by exact_mod_cast hjle
          refine ⟨le_self_add.trans le_self_add, ?_⟩
          exact ((add_le_add_iff_left (Lk1 + α)).2 hjle').trans_lt (lt_add_one _)
      have hYC : IsRhoClosed α (↑Y : Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro x hx
        have hx' : x ∈ Y := hx
        rcases Finset.mem_insert.1 hx' with rfl | hxt
        · rw [(fOp_zero_eq_self_iff_dvd p).2 hDLk1]
          exact hmL
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hxt
          cases j with
          | zero =>
            simp only [Nat.cast_zero, add_zero]
            rw [(fOp_zero_eq_self_iff_dvd p).2 hDLa]
            simpa using hmt 0 (Nat.zero_lt_succ (k + 2))
          | succ j' =>
            obtain ⟨q, hq⟩ := hDLa
            have hjlt : ((j' + 1 : ℕ) : O) < α := natCast_lt_eps ep (j' + 1)
            have hjne : ((j' + 1 : ℕ) : O) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j'
            rw [hq, fOp_of_mul_add hjlt, if_neg hjne, ← hq]
            simpa using hmt 0 (Nat.zero_lt_succ (k + 2))
      obtain ⟨g, hG, hGB⟩ := (relative_period_limit_pull_iff p hDpk1 hDk1 hWk1).1 hreach |>.2 Y hYB hYC
      have hG' : DotAnswerCoreWall.Cover α (rel1 α) (rel2 α) ∅ Y g :=
        ⟨by simpa using hG, by simp⟩
      have hm0 : Lk1 + α ∈ Y := by simpa using hmt 0 (Nat.zero_lt_succ (k + 2))
      have hdvdL : α ∣ g Lk1 :=
        (rem_eq_zero_iff_dvd p).1 ((cover_pin_rem p hG' (Finset.mem_union_right _ hmL)).2.trans
          ((rem_eq_zero_iff_dvd p).2 hDLk1))
      have hdvd0 : α ∣ g (Lk1 + α) :=
        (rem_eq_zero_iff_dvd p).1 ((cover_pin_rem p hG' (Finset.mem_union_right _ hm0)).2.trans
          ((rem_eq_zero_iff_dvd p).2 hDLa))
      have hgL_lt : g Lk1 < g (Lk1 + α) :=
        hG.2.1.1 hmL hm0 (lt_add_of_pos_right Lk1 p)
      have hg_step0 : g Lk1 + α ≤ g (Lk1 + α) := by
        obtain ⟨q1, hq1⟩ := hdvdL
        obtain ⟨q2, hq2⟩ := hdvd0
        rw [hq1, hq2] at hgL_lt ⊢
        have hq12 : q1 < q2 := (mul_lt_mul_iff_right₀ p).1 hgL_lt
        rw [← mul_add_one]
        exact (mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt hq12)
      have hg_tail : ∀ j : ℕ, j < k + 3 → g Lk1 + α + (j : O) ≤ g (Lk1 + α + (j : O)) := by
        intro j hj
        induction j with
        | zero => simpa using hg_step0
        | succ j ihj =>
          have hj' : j < k + 3 := Nat.lt_of_succ_lt hj
          have hlt : g (Lk1 + α + (j : O)) < g (Lk1 + α + ((j + 1 : ℕ) : O)) :=
            hG.2.1.1 (hmt j hj') (hmt (j + 1) hj)
              (by rw [Nat.cast_succ, ← add_assoc]; exact lt_add_one _)
          rw [Nat.cast_succ, ← add_assoc]
          exact Order.add_one_le_of_lt ((ihj hj').trans_lt hlt)
      have hmtop : Lk1 + α + ((k + 2 : ℕ) : O) ∈ Y := hmt (k + 2) (Nat.lt_succ_self (k + 2))
      have hge_top : g Lk1 + α + ((k + 2 : ℕ) : O) ≤ g (Lk1 + α + ((k + 2 : ℕ) : O)) :=
        hg_tail (k + 2) (Nat.lt_succ_self (k + 2))
      have hgL_lt_dk1 : g Lk1 < dk1 :=
        (hG.2.1.1 hmL hmtop ((lt_add_of_pos_right Lk1 p).trans_le le_self_add)).trans_le
          (hGB _ hmtop)
      have hrel_g : rel1 α (g Lk1) (g (Lk1 + α + ((k + 2 : ℕ) : O))) :=
        (hG.2.2 Lk1 hmL _ hmtop).1 hrel_at
      have hle_top : g (Lk1 + α + ((k + 2 : ℕ) : O)) ≤ g Lk1 + α + ((k + 1 : ℕ) : O) :=
        hBdk1 _ hgL_lt_dk1 _ hrel_g
      have hcontra : g Lk1 + α + ((k + 2 : ℕ) : O) ≤ g Lk1 + α + ((k + 1 : ℕ) : O) :=
        hge_top.trans hle_top
      have hlt_nat : ((k + 1 : ℕ) : O) < ((k + 2 : ℕ) : O) := by
        exact_mod_cast Nat.lt_succ_self (k + 1)
      exact ((add_lt_add_iff_left (g Lk1 + α)).2 hlt_nat).not_ge hcontra
    have hLhk1 : IsLh (rel1 α) Lk1 (Lk1 + α + ((k + 2 : ℕ) : O)) := by
      refine ⟨hrel_at, ?_⟩
      intro y hy
      by_contra hgt
      push Not at hgt
      exact hstop (relative_first_between ((rel1_le hrel_at).trans (lt_add_one _).le)
        (Order.add_one_le_of_lt hgt) hy)
    have hWLhk1 : Wall (rel1 α) (Lk1 + α + ((k + 2 : ℕ) : O)) :=
      RnKappaIndex.wall_of_isLh (DotAnswerCoreWall.rel1_laws p) hMLk1 hLhk1
    exact ⟨hWk1, hBdk1, hNo2k1, hMLk1, hLhk1, hWLhk1⟩

theorem cycleWall_isWall {α : O} (ep : (ω : O) ^ α = α) (k : ℕ) :
    Wall (rel1 α) (cycleWall α k) :=
  (cycle_rel1_tower ep k).1

theorem cycleLimit_exact_lh {α : O} (ep : (ω : O) ^ α = α) (k : ℕ) :
    Min1 (rel1 α) (cycleLimit α k) ∧
    IsLh (rel1 α) (cycleLimit α k) (cycleLimit α k + α + ((k + 1 : ℕ) : O)) ∧
    Wall (rel1 α) (cycleLimit α k + α + ((k + 1 : ℕ) : O)) :=
  (cycle_rel1_tower ep k).2.2.2

theorem no_relative_rowTwo_cycleN {α : O} (ep : (ω : O) ^ α = α) (k : ℕ)
    {x y : O} (hxy : x < y) (hy : y ≤ cycleLimit α k) : ¬ rel2 α x y := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  exact no_rel2_of_period p (cycleWall_pos p k) (cycleWall_dvd α k)
    (cycleWall_isWall ep k) (cycle_rel1_tower ep k).2.2.1 hxy hy

/-- **Uniform `rel2 α` barrier through `α * (α * ω ^ ω)`:**
for every epsilon ordinal `α` (`ω ^ α = α`), no proper `rel2 α` edge exists up to
`α * (α * ω ^ ω)`. -/
theorem no_relative_rowTwo_poly_cycles {α x y : O} (ep : (ω : O) ^ α = α)
    (hxy : x < y) (hy : y ≤ α * (α * ω ^ ω)) : ¬ rel2 α x y := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have hsup : (⨆ k : ℕ, cycleLimit α k) = α * (α * ω ^ ω) := by
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun k => ?_
      rw [cycleLimit_eq ep k]
      have hpow : (ω : O) ^ (k + 1 : ℕ) ≤ ω ^ ω := by
        rw [← Ordinal.opow_natCast]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
          (Ordinal.natCast_lt_omega0 (k + 1)).le
      exact mul_le_mul_right (mul_le_mul_right hpow α) α
    · have h1 : (ω : O) ^ ω = ⨆ k : ℕ, (ω : O) ^ (k + 1 : ℕ) := by
        refine le_antisymm ?_ ?_
        · have hω : (ω : O) = ⨆ k : ℕ, ((k + 1 : ℕ) : O) := by
            apply le_antisymm
            · rw [← Ordinal.iSup_natCast]
              refine Ordinal.iSup_le fun n => ?_
              exact (Ordinal.le_iSup (fun k : ℕ => ((k + 1 : ℕ) : O)) n).trans'
                (by exact_mod_cast Nat.le_succ n)
            · exact Ordinal.iSup_le fun k => (Ordinal.natCast_lt_omega0 (k + 1)).le
          conv_lhs => arg 2; rw [hω]
          rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
          exact Ordinal.iSup_le fun k => by
            rw [Ordinal.opow_natCast]
            exact Ordinal.le_iSup (fun m : ℕ => (ω : O) ^ (m + 1 : ℕ)) k
        · refine Ordinal.iSup_le fun k => ?_
          rw [← Ordinal.opow_natCast]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
            (Ordinal.natCast_lt_omega0 (k + 1)).le
      have h2 : α * (α * ω ^ ω) = ⨆ k : ℕ, α * (α * (ω : O) ^ (k + 1 : ℕ)) := by
        rw [h1, (Ordinal.isNormal_mul_right p).map_iSup Ordinal.bddAbove_of_small,
          (Ordinal.isNormal_mul_right p).map_iSup Ordinal.bddAbove_of_small]
      rw [h2]
      refine Ordinal.iSup_le fun k => ?_
      rw [← cycleLimit_eq ep k]
      exact Ordinal.le_iSup (fun m : ℕ => cycleLimit α m) k
  intro hr
  rcases hy.lt_or_eq with hlt | heq
  · rw [← hsup] at hlt
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hlt
    exact no_relative_rowTwo_cycleN ep k hxy hk.le hr
  · have hxlt : x < ⨆ k : ℕ, cycleLimit α k := hsup.symm ▸ (hxy.trans_eq heq)
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hxlt
    have hlt_wall : cycleLimit α k < cycleWall α (k + 1) := cycleLimit_lt_cycleWall_succ p k
    have hwall_lt : cycleWall α (k + 1) < y := by
      rw [heq, cycleWall_succ_eq ep k]
      have hpow : (α * ω ^ (k + 1 : ℕ) + 2) < α * ω ^ ω := by
        have hlt1 : α * ω ^ (k + 1 : ℕ) + 2 < α * ω ^ (k + 2 : ℕ) := by
          have hlim : Order.IsSuccLimit (α * ω ^ (k + 1 : ℕ)) := by
            have hL : Order.IsSuccLimit (ω ^ (k + 1 : ℕ)) := by
              rw [← Ordinal.opow_natCast]
              exact isSuccLimit_omega0_opow (by exact_mod_cast Nat.zero_lt_succ k : (0 : O) < (k + 1 : ℕ))
            exact Ordinal.isSuccLimit_mul_right p hL
          have h2pos : (0 : O) < 2 := by exact_mod_cast Nat.zero_lt_two
          have hpos : (0 : O) < α * ω ^ (k + 1 : ℕ) + 2 :=
            zero_le.trans_lt (lt_add_of_pos_right _ h2pos)
          calc α * ω ^ (k + 1 : ℕ) + 2
              < (α * ω ^ (k + 1 : ℕ) + 2) * ω :=
                by simpa using (mul_lt_mul_iff_right₀ hpos).2 Ordinal.one_lt_omega0
            _ = α * ω ^ (k + 1 : ℕ) * ω := add_two_mul_omega_eq hlim
            _ = α * ω ^ (k + 2 : ℕ) := by rw [mul_assoc, ← pow_succ]
        have hle2 : α * ω ^ (k + 2 : ℕ) ≤ α * ω ^ ω := by
          apply mul_le_mul_right
          rw [← Ordinal.opow_natCast]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
            (Ordinal.natCast_lt_omega0 (k + 2)).le
        exact hlt1.trans_le hle2
      exact (mul_lt_mul_iff_right₀ p).2 hpow
    exact cycleWall_isWall ep (k + 1) x (hk.trans hlt_wall).le y hwall_lt (rel2_le_rel1 hr)

/-! ### 3. Periodic Shift of `powerCap` and `terminalCap` Across the Polynomial Cycle Tower -/

private lemma isSuccLimit_add_of_right (a : O) {b : O} (hb : Order.IsSuccLimit b) :
    Order.IsSuccLimit (a + b) := by
  refine Order.isSuccLimit_iff_of_orderBot.2 ⟨?_, ?_⟩
  · intro h
    have hb0 : b = 0 := nonpos_iff_eq_zero.1 (le_add_self.trans h.le)
    exact hb.ne_bot hb0
  · intro y hy
    have hlt : y < a + b := hy.lt
    have h1 : y + 1 < a + b := by
      by_cases hya : y < a
      · have hle : y + 1 ≤ a := Order.add_one_le_of_lt hya
        exact hle.trans_lt (lt_add_of_pos_right a (pos_iff_ne_zero.2 hb.ne_bot))
      · have hay : a ≤ y := le_of_not_gt hya
        have hsub : y - a < b := (add_lt_add_iff_left a).1
          ((Ordinal.add_sub_cancel_of_le hay).trans_lt hlt)
        have hsub1 : (y - a) + 1 < b := hb.add_one_lt hsub
        calc y + 1 = a + (y - a) + 1 := by rw [Ordinal.add_sub_cancel_of_le hay]
          _ = a + ((y - a) + 1) := by rw [add_assoc]
          _ < a + b := (add_lt_add_iff_left a).2 hsub1
    exact hy.2 (lt_add_one y) h1

/-- Helper: `limitPowerCut R α η = ⨆ g : Set.Iio η, powerCap R α g.val`. -/
private lemma limitPowerCut_eq_iSup (R : Rows) (α η : O) :
    limitPowerCut R α η = ⨆ g : Set.Iio η, powerCap R α g.val := by
  unfold limitPowerCut powerCap
  exact Ordinal.mul_iSup α _

/-- Helper: if `α ∣ d` and `0 < e`, then `d + e` is a successor multiple of `α` iff `e` is. -/
private lemma exists_succ_mul_add_iff {α d e : O} (p : 0 < α) (hD : α ∣ d) (he : 0 < e) :
    (∃ j : O, d + e = α * (j + 1)) ↔ (∃ j : O, e = α * (j + 1)) := by
  obtain ⟨q, rfl⟩ := hD
  constructor
  · rintro ⟨j, hj⟩
    have hlt : α * q < α * (j + 1) := by
      rw [← hj]
      exact lt_add_of_pos_right _ he
    have hqj : q ≤ j := Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ p).1 hlt)
    refine ⟨j - q, ?_⟩
    have hsum : α * q + α * (j - q + 1) = α * (j + 1) := by
      rw [← mul_add, ← add_assoc, Ordinal.add_sub_cancel_of_le hqj]
    exact add_left_cancel (hj.trans hsum.symm)
  · rintro ⟨j, rfl⟩
    exact ⟨q + j, by rw [← mul_add, add_assoc]⟩

/-- Helper: `powerCap` at finite offsets `ζ + n` from `powerCap R α ζ = d`. -/
private lemma powerCap_add_nat {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ζ d : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (hcap : powerCap R α ζ = d) :
    ∀ n : ℕ, (ω : O) ^ (ζ + (n : O)) < muVal R α →
      powerCap R α (ζ + (n : O)) = d + α * (n : O)
  | 0, _ => by simpa using hcap
  | n + 1, hlt => by
    have hprev : (ω : O) ^ (ζ + (n : O)) < muVal R α := by
      have h1 : ζ + (n : O) < ζ + ((n + 1 : ℕ) : O) := by
        rw [Nat.cast_succ, ← add_assoc]
        exact lt_add_one _
      exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1).trans hlt
    have hlt' : (ω : O) ^ ((ζ + (n : O)) + 1) < muVal R α := by
      simpa [Nat.cast_succ, add_assoc] using hlt
    rw [Nat.cast_succ, ← add_assoc, powerCap_succ hR aa ep hlt',
      powerCap_add_nat hR aa ep hcap n hprev, mul_add_one, add_assoc]

/-- **Periodic shift of `limitPowerCut` and `powerCap`:**
if `powerCap R α ζ = d` where `α ∣ d` and `Wall (rel1 α) d`, then for every ordinal `σ ≥ ω`
with `ω ^ (ζ + σ) < muVal R α`, `powerCap R α (ζ + σ) = d + powerCap R α σ`
(and at limits `σ ≥ ω` with `ω ^ (ζ + σ) ≤ muVal R α`,
`limitPowerCut R α (ζ + σ) = d + limitPowerCut R α σ`). -/
theorem powerCap_periodic_shift {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ζ d : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (hD : α ∣ d) (hW : Wall (rel1 α) d) (hcap : powerCap R α ζ = d) :
    ∀ σ : O, ω ≤ σ →
      ((Order.IsSuccLimit σ → (ω : O) ^ (ζ + σ) ≤ muVal R α →
        limitPowerCut R α (ζ + σ) = d + limitPowerCut R α σ) ∧
      ((ω : O) ^ (ζ + σ) < muVal R α →
        powerCap R α (ζ + σ) = d + powerCap R α σ)) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  intro σ
  induction σ using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (not_le_of_gt Ordinal.omega0_pos)
  | add_one τ ih =>
    intro hω
    have hnotlim : ¬ Order.IsSuccLimit (τ + 1) := by
      rw [← Order.succ_eq_add_one]
      exact Order.not_isSuccLimit_succ τ
    refine ⟨fun hlim => absurd hlim hnotlim, fun hlt => ?_⟩
    have hτ_le : ω ≤ τ := by
      by_contra hltω
      have hτ : τ < ω := lt_of_not_ge hltω
      have hτ1 : τ + 1 < ω := Ordinal.isSuccLimit_omega0.add_one_lt hτ
      exact hτ1.not_ge hω
    have hlt_τ : (ω : O) ^ (ζ + τ) < muVal R α :=
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        (by rw [← add_assoc]; exact lt_add_one (ζ + τ))).trans hlt
    have hlt_σ : (ω : O) ^ (τ + 1) < muVal R α :=
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans_lt hlt
    rw [← add_assoc, powerCap_succ hR aa ep (by rwa [add_assoc]),
      (ih hτ_le).2 hlt_τ, powerCap_succ hR aa ep hlt_σ, add_assoc]
  | limit σ hlim ih =>
    intro hω
    have hcut : (ω : O) ^ (ζ + σ) ≤ muVal R α →
        limitPowerCut R α (ζ + σ) = d + limitPowerCut R α σ := by
      intro hle
      have hle_σ : (ω : O) ^ σ ≤ muVal R α :=
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans hle
      rw [limitPowerCut_eq_iSup, limitPowerCut_eq_iSup]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun ⟨γ, hγ⟩ => ?_
        dsimp only
        by_cases hγz : γ < ζ
        · have hnt : (ω : O) ^ ζ < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
              (lt_add_of_pos_right ζ (pos_iff_ne_zero.2 hlim.ne_bot))).trans_le hle
          have h1 : powerCap R α γ ≤ d :=
            (powerCap_strict hR aa ep hγz hnt).le.trans_eq hcap
          exact h1.trans le_self_add
        · have hle_z : ζ ≤ γ := le_of_not_gt hγz
          have hsub : γ - ζ < σ := (add_lt_add_iff_left ζ).1
            ((Ordinal.add_sub_cancel_of_le hle_z).trans_lt hγ)
          have hnt_γ : (ω : O) ^ (ζ + (γ - ζ)) < muVal R α := by
            rw [Ordinal.add_sub_cancel_of_le hle_z]
            exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hγ).trans_le hle
          rw [← Ordinal.add_sub_cancel_of_le hle_z]
          by_cases hsubω : γ - ζ < ω
          · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hsubω
            rw [hn, powerCap_add_nat hR aa ep hcap n (hn ▸ hnt_γ)]
            have hnt_n : (ω : O) ^ (n : O) < muVal R α :=
              ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
                ((Ordinal.natCast_lt_omega0 n).trans_le hω)).trans_le hle_σ
            have hpc_n : powerCap R α (n : O) = α * ((n : O) + 1) :=
              powerCap_first_cycles hR aa ep
                ((Ordinal.natCast_lt_omega0 n).trans_le (Ordinal.le_mul_right ω p)) hnt_n
            have hle_n : α * (n : O) ≤ powerCap R α (n : O) := by
              rw [hpc_n]
              exact mul_le_mul_right le_self_add α
            exact ((add_le_add_iff_left d).2 hle_n).trans
              ((add_le_add_iff_left d).2
                (Ordinal.le_iSup (fun g : Set.Iio σ => powerCap R α g.val)
                  ⟨(n : O), (Ordinal.natCast_lt_omega0 n).trans_le hω⟩))
          · have hgeω : ω ≤ γ - ζ := le_of_not_gt hsubω
            rw [(ih (γ - ζ) hsub hgeω).2 hnt_γ]
            exact (add_le_add_iff_left d).2
              (Ordinal.le_iSup (fun g : Set.Iio σ => powerCap R α g.val) ⟨γ - ζ, hsub⟩)
      · have hne : Nonempty (Set.Iio σ) := ⟨⟨0, pos_iff_ne_zero.2 hlim.ne_bot⟩⟩
        rw [(Ordinal.isNormal_add_right d).map_iSup Ordinal.bddAbove_of_small]
        refine Ordinal.iSup_le fun ⟨τ, hτ⟩ => ?_
        dsimp only
        by_cases hτω : τ < ω
        · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hτω
          have hnt_n : (ω : O) ^ (n : O) < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hτ).trans_le hle_σ
          have hpc_n : powerCap R α (n : O) = α * ((n : O) + 1) :=
            powerCap_first_cycles hR aa ep
              ((Ordinal.natCast_lt_omega0 n).trans_le (Ordinal.le_mul_right ω p)) hnt_n
          have hnt_n1 : (ω : O) ^ (ζ + ((n + 1 : ℕ) : O)) < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
              ((add_lt_add_iff_left ζ).2 ((Ordinal.natCast_lt_omega0 (n + 1)).trans_le hω))).trans_le hle
          have hcap_n1 := powerCap_add_nat hR aa ep hcap (n + 1) hnt_n1
          rw [hpc_n, ← Nat.cast_succ, ← hcap_n1]
          exact Ordinal.le_iSup (fun g : Set.Iio (ζ + σ) => powerCap R α g.val)
            ⟨ζ + ((n + 1 : ℕ) : O),
              (add_lt_add_iff_left ζ).2 ((Ordinal.natCast_lt_omega0 (n + 1)).trans_le hω)⟩
        · have hgeω : ω ≤ τ := le_of_not_gt hτω
          have hnt_zτ : (ω : O) ^ (ζ + τ) < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
              ((add_lt_add_iff_left ζ).2 hτ)).trans_le hle
          rw [← (ih τ hτ hgeω).2 hnt_zτ]
          exact Ordinal.le_iSup (fun g : Set.Iio (ζ + σ) => powerCap R α g.val)
            ⟨ζ + τ, (add_lt_add_iff_left ζ).2 hτ⟩
    refine ⟨fun _ => hcut, fun hlt => ?_⟩
    have hlt_σ : (ω : O) ^ σ < muVal R α :=
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans_lt hlt
    have hlim_z : Order.IsSuccLimit (ζ + σ) := isSuccLimit_add_of_right ζ hlim
    have hc_eq := hcut hlt.le
    let c := limitPowerCut R α σ
    have hM_c : Min1 (rel1 α) c := (limitPowerCut_roots_cofinal hR aa ep hlim hlt_σ.le).2.2
    have hM_dc : Min1 (rel1 α) (d + c) := by
      rw [← hc_eq]
      exact (limitPowerCut_roots_cofinal hR aa ep hlim_z hlt.le).2.2
    have hroot_c : relRoot α c = c := le_antisymm (rel1_le (relRoot_reaches _ _))
      (not_lt.mp fun h => hM_c _ h (relRoot_reaches _ _))
    have hroot_dc : relRoot α (d + c) = d + c := le_antisymm (rel1_le (relRoot_reaches _ _))
      (not_lt.mp fun h => hM_dc _ h (relRoot_reaches _ _))
    obtain ⟨e, hce, hLh_e, _, hin_e, hout_e⟩ := native_power_limit_cap hR aa ep hlim hlt_σ
    obtain ⟨e', _, hLh_e', _, hin_e', hout_e'⟩ := native_power_limit_cap hR aa ep hlim_z hlt
    change IsLh (rel1 α) (relRoot α c) e at hLh_e
    rw [hroot_c] at hLh_e
    change IsLh (rel1 α) (relRoot α (limitPowerCut R α (ζ + σ))) e' at hLh_e'
    rw [hc_eq, hroot_dc] at hLh_e'
    have hLh_de : IsLh (rel1 α) (d + c) (d + e) := relative_grid_restart_lh p hD hW hLh_e
    have he'_eq : e' = d + e := (hLh_de.2 hLh_e'.1).antisymm (hLh_e'.2 hLh_de.1)
    have hc_pos : 0 < c := by
      have h0lt : (0 : O) < σ := pos_iff_ne_zero.2 hlim.ne_bot
      have h0nt : (ω : O) ^ (0 : O) < muVal R α :=
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h0lt).trans hlt_σ
      exact (powerCap_pos hR aa ep h0nt).trans_le
        (limitPowerCut_bounds hR aa ep hlim h0lt hlt_σ.le).le
    have he_pos : 0 < e := hc_pos.trans_le hce
    by_cases hgrid : ∃ j : O, e = α * (j + 1)
    · have hgrid' : ∃ j : O, e' = α * (j + 1) := he'_eq ▸ (exists_succ_mul_add_iff p hD he_pos).2 hgrid
      rw [hin_e' hgrid', hin_e hgrid, he'_eq]
    · have hgrid' : ¬ ∃ j : O, e' = α * (j + 1) :=
        he'_eq ▸ mt (exists_succ_mul_add_iff p hD he_pos).1 hgrid
      rw [hout_e' hgrid', hout_e hgrid, he'_eq, add_assoc]

/-- Terminal-cap upper bound under a periodic shift: if `powerCap R α ζ0 = d0` (`α ∣ d0`,
`Wall (rel1 α) d0`), `α ∣ B`, `α * ω ≤ B`, and `powerCap R α τ < B` for all `τ < ζ`, then for
every `0 < σ < ζ` with `ω ^ (ζ0 + σ) = muVal R α`, `terminalCap R α (ζ0 + σ) < d0 + B`. -/
private lemma terminalCap_periodic_shift_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ζ0 d0 ζ B σ : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (hD0 : α ∣ d0) (hW0 : Wall (rel1 α) d0) (hcap : powerCap R α ζ0 = d0)
    (hζ_le : ζ ≤ ζ0) (hDB : α ∣ B) (hBω : α * ω ≤ B)
    (hsmall : ∀ τ < ζ, (ω : O) ^ τ < muVal R α → powerCap R α τ < B)
    (hσ0 : 0 < σ) (hσζ : σ < ζ) (hterm : (ω : O) ^ (ζ0 + σ) = muVal R α) :
    terminalCap R α (ζ0 + σ) < d0 + B := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have hle_mu : (ω : O) ^ (ζ0 + σ) ≤ muVal R α := hterm.le
  induction σ using Ordinal.limitRecOn with
  | zero => exact absurd hσ0 (lt_irrefl 0)
  | add_one τ _ =>
    rw [← add_assoc] at hterm ⊢
    obtain ⟨r, hr, htc⟩ := terminal_succ_cap hR aa ep hterm
    rw [htc]
    have hnt_zτ : (ω : O) ^ (ζ0 + τ) < muVal R α :=
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_add_one (ζ0 + τ))).trans_eq hterm
    by_cases hτω : τ < ω
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hτω
      rw [powerCap_add_nat hR aa ep hcap n hnt_zτ]
      have h1 : α * (n : O) + r < α * ((n + 1 : ℕ) : O) := by
        rw [Nat.cast_succ, mul_add_one]
        exact (add_lt_add_iff_left _).2 hr
      have h2 : α * ((n + 1 : ℕ) : O) < α * ω :=
        (mul_lt_mul_iff_right₀ p).2 (Ordinal.natCast_lt_omega0 (n + 1))
      rw [add_assoc]
      exact (add_lt_add_iff_left d0).2 ((h1.trans h2).trans_le hBω)
    · have hgeω : ω ≤ τ := le_of_not_gt hτω
      have hnt_τ : (ω : O) ^ τ < muVal R α :=
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans_lt hnt_zτ
      rw [(powerCap_periodic_shift hR aa ep hD0 hW0 hcap τ hgeω).2 hnt_zτ, add_assoc]
      have hlt_B : powerCap R α τ < B := hsmall τ ((lt_add_one τ).trans hσζ) hnt_τ
      obtain ⟨qB, rfl⟩ := hDB
      have hq_lt : powerWidthIdx R α τ < qB := (mul_lt_mul_iff_right₀ p).1 hlt_B
      have hle_B : powerCap R α τ + α ≤ α * qB := by
        unfold powerCap
        rw [← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt hq_lt) α
      exact (add_lt_add_iff_left d0).2 (((add_lt_add_iff_left _).2 hr).trans_le hle_B)
  | limit σ hlim _ =>
    have hωσ : ω ≤ σ := Ordinal.omega0_le_of_isSuccLimit hlim
    have hlim_z : Order.IsSuccLimit (ζ0 + σ) := isSuccLimit_add_of_right ζ0 hlim
    have hc_eq := (powerCap_periodic_shift hR aa ep hD0 hW0 hcap σ hωσ).1 hlim hle_mu
    have hnt_σ : (ω : O) ^ σ < muVal R α := by
      have hlt : σ < ζ0 + σ := (hσζ.trans_le hζ_le).trans_le le_self_add
      exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hlt).trans_eq hterm
    obtain ⟨e, _, hLh_e, _, hin_e, hout_e⟩ := native_power_limit_cap hR aa ep hlim hnt_σ
    have hM_c : Min1 (rel1 α) (limitPowerCut R α σ) :=
      (limitPowerCut_roots_cofinal hR aa ep hlim hnt_σ.le).2.2
    have hroot_c : relRoot α (limitPowerCut R α σ) = limitPowerCut R α σ :=
      le_antisymm (rel1_le (relRoot_reaches _ _))
        (not_lt.mp fun h => hM_c _ h (relRoot_reaches _ _))
    rw [hroot_c] at hLh_e
    obtain ⟨e', hLh_e', _, _, hhi⟩ :=
      terminal_finite_tail_cut_bounds hR aa ep hlim_z 0 (by simpa using hterm)
    simp only [Nat.cast_zero, add_zero, zero_add, mul_one] at hhi
    rw [hc_eq] at hLh_e'
    have hLh_de : IsLh (rel1 α) (d0 + limitPowerCut R α σ) (d0 + e) :=
      relative_grid_restart_lh p hD0 hW0 hLh_e
    have he'_eq : e' = d0 + e := (hLh_de.2 hLh_e'.1).antisymm (hLh_e'.2 hLh_de.1)
    have hlt_B : powerCap R α σ < B := hsmall σ hσζ hnt_σ
    have he_add_le : e + α ≤ B := by
      by_cases hgrid : ∃ j : O, e = α * (j + 1)
      · have hpe : powerCap R α σ = e := hin_e hgrid
        rw [hpe] at hlt_B
        obtain ⟨qB, rfl⟩ := hDB
        obtain ⟨j, rfl⟩ := hgrid
        have hq_lt : j + 1 < qB := (mul_lt_mul_iff_right₀ p).1 hlt_B
        rw [← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt hq_lt) α
      · rw [← hout_e hgrid]
        exact hlt_B.le
    rw [he'_eq, add_assoc] at hhi
    exact hhi.trans_le ((add_le_add_iff_left d0).2 he_add_le)

/-- **Uniform polynomial-cycle calibration of `powerCap` and `terminalCap`:**
for every `k : ℕ`, writing `ζ_k = α * ω ^ (k + 1)` and `d_k = cycleWall α (k + 1)`:
1. For all `γ < ζ_k` with `ω ^ γ < muVal R α`, `powerCap R α γ < d_k`.
2. If `ω ^ ζ_k < muVal R α`, `powerCap R α ζ_k = d_k`.
3. For all `γ ≤ ζ_k` with `ω ^ γ = muVal R α`, `terminalCap R α γ < d_k`. -/
theorem cycleN_caps_induction {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) :
    ∀ k : ℕ,
      (∀ γ < α * ω ^ (k + 1 : ℕ), (ω : O) ^ γ < muVal R α →
        powerCap R α γ < cycleWall α (k + 1)) ∧
      ((ω : O) ^ (α * ω ^ (k + 1 : ℕ)) ≤ muVal R α →
        limitPowerCut R α (α * ω ^ (k + 1 : ℕ)) = cycleLimit α k) ∧
      ((ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α →
        powerCap R α (α * ω ^ (k + 1 : ℕ)) = cycleWall α (k + 1)) ∧
      (∀ γ ≤ α * ω ^ (k + 1 : ℕ), (ω : O) ^ γ = muVal R α →
        terminalCap R α γ < cycleWall α (k + 1)) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  intro k
  induction k with
  | zero =>
    have hwall1 : cycleWall α 1 = α * (α * ω + 2) := by
      simpa [pow_one] using cycleWall_succ_eq ep 0
    have hlim0 : cycleLimit α 0 = α * (α * ω) := by
      simpa [pow_one] using cycleLimit_eq ep 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro γ hγ hnt
      rw [pow_one] at hγ
      rw [powerCap_first_cycles hR aa ep hγ hnt, hwall1]
      exact (mul_lt_mul_iff_right₀ p).2
        (by
          have h1 : γ + 1 < α * ω :=
            (Ordinal.isSuccLimit_mul_right p Ordinal.isSuccLimit_omega0).add_one_lt hγ
          exact h1.trans (lt_add_of_pos_right _ (by exact_mod_cast Nat.zero_lt_two)))
    · intro hle
      rw [pow_one] at hle ⊢
      rw [hlim0, limitPowerCut_eq_iSup]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun ⟨γ, hγ⟩ => ?_
        have hnt : (ω : O) ^ γ < muVal R α :=
          ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hγ).trans_le hle
        rw [powerCap_first_cycles hR aa ep hγ hnt]
        exact mul_le_mul_right
          ((Ordinal.isSuccLimit_mul_right p Ordinal.isSuccLimit_omega0).add_one_lt hγ).le α
      · apply le_of_forall_lt
        intro x hx
        have hq := (Ordinal.lt_mul_iff_div_lt p.ne').1 hx
        have hnt : (ω : O) ^ (x / α) < muVal R α :=
          ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hq).trans_le hle
        have hlt : x < powerCap R α (x / α) := by
          rw [powerCap_first_cycles hR aa ep hq hnt]
          exact (Ordinal.lt_mul_iff_div_lt p.ne').2 (lt_add_one _)
        exact hlt.trans_le (Ordinal.le_iSup (fun g : Set.Iio (α * ω) => powerCap R α g.val) ⟨x / α, hq⟩)
    · intro hnt
      rw [pow_one] at hnt ⊢
      rw [hwall1]
      exact powerCap_cycle_limit_exact hR aa ep hnt
    · intro γ hγ hterm
      rw [pow_one] at hγ
      rw [hwall1]
      rcases hγ.lt_or_eq with hlt | rfl
      · have hlim0 := Ordinal.isSuccLimit_mul_right p Ordinal.isSuccLimit_omega0
        have hγ2 : γ + 2 < α * ω := by
          rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
          exact hlim0.add_one_lt (hlim0.add_one_lt hlt)
        exact (terminalCap_first_cycles hR aa ep hlt hterm).trans
          ((mul_lt_mul_iff_right₀ p).2 (hγ2.trans
            (lt_add_of_pos_right _ (by exact_mod_cast Nat.zero_lt_two : (0 : O) < 2))))
      · exact (terminalCap_cycle_limit_exact_bounds hR aa ep hterm).2
  | succ k ih =>
    obtain ⟨ih_lt, ih_cut, ih_eq, ih_term⟩ := ih
    let ζ := α * ω ^ (k + 1 : ℕ)
    let d := cycleWall α (k + 1)
    have hD : α ∣ d := cycleWall_dvd α (k + 1)
    have hW : Wall (rel1 α) d := cycleWall_isWall ep (k + 1)
    have hdp : 0 < d := cycleWall_pos p (k + 1)
    have hζ_eq : α * ω ^ (k + 2 : ℕ) = ζ * ω := by
      dsimp only [ζ]; rw [mul_assoc, ← pow_succ]
    have hζ_lim : Order.IsSuccLimit ζ := by
      have hL : Order.IsSuccLimit (ω ^ (k + 1 : ℕ)) := by
        rw [← Ordinal.opow_natCast]
        exact isSuccLimit_omega0_opow (by exact_mod_cast Nat.zero_lt_succ k : (0 : O) < (k + 1 : ℕ))
      exact Ordinal.isSuccLimit_mul_right p hL
    have hωζ : ω ≤ ζ := Ordinal.omega0_le_of_isSuccLimit hζ_lim
    have hζpos : 0 < ζ := Ordinal.omega0_pos.trans_le hωζ
    have hζω_lim : Order.IsSuccLimit (ζ * ω) := Ordinal.isSuccLimit_mul_right hζpos Ordinal.isSuccLimit_omega0
    have hdω : α * ω ≤ d := by
      have h1 : α * ω ≤ α * (α * ω ^ (k + 1 : ℕ)) := by
        apply mul_le_mul_right
        have hpow : (ω : O) ≤ ω ^ (k + 1 : ℕ) := by
          rw [← Ordinal.opow_natCast]
          simpa using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
            (by exact_mod_cast Nat.succ_pos k : (1 : O) ≤ ((k + 1 : ℕ) : O))
        exact hpow.trans (Ordinal.le_mul_right _ p)
      exact h1.trans (cycleLimit_eq ep k ▸ (cycleLimit_lt_cycleWall_succ p k).le)
    -- Inner induction on n : ℕ for multiples ζ * (n + 1) and d * (n + 1)
    have hmult : ∀ n : ℕ,
        ((ω : O) ^ (ζ * ((n + 1 : ℕ) : O)) < muVal R α →
          powerCap R α (ζ * ((n + 1 : ℕ) : O)) = d * ((n + 1 : ℕ) : O)) ∧
        (∀ γ < ζ * ((n + 1 : ℕ) : O), (ω : O) ^ γ < muVal R α →
          powerCap R α γ < d * ((n + 1 : ℕ) : O)) ∧
        (∀ γ ≤ ζ * ((n + 1 : ℕ) : O), (ω : O) ^ γ = muVal R α →
          terminalCap R α γ < d * ((n + 1 : ℕ) : O)) := by
      intro n
      induction n with
      | zero =>
        simpa using ⟨ih_eq, ih_lt, ih_term⟩
      | succ n ihn =>
        obtain ⟨ihn_eq, ihn_lt, ihn_term⟩ := ihn
        let m : O := ((n + 1 : ℕ) : O)
        have hm1 : ((n + 2 : ℕ) : O) = m + 1 := Nat.cast_succ (n + 1)
        have hDm : α ∣ d * m := dvd_mul_of_dvd_left hD m
        have hWm : Wall (rel1 α) (d * m) := relative_wall_nat_repeat p hD hW (n + 1)
        have hmpos : (1 : O) ≤ m := by
          dsimp only [m]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have hdm_lt : d * m < d * (m + 1) := (mul_lt_mul_iff_right₀ hdp).2 (lt_add_one m)
        have hcap_m : (ω : O) ^ (ζ * m) < muVal R α → powerCap R α (ζ * m) = d * m := ihn_eq
        refine ⟨?_, ?_, ?_⟩
        · intro hnt
          rw [hm1, mul_add_one] at hnt ⊢
          have hnt_m : (ω : O) ^ (ζ * m) < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
              (lt_add_of_pos_right _ hζpos)).trans hnt
          have hnt_ζ : (ω : O) ^ ζ < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans_lt hnt
          rw [(powerCap_periodic_shift hR aa ep hDm hWm (hcap_m hnt_m) ζ hωζ).2 hnt,
            ih_eq hnt_ζ, mul_add_one]
        · intro γ hγ hnt
          rw [hm1, mul_add_one] at hγ ⊢
          by_cases hγm : γ < ζ * m
          · exact (ihn_lt γ hγm hnt).trans (by rw [← mul_add_one]; exact hdm_lt)
          · have hle_m : ζ * m ≤ γ := le_of_not_gt hγm
            rcases hle_m.lt_or_eq with hgt | rfl
            · have hsub_lt : γ - ζ * m < ζ := (add_lt_add_iff_left (ζ * m)).1
                ((Ordinal.add_sub_cancel_of_le hle_m).trans_lt hγ)
              have hnt_m : (ω : O) ^ (ζ * m) < muVal R α :=
                ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hgt).trans hnt
              have hnt_sub : (ω : O) ^ (ζ * m + (γ - ζ * m)) < muVal R α := by
                rwa [Ordinal.add_sub_cancel_of_le hle_m]
              rw [← Ordinal.add_sub_cancel_of_le hle_m]
              by_cases hsubω : γ - ζ * m < ω
              · obtain ⟨j, hj⟩ := Ordinal.lt_omega0.1 hsubω
                rw [hj, powerCap_add_nat hR aa ep (hcap_m hnt_m) j (hj ▸ hnt_sub)]
                exact (add_lt_add_iff_left (d * m)).2
                  (((mul_lt_mul_iff_right₀ p).2 (Ordinal.natCast_lt_omega0 j)).trans_le hdω)
              · have hgeω : ω ≤ γ - ζ * m := le_of_not_gt hsubω
                have hnt_s : (ω : O) ^ (γ - ζ * m) < muVal R α :=
                  ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans_lt hnt_sub
                rw [(powerCap_periodic_shift hR aa ep hDm hWm (hcap_m hnt_m) _ hgeω).2 hnt_sub]
                exact (add_lt_add_iff_left (d * m)).2 (ih_lt _ hsub_lt hnt_s)
            · rw [hcap_m hnt]
              exact lt_add_of_pos_right _ hdp
        · intro γ hγ hterm
          rw [hm1, mul_add_one] at hγ ⊢
          by_cases hγm : γ ≤ ζ * m
          · exact (ihn_term γ hγm hterm).trans (by rw [← mul_add_one]; exact hdm_lt)
          · have hgt : ζ * m < γ := lt_of_not_ge hγm
            have hnt_m : (ω : O) ^ (ζ * m) < muVal R α :=
              ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hgt).trans_eq hterm
            have hsub_pos : 0 < γ - ζ * m := (add_lt_add_iff_left (ζ * m)).1
              (by rw [add_zero, Ordinal.add_sub_cancel_of_le hgt.le]; exact hgt)
            have hsub_le : γ - ζ * m ≤ ζ := (add_le_add_iff_left (ζ * m)).1
              ((Ordinal.add_sub_cancel_of_le hgt.le).trans_le hγ)
            have hterm_sub : (ω : O) ^ (ζ * m + (γ - ζ * m)) = muVal R α := by
              rwa [Ordinal.add_sub_cancel_of_le hgt.le]
            rcases hsub_le.lt_or_eq with hsub_lt | hsub_eq
            · have hζm_le : ζ ≤ ζ * m := by simpa using mul_le_mul_right hmpos ζ
              have hres := terminalCap_periodic_shift_lt hR aa ep hDm hWm (hcap_m hnt_m)
                hζm_le hD hdω ih_lt hsub_pos hsub_lt hterm_sub
              rwa [Ordinal.add_sub_cancel_of_le hgt.le] at hres
            · have hγ_eq : γ = ζ * m + ζ := by
                calc γ = ζ * m + (γ - ζ * m) := (Ordinal.add_sub_cancel_of_le hgt.le).symm
                  _ = ζ * m + ζ := by rw [hsub_eq]
              rw [hγ_eq]
              have hterm_ζ : (ω : O) ^ (ζ * m + ζ) = muVal R α := hγ_eq ▸ hterm
              have hc_eq := (powerCap_periodic_shift hR aa ep hDm hWm (hcap_m hnt_m) ζ hωζ).1
                hζ_lim hterm_ζ.le
              have hle_ζ : (ω : O) ^ ζ ≤ muVal R α :=
                ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_add_self).trans hterm_ζ.le
              have hcut_ζ : limitPowerCut R α ζ = cycleLimit α k := ih_cut hle_ζ
              obtain ⟨_, hLh_k, _⟩ := cycleLimit_exact_lh ep k
              have hlim_z : Order.IsSuccLimit (ζ * m + ζ) :=
                isSuccLimit_add_of_right (ζ * m) hζ_lim
              obtain ⟨e', hU', _, _, hhi'⟩ :=
                terminal_finite_tail_cut_bounds hR aa ep hlim_z 0 (by simpa using hterm_ζ)
              simp only [Nat.cast_zero, add_zero, zero_add, mul_one] at hhi'
              rw [hc_eq, hcut_ζ] at hU'
              have hLh_shift := relative_grid_restart_lh p hDm hWm hLh_k
              have he'_eq : e' = d * m + (cycleLimit α k + α + ((k + 1 : ℕ) : O)) :=
                (hLh_shift.2 hU'.1).antisymm (hU'.2 hLh_shift.1)
              rw [he'_eq, add_assoc, add_assoc, ai.2 _ (natCast_lt_eps ep (k + 1))] at hhi'
              exact hhi'
    -- Now assemble the limit ζ * ω = α * ω ^ (k + 2)
    have hcut : (ω : O) ^ (ζ * ω) ≤ muVal R α →
        limitPowerCut R α (ζ * ω) = cycleLimit α (k + 1) := by
      intro hle
      change limitPowerCut R α (ζ * ω) = d * ω
      rw [limitPowerCut_eq_iSup]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun ⟨γ, hγ⟩ => ?_
        have hq := (Ordinal.lt_mul_iff_div_lt hζpos.ne').1 hγ
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
        have hγn : γ < ζ * ((n + 1 : ℕ) : O) :=
          (Ordinal.lt_mul_iff_div_lt hζpos.ne').2
            (((lt_add_one _).trans_eq hn).trans (by exact_mod_cast Nat.lt_succ_self n))
        have hnt : (ω : O) ^ γ < muVal R α :=
          ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hγ).trans_le hle
        exact ((hmult n).2.1 γ hγn hnt).le.trans
          (mul_le_mul_right (Ordinal.natCast_lt_omega0 (n + 1)).le d)
      · rw [← Ordinal.iSup_mul_natCast d]
        refine Ordinal.iSup_le fun n => ?_
        cases n with
        | zero => simp
        | succ n =>
          have hlt_n : ζ * ((n + 1 : ℕ) : O) < ζ * ω :=
            (mul_lt_mul_iff_right₀ hζpos).2 (Ordinal.natCast_lt_omega0 (n + 1))
          have hnt_n : (ω : O) ^ (ζ * ((n + 1 : ℕ) : O)) < muVal R α :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hlt_n).trans_le hle
          rw [← (hmult n).1 hnt_n]
          exact Ordinal.le_iSup (fun g : Set.Iio (ζ * ω) => powerCap R α g.val)
            ⟨ζ * ((n + 1 : ℕ) : O), hlt_n⟩
    refine ⟨?_, fun hle => by rw [hζ_eq] at hle ⊢; exact hcut hle, ?_, ?_⟩
    · intro γ hγ hnt
      rw [hζ_eq] at hγ
      have hq := (Ordinal.lt_mul_iff_div_lt hζpos.ne').1 hγ
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
      have hγn : γ < ζ * ((n + 1 : ℕ) : O) :=
        (Ordinal.lt_mul_iff_div_lt hζpos.ne').2
          (((lt_add_one _).trans_eq hn).trans (by exact_mod_cast Nat.lt_succ_self n))
      have h1 := (hmult n).2.1 γ hγn hnt
      have h2 : d * ((n + 1 : ℕ) : O) < cycleLimit α (k + 1) :=
        (mul_lt_mul_iff_right₀ hdp).2 (Ordinal.natCast_lt_omega0 (n + 1))
      exact (h1.trans h2).trans (cycleLimit_lt_cycleWall_succ p (k + 1))
    · intro hnt
      rw [hζ_eq] at hnt ⊢
      have hc := hcut hnt.le
      obtain ⟨hM, hLh, _⟩ := cycleLimit_exact_lh ep (k + 1)
      have hroot : relRoot α (cycleLimit α (k + 1)) = cycleLimit α (k + 1) :=
        le_antisymm (rel1_le (relRoot_reaches _ _))
          (not_lt.mp fun h => hM _ h (relRoot_reaches _ _))
      obtain ⟨e, _, hU, _, _, hN⟩ := native_power_limit_cap hR aa ep hζω_lim hnt
      rw [hc, hroot] at hU
      have he_eq : e = cycleLimit α (k + 1) + α + ((k + 2 : ℕ) : O) :=
        (hLh.2 hU.1).antisymm (hU.2 hLh.1)
      have hno : ¬ ∃ j : O, e = α * (j + 1) := by
        rintro ⟨j, hj⟩
        have hDLa : α ∣ cycleLimit α (k + 1) + α :=
          dvd_add (cycleLimit_dvd α (k + 1)) (dvd_refl α)
        obtain ⟨q, hq⟩ := hDLa
        have h1 : α * q < e := by
          rw [he_eq, ← hq]
          exact lt_add_of_pos_right _ (by exact_mod_cast Nat.zero_lt_succ (k + 1))
        have h2 : e < α * q + α := by
          rw [he_eq, ← hq]
          exact (add_lt_add_iff_left _).2 (natCast_lt_eps ep (k + 2))
        exact no_grid_between_successive p h1 h2 (hj ▸ dvd_mul_right α (j + 1))
      rw [hN hno, he_eq, add_assoc, ai.2 _ (natCast_lt_eps ep (k + 2))]
      rfl
    · intro γ hγ hterm
      rw [hζ_eq] at hγ
      rcases hγ.lt_or_eq with hlt | rfl
      · have hq := (Ordinal.lt_mul_iff_div_lt hζpos.ne').1 hlt
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
        have hγn : γ < ζ * ((n + 1 : ℕ) : O) :=
          (Ordinal.lt_mul_iff_div_lt hζpos.ne').2
            (((lt_add_one _).trans_eq hn).trans (by exact_mod_cast Nat.lt_succ_self n))
        have h1 := (hmult n).2.2 γ hγn.le hterm
        have h2 : d * ((n + 1 : ℕ) : O) < cycleLimit α (k + 1) :=
          (mul_lt_mul_iff_right₀ hdp).2 (Ordinal.natCast_lt_omega0 (n + 1))
        exact (h1.trans h2).trans (cycleLimit_lt_cycleWall_succ p (k + 1))
      · have hc := hcut hterm.le
        obtain ⟨_, hLh, _⟩ := cycleLimit_exact_lh ep (k + 1)
        obtain ⟨e, hU, _, _, hhi⟩ :=
          terminal_finite_tail_cut_bounds hR aa ep hζω_lim 0 (by simpa using hterm)
        simp only [Nat.cast_zero, add_zero, zero_add, mul_one] at hhi
        rw [hc] at hU
        have he_eq : e = cycleLimit α (k + 1) + α + ((k + 2 : ℕ) : O) :=
          (hLh.2 hU.1).antisymm (hU.2 hLh.1)
        rw [he_eq, add_assoc, ai.2 _ (natCast_lt_eps ep (k + 2))] at hhi
        exact hhi

theorem powerCap_cycleN {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) (k : ℕ)
    (hnt : (ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α) :
    powerCap R α (α * ω ^ (k + 1 : ℕ)) = cycleWall α (k + 1) :=
  (cycleN_caps_induction hR aa ep k).2.2.1 hnt

theorem terminalCap_cycleN {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ : O} (aa : α < A) (ep : (ω : O) ^ α = α) (k : ℕ)
    (hγ : γ ≤ α * ω ^ (k + 1 : ℕ)) (hterm : (ω : O) ^ γ = muVal R α) :
    terminalCap R α γ < cycleWall α (k + 1) :=
  (cycleN_caps_induction hR aa ep k).2.2.2 γ hγ hterm

private lemma mul_omega_pow_omega_eq_iSup (α : O) (p : 0 < α) :
    α * ω ^ ω = ⨆ k : ℕ, α * (ω : O) ^ (k + 1 : ℕ) := by
  have hω : (ω : O) = ⨆ k : ℕ, ((k + 1 : ℕ) : O) := by
    apply le_antisymm
    · rw [← Ordinal.iSup_natCast]
      refine Ordinal.iSup_le fun n => ?_
      exact (Ordinal.le_iSup (fun k : ℕ => ((k + 1 : ℕ) : O)) n).trans'
        (by exact_mod_cast Nat.le_succ n)
    · exact Ordinal.iSup_le fun k => (Ordinal.natCast_lt_omega0 (k + 1)).le
  have h1 : (ω : O) ^ ω = ⨆ k : ℕ, (ω : O) ^ (k + 1 : ℕ) := by
    refine le_antisymm ?_ ?_
    · conv_lhs => arg 2; rw [hω]
      rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
      exact Ordinal.iSup_le fun k => by
        rw [Ordinal.opow_natCast]
        exact Ordinal.le_iSup (fun m : ℕ => (ω : O) ^ (m + 1 : ℕ)) k
    · refine Ordinal.iSup_le fun k => ?_
      rw [← Ordinal.opow_natCast]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
        (Ordinal.natCast_lt_omega0 (k + 1)).le
  rw [h1, (Ordinal.isNormal_mul_right p).map_iSup Ordinal.bddAbove_of_small]

/-- Uniform terminal-cap bound across the entire polynomial cycle tower `< α * ω ^ ω`. -/
theorem terminalCap_lt_poly_cycles {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (hγ : γ < α * ω ^ ω) (hterm : (ω : O) ^ γ = muVal R α) :
    terminalCap R α γ < α * (α * ω ^ ω) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  rw [mul_omega_pow_omega_eq_iSup α p] at hγ
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hγ
  have h1 : terminalCap R α γ < cycleWall α (k + 1) :=
    terminalCap_cycleN hR aa ep k hk.le hterm
  have h2 : cycleWall α (k + 1) < cycleLimit α (k + 1) := cycleWall_lt_cycleLimit p (k + 1)
  have h3 : cycleLimit α (k + 1) < α * (α * ω ^ ω) := by
    rw [cycleLimit_eq ep (k + 1)]
    apply (mul_lt_mul_iff_right₀ p).2
    apply (mul_lt_mul_iff_right₀ p).2
    rw [← Ordinal.opow_natCast]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 (k + 2))
  exact (h1.trans h2).trans h3

/-! ### 4. Grid-Chain Lower Bound, `FirstChartBeyondPolyCycles`, and Unconditional `Stops` -/

/-- Any `(n + 2)`-point `rel2 α` grid chain at `α` forces `ω ^ (α * ω ^ (k + 1)) < muVal R α`
for every `k : ℕ`. -/
theorem native_long_grid_chain_requires_beyond_cycleN {R : Rows}
    (hR : presents (· ≤ 2) false R) {α ξ : O} {n : ℕ}
    (aa : α < A) (ep : (ω : O) ^ α = α) (dom : ξ ≤ muVal R α)
    (g : Fin (n + 2) → O) (S : StrictMono g)
    (B : ∀ i, nuVal R α ξ + kappaVal R α * g i ≤ lh2 R (nuVal R α ξ))
    (r : ∀ i j, i ≤ j → rel2 α (α * g i) (α * g j)) (k : ℕ) :
    (ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α := by
  by_contra! hle
  let i : Fin (n + 2) := ⟨0, by omega⟩
  let j : Fin (n + 2) := ⟨1, by omega⟩
  have ij : i < j := by change (0 : ℕ) < 1; decide
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let kap := kappaVal R α
  have hsmall : g j ≤ α * ω ^ (k + 1 : ℕ) + 1 := by
    rcases dom.lt_or_eq with nt | et
    · rcases eq_zero_or_pos ξ with rfl | pos
      · have L := lh2_nuVal_zero hR a1 aa ai
        have J := B j
        rw [nuVal_zero hR a1 aa ai] at J L
        rw [L] at J
        have jz : g j = 0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ kp).1
          ((add_le_add_iff_left (kappaVal R α)).1 (by rw [mul_zero, add_zero]; exact J)))
        rw [jz]; exact zero_le
      · obtain ⟨η, q, hE⟩ := exact_last_power pos
        have hη_le : (ω : O) ^ η ≤ ξ := by
          rw [hE]
          calc (ω : O) ^ η = (ω : O) ^ η * 1 := (mul_one _).symm
            _ ≤ (ω : O) ^ η * (q + 1) :=
              mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one q))) _
        have hη_nt : (ω : O) ^ η < muVal R α := hη_le.trans_lt nt
        have hη_lt : η < α * ω ^ (k + 1 : ℕ) :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.1
            (hη_nt.trans_le hle)
        have hcap_lt : powerCap R α η < cycleWall α (k + 1) :=
          (cycleN_caps_induction hR aa ep k).1 η hη_lt hη_nt
        rw [cycleWall_succ_eq ep k] at hcap_lt
        have hwid_lt : powerWidthIdx R α η < α * ω ^ (k + 1 : ℕ) + 2 :=
          (mul_lt_mul_iff_right₀ p).1 hcap_lt
        have hnuW : nuWidth R α ξ = kap * powerWidthIdx R α η := by
          have hxx : ξ = (ω : O) ^ η * q + (ω : O) ^ η := hE.trans (mul_add_one _ _)
          rw [hxx, nuWidth_shift hR aa ep (Ordinal.opow_pos _ Ordinal.omega0_pos) (hxx ▸ nt),
            ← powerWidthIdx_mul hR aa ep hη_nt]
        have hK := nuWidth_endpoint hR aa ep nt
        rw [hnuW, nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt] at hK
        have hlt_lh : lh2 R v < v + kap * powerWidthIdx R α η := by
          change lh2 R (nuVal R α ξ) < nuVal R α ξ + kap * powerWidthIdx R α η
          rw [hK]
          exact lt_add_of_pos_right _ kp
        have hgj_lt : g j < α * ω ^ (k + 1 : ℕ) + 2 :=
          (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
            (((B j).trans_lt hlt_lh).trans ((add_lt_add_iff_left v).2
              ((mul_lt_mul_iff_right₀ kp).2 hwid_lt))))
        exact Order.le_of_lt_succ
          (by simpa only [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using hgj_lt)
    · obtain ⟨η, _, hη⟩ := muVal_exists_opow hR aa ep
      have hη_le : η ≤ α * ω ^ (k + 1 : ℕ) :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_iff_le.1
          (hη.symm.trans_le hle)
      have htc : terminalCap R α η < cycleWall α (k + 1) :=
        terminalCap_cycleN hR aa ep k hη_le hη.symm
      have hTJ : lowerChart R α v (lhVal α) < α * (α * ω ^ (k + 1 : ℕ) + 2) := by
        change lowerChart R α (nuVal R α ξ) (lhVal α) < _
        rw [et, hη, ← cycleWall_succ_eq ep k]
        exact htc
      have hV := (nuVal_mem_nuSet hR a1 aa ai dom).1.2
      have hL : lhVal α < liftChart R α v (α * (α * ω ^ (k + 1 : ℕ) + 2)) := by
        by_contra! u
        exact hTJ.not_ge ((chart_adjunction hR aa ep hV).1 u)
      have hE : liftChart R α v (α * (α * ω ^ (k + 1 : ℕ) + 2)) =
          v + kap * (α * ω ^ (k + 1 : ℕ) + 2) := by
        rw [← add_zero (α * (α * ω ^ (k + 1 : ℕ) + 2)), lift_mul_add p, kappaVal_zero hR, add_zero]
      rw [hE] at hL
      have hU := (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
      have hgj_lt : g j < α * ω ^ (k + 1 : ℕ) + 2 :=
        (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
          ((B j).trans_lt (hU.trans_lt hL)))
      exact Order.le_of_lt_succ
        (by simpa only [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using hgj_lt)
  have hxt := (mul_lt_mul_iff_right₀ p).2 (S ij)
  have hR2 := r i j ij.le
  rcases hsmall.lt_or_eq with hlt | heq
  · have hL : α * g j ≤ cycleLimit α k := by
      rw [cycleLimit_eq ep k]
      exact (mul_le_mul_iff_right₀ p).2 (Order.le_of_lt_succ hlt)
    exact no_relative_rowTwo_cycleN ep k hxt hL hR2
  · rw [heq] at hxt hR2
    exact no_proper_rel2_into_succ_multiple p hxt hR2

/-- Any `(n + 2)`-point `rel2 α` grid chain at `α` forces `ω ^ (α * ω ^ ω) ≤ muVal R α`. -/
theorem native_long_grid_chain_requires_poly_cycles {R : Rows}
    (hR : presents (· ≤ 2) false R) {α ξ : O} {n : ℕ}
    (aa : α < A) (ep : (ω : O) ^ α = α) (dom : ξ ≤ muVal R α)
    (g : Fin (n + 2) → O) (S : StrictMono g)
    (B : ∀ i, nuVal R α ξ + kappaVal R α * g i ≤ lh2 R (nuVal R α ξ))
    (r : ∀ i j, i ≤ j → rel2 α (α * g i) (α * g j)) :
    (ω : O) ^ (α * ω ^ ω) ≤ muVal R α := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  rw [mul_omega_pow_omega_eq_iSup α p,
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun k =>
    (native_long_grid_chain_requires_beyond_cycleN hR aa ep dom g S B r k).le

/-- The least epsilon ordinal `< A` whose chart height exceeds the `k`-th cycle level
`ω ^ (α * ω ^ (k + 1))`. At `k = 0`, this is `FirstChartBeyondCycle R`. -/
noncomputable def FirstChartBeyondCycleN (R : Rows) (k : ℕ) : O :=
  sInf {α : O | α < A ∧ (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α}

/-- The least epsilon ordinal `< A` whose chart height reaches or exceeds the polynomial
cycle tower limit `ω ^ (α * ω ^ ω)`. -/
noncomputable def FirstChartBeyondPolyCycles (R : Rows) : O :=
  sInf {α : O | α < A ∧ (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ ω) ≤ muVal R α}

theorem firstChartBeyondCycleN_zero_eq (R : Rows) :
    FirstChartBeyondCycleN R 0 = FirstChartBeyondCycle R := by
  simp only [FirstChartBeyondCycleN, FirstChartBeyondCycle, Nat.zero_add, pow_one]

theorem firstChartBeyondPolyCycles_spec {R : Rows} (hR : presents (· ≤ 2) false R) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ ω) ≤ muVal R α}
      (FirstChartBeyondPolyCycles R) := by
  have H := gridChain_of_chainValue_lt hR (n := 1) (L := coreBound)
    (RnKappaIndex.canonical_lt_coreBound (RnChainVeblenCube.chainCanon (N := 3) (by decide)))
  obtain ⟨α, aa, ep, ξ, dom, g, S, B, r⟩ := H
  let X := {α : O | α < A ∧ (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ ω) ≤ muVal R α}
  have hm : X.Nonempty := ⟨α, aa, ep,
    native_long_grid_chain_requires_poly_cycles hR aa ep dom g S (fun i => (B i).2.1) r⟩
  exact ⟨csInf_mem hm, fun _ h => csInf_le' h⟩

theorem firstChartBeyondCycleN_spec {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α}
      (FirstChartBeyondCycleN R k) := by
  have hP := firstChartBeyondPolyCycles_spec hR
  let α := FirstChartBeyondPolyCycles R
  obtain ⟨aa, ep, hhigh⟩ := hP.1
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have hlt : (ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α := by
    have hpow : α * (ω : O) ^ (k + 1 : ℕ) < α * ω ^ ω := by
      apply (mul_lt_mul_iff_right₀ p).2
      rw [← Ordinal.opow_natCast]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 (k + 1))
    exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hpow).trans_le hhigh
  let X := {α : O | α < A ∧ (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ (k + 1 : ℕ)) < muVal R α}
  have hm : X.Nonempty := ⟨α, aa, ep, hlt⟩
  exact ⟨csInf_mem hm, fun _ h => csInf_le' h⟩

theorem firstChartBeyondCycleN_mono {R : Rows} (hR : presents (· ≤ 2) false R) :
    Monotone (FirstChartBeyondCycleN R) := by
  intro k m hkm
  have hPm := firstChartBeyondCycleN_spec hR m
  obtain ⟨ha, ep, hhigh⟩ := hPm.1
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have hle : (ω : O) ^ (FirstChartBeyondCycleN R m * (ω : O) ^ (k + 1 : ℕ)) ≤
      (ω : O) ^ (FirstChartBeyondCycleN R m * (ω : O) ^ (m + 1 : ℕ)) := by
    apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
    apply mul_le_mul_right
    rw [← Ordinal.opow_natCast, ← Ordinal.opow_natCast]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (by exact_mod_cast Nat.succ_le_succ hkm)
  exact (firstChartBeyondCycleN_spec hR k).2 ⟨ha, ep, hle.trans_lt hhigh⟩

theorem firstChartBeyondCycleN_le_polyCycles {R : Rows} (hR : presents (· ≤ 2) false R) (k : ℕ) :
    FirstChartBeyondCycleN R k ≤ FirstChartBeyondPolyCycles R := by
  have hP := firstChartBeyondPolyCycles_spec hR
  obtain ⟨ha, ep, hhigh⟩ := hP.1
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have hlt : (ω : O) ^ (FirstChartBeyondPolyCycles R * (ω : O) ^ (k + 1 : ℕ)) <
      muVal R (FirstChartBeyondPolyCycles R) := by
    have hpow : FirstChartBeyondPolyCycles R * (ω : O) ^ (k + 1 : ℕ) <
        FirstChartBeyondPolyCycles R * ω ^ ω := by
      apply (mul_lt_mul_iff_right₀ p).2
      rw [← Ordinal.opow_natCast]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 (k + 1))
    exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hpow).trans_le hhigh
  exact (firstChartBeyondCycleN_spec hR k).2 ⟨ha, ep, hlt⟩

theorem firstChartBeyondCycle_le_firstChartBeyondPolyCycles {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    FirstChartBeyondCycle R ≤ FirstChartBeyondPolyCycles R := by
  rw [← firstChartBeyondCycleN_zero_eq R]
  exact firstChartBeyondCycleN_le_polyCycles hR 0

/-- **Unconditional native `κ`-fixity, `Min1`, `OpenWall`, `Stops`, and `≤ coreBound`
for EVERY epsilon ordinal `β ≤ FirstChartBeyondPolyCycles R`.** -/
theorem native_stops_through_firstChartBeyondPolyCycles {R : Rows}
    (hR : presents (· ≤ 2) false R) {β : O}
    (ep : (ω : O) ^ β = β) (hβ : β ≤ FirstChartBeyondPolyCycles R) :
    kappaVal R β = β ∧ Min1 (R 1) β ∧ OpenWall R β ∧
      RoadmapHeight.Stops R β ∧ β ≤ coreBound := by
  have hP := firstChartBeyondPolyCycles_spec hR
  have ba : β < A := hβ.trans_lt hP.1.1
  have b1 := (admissible_epsilon ep).1
  have bp := zero_lt_one.trans b1
  have bl : Order.IsSuccLimit β := ep ▸ isSuccLimit_omega0_opow bp
  have addClosed : IsPrincipal (· + ·) β := ep ▸ isPrincipal_add_omega0_opow β
  have mulClosed : IsPrincipal (· * ·) β := by
    have U : (ω : O) ^ ((ω : O) ^ β) = β := by rw [ep, ep]
    exact U ▸ Ordinal.isPrincipal_mul_omega0_opow_opow β
  have wb : ω < β := by
    have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono b1
    rwa [Ordinal.opow_one, ep] at h
  have op (x : O) (h : x < β) : (ω : O) ^ x < β :=
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h).trans_eq ep
  have ww_lt : (ω : O) ^ ω < β := op ω wb
  have hkap : kappaVal R β = β := (RnAnswerCoreReduction.kappaVal_eq_self_iff hR bl ba).2 (by
    intro s hs
    let M := s * (s * ω ^ ω)
    have hMb : M < β := mulClosed hs (mulClosed hs ww_lt)
    have hcaps (α : O) (has : α ≤ s) (hE : (ω : O) ^ α = α) (η : O)
        (hT : (ω : O) ^ η = muVal R α) : terminalCap R α η < M := by
      have hax : α < A := has.trans_lt (hs.trans ba)
      have hα_lt : α < FirstChartBeyondPolyCycles R := (has.trans_lt hs).trans_le hβ
      have hbound : muVal R α < (ω : O) ^ (α * ω ^ ω) :=
        lt_of_not_ge fun hge => hα_lt.not_ge (hP.2 ⟨hax, hE, hge⟩)
      have hη_lt : η < α * ω ^ ω :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.1
          (hT.trans_lt hbound)
      have hC : terminalCap R α η < α * (α * ω ^ ω) :=
        terminalCap_lt_poly_cycles hR hax hE hη_lt hT
      exact hC.trans_le (mul_le_mul' has (mul_le_mul_left has (ω ^ ω)))
    have hH := initial_terminal_caps_envelope hR (hs.trans ba) hcaps s le_rfl
    exact hH.trans (op _ (op _ (addClosed (addClosed (op _ (addClosed hMb b1)) hs) b1))))
  have hmin : Min1 (R 1) β := hkap ▸ (kappaVal_spec hR ba).1
  have hopen : OpenWall R β := (min1_iff_openWall hR β).1 hmin
  have hstops : RoadmapHeight.Stops R β := stops_of_min1_of_isSuccLimit hR bl hmin
  have hle_core : β ≤ coreBound := RoadmapHeight.stops_upper hR β hstops
  exact ⟨hkap, hmin, hopen, hstops, hle_core⟩

/-- Headline corollary at `β = FirstChartBeyondPolyCycles R`. -/
theorem firstChartBeyondPolyCycles_is_native_wall {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    let β := FirstChartBeyondPolyCycles R
    kappaVal R β = β ∧ Min1 (R 1) β ∧ OpenWall R β ∧
      RoadmapHeight.Stops R β ∧ β ≤ coreBound :=
  native_stops_through_firstChartBeyondPolyCycles hR
    (firstChartBeyondPolyCycles_spec hR).1.2.1 le_rfl

/-- **Initial crossing barrier through `ω ^ (α * ω ^ ω)`:**
any `s < A` with `A ≤ lhVal s` must already contain an epsilon ordinal `α ≤ s` with
`ω ^ (α * ω ^ ω) ≤ muVal R α`. -/
theorem crossing_requires_poly_cycles {R : Rows} (hR : presents (· ≤ 2) false R)
    {s : O} (hs : s < A) (hbad : A ≤ lhVal s) :
    ∃ α ≤ s, (ω : O) ^ α = α ∧ (ω : O) ^ (α * ω ^ ω) ≤ muVal R α := by
  by_contra h
  push Not at h
  let M := s * (s * ω ^ ω)
  have hwwA : (ω : O) ^ ω < A := opow_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two
  have hMA : M < A := canonicalAnswer_two_mul_lt hs (canonicalAnswer_two_mul_lt hs hwwA)
  have hcaps (α : O) (has : α ≤ s) (hE : (ω : O) ^ α = α) (η : O)
      (hT : (ω : O) ^ η = muVal R α) : terminalCap R α η < M := by
    have hax : α < A := has.trans_lt hs
    have hη_lt : η < α * ω ^ ω :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.1
        (hT.trans_lt (h α has hE))
    exact (terminalCap_lt_poly_cycles hR hax hE hη_lt hT).trans_le
      (mul_le_mul' has (mul_le_mul_left has (ω ^ ω)))
  have hE := initial_terminal_caps_envelope hR hs hcaps s le_rfl
  have honeA : (1 : O) < A := by simpa using nat_lt_canonicalAnswer_two 1
  have hB := opow_lt_canonicalAnswer_two (DotAnswerCoreWall.answer_add_closed hMA honeA)
  have hL := opow_lt_canonicalAnswer_two (opow_lt_canonicalAnswer_two
    (DotAnswerCoreWall.answer_add_closed (DotAnswerCoreWall.answer_add_closed hB hs) honeA))
  exact hbad.not_gt (hE.trans hL)

end LogicUnity.CrossRepo.HeightStopsBeyondCycle

#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.no_proper_rel1_from_succ_multiple
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.wall_succ_grid_of_wall_in_cell
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.cycleWall_isWall
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.cycleLimit_exact_lh
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.no_relative_rowTwo_cycleN
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.no_relative_rowTwo_poly_cycles
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.powerCap_periodic_shift
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.cycleN_caps_induction
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.powerCap_cycleN
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.terminalCap_cycleN
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.terminalCap_lt_poly_cycles
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.native_long_grid_chain_requires_beyond_cycleN
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.native_long_grid_chain_requires_poly_cycles
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.firstChartBeyondPolyCycles_spec
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.firstChartBeyondCycleN_spec
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.firstChartBeyondCycleN_mono
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.firstChartBeyondCycle_le_firstChartBeyondPolyCycles
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.native_stops_through_firstChartBeyondPolyCycles
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.firstChartBeyondPolyCycles_is_native_wall
#print axioms LogicUnity.CrossRepo.HeightStopsBeyondCycle.crossing_requires_poly_cycles


