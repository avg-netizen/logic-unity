import LogicUnity.CrossRepo.RelativeWallWitnessWindow
import LogicUnity.CrossRepo.HeightStopsEpsilonBoundary
import LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu
import LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): General `RelStops` Structure, Unconditional `relKappa` Fixity and
`RelStops` Classification Through the Third Epsilon Number, and Pure-vs-Relative Separation

Target: `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority).

Advances `HeightStopsEpsilonBoundary` §4 (`RelStops`) from below the first epsilon `d = nextEps ρ`
to arbitrary bounded-exception prefixes and unconditionally through the **third** epsilon number `t`
above any additively indecomposable base `ρ`, using `RelativeWallWitnessWindow.thirdEps_window`
(`A-R1590`, commit `c4f4d27`).

Main results (all sorry-free, zero `native_decide`, standard axioms `[propext, Classical.choice,
Quot.sound]` only):

1. **General `RelStops ρ` Structural Algebra (arbitrary `AddIndec ρ`):**
   - `relStops_zero`, `not_relStops_succ`, `isSuccLimit_of_relStops_pos`, `min1_of_relStops`.
   - `relStops_add_iff_of_dvd_wall`: for any `ρ ∣ d` with `Wall (rel1 ρ) d` and `0 < x`,
     `RelStops ρ (d + x) ↔ RelStops ρ x`.
   - `relStops_relKappa_of_isSuccLimit` and `not_relStops_in_rel_component_gap`.
   - `relStops_pos_lt_relKappa_iff_omega_mul`: exact `(0, ξ)` parameterization of positive
     `RelStops ρ` points below `relKappa ρ ξ` whenever `∀ η < ξ, BoundedExceptions ρ η`.
   - `short_of_boundedExceptions_of_ne_fixed`: for any non-exceptional `i` (`ρ * ω^i ≠ i`) with
     `BoundedExceptions ρ i`, `relLh ρ (relKappa ρ i) = relKappa ρ i ∨ relLh ρ (relKappa ρ i) <
     relKappa ρ i + relKappa ρ i`.

2. **Unconditional Third-Epsilon `relKappa` Fixity and `RelStops` Classification (`ρ < d < e < t`):**
   - `bounds_below_thirdEps`, `scale_lt_thirdEps`, `walls_lt_thirdEps`: with
     `B := e * (ω + 1) + d * (ω + 1) + 1 < t`, every `i < t` satisfies
     `relKappa ρ i ≤ B * ω ^ i` and `relLh ρ (relKappa ρ i) < B * ω ^ (i + 1) < t`.
   - `kappa_at_thirdEps`: `HasRelKappa ρ t ∧ relKappa ρ t = t` unconditionally.
   - `relStops_through_thirdEps`: unconditionally, `d, e, t` all satisfy `relKappa` fixity,
     `Min1 (rel1 ρ)`, and `RelStops ρ`; every `0 < L < t` satisfies
     `RelStops ρ L ↔ ∃! η, 0 < η ∧ ω * η < t ∧ relKappa ρ (ω * η) = L`; both component gaps
     `(d, d * (ω + 1)]` and `(e, relLh ρ e]` fail `RelStops ρ` and `Min1 (rel1 ρ)`; and explicit
     `RelStops ρ` witnesses `relKappa ρ (d + ω)`, `relKappa ρ (e + ω)`, `relKappa ρ (e * ω)` lie
     strictly inside `(d, e)` and `(e, t)`.

3. **Pure-vs-Relative `Stops` Comparison Through the Third Epsilon Above `α₁` and All
   `nativeChainIndex (n + 1)`:**
   - `alpha1_three_eps_relStops_vs_pure`: at `α₁ = nativeChainIndex 1` with `E₁ < E₂ < E₃ < A`,
     all three epsilons satisfy `relKappa α₁` fixity and `RelStops α₁`, contrasting with pure `R`
     (`¬ Stops R E₁`, `Stops R E₂ ↔ kappaVal R E₂ = E₂`, and exact power law for `kappaVal R E₂`).
   - `nativeChainIndex_three_eps_relStops_vs_pure`: all-level `n : ℕ` version at
     `α = nativeChainIndex (n + 1)`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightRelStopsThirdEps

open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel1 rel2 rel1_le rel2_le_rel1 rel1_refl
  rel1_between rel1_laws admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A
  iSup_nativeChainIndex terminal_data_for_native_chain relative_grid_restart)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 Wall IsLh BoundedReach)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
open LogicUnity.CrossRepo.RelativeBelowEpsilon (NextEps nextEps_le eps_isSuccLimit
  eps_add_lt eps_mul_lt eps_opow_lt relKappa_nextEps)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)
open LogicUnity.CrossRepo.DotRelativeWitnessedRecurrence (RecData)
open LogicUnity.CrossRepo.DotRelativeTripleWall (first_relative_component_wall)
open LogicUnity.CrossRepo.DotRelativeSecondEpsilon (fixed_index_is_later_epsilon)
open LogicUnity.CrossRepo.DotRelativeSecondEpsilonTriple (kappa_at_secondEps)
open LogicUnity.CrossRepo.DotSecondEpsilonTailBound (secondEps_row_one_bound_sharp_tail)
open LogicUnity.CrossRepo.RelativeWallWitness (BoundedExceptions recData_of_bounded
  boundedExceptions_thirdEps thirdEps_window)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (TerminalCapClosed nextEps)
open LogicUnity.CrossRepo.HeightStopsEpsilonBoundary (RelStops not_stops_alpha1Plus
  nextEps_nativeChainIndex_cofinal_non_fixed)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nextEps_spec nativeChainIndex_one_isLeast_mu)
open LogicUnity.CrossRepo.HeightStopsAlpha1PlusMu (exact_kappa_and_stops_alpha1Plus2
  kappaVal_alpha1Plus2_eq_self_iff_log_zero)
open LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus (exact_kappa_and_stops_alpha1Plus)

/-! ### Section 1: General `RelStops ρ` Structural Algebra -/

section GeneralRelStops

/-- `0` vacuously satisfies `RelStops ρ 0`. -/
theorem relStops_zero (ρ : O) : RelStops ρ 0 :=
  fun _ hx => (not_lt_zero hx).elim

/-- No successor ordinal satisfies `RelStops ρ`. -/
theorem not_relStops_succ (ρ y : O) : ¬ RelStops ρ (y + 1) := by
  intro hS
  obtain ⟨z, hyz, hzy, _⟩ := hS y (lt_add_one y)
  exact (Order.add_one_le_of_lt hyz).not_gt hzy

/-- Every positive `RelStops ρ` ordinal is a limit ordinal. -/
theorem isSuccLimit_of_relStops_pos {ρ L : O} (hpos : 0 < L) (hS : RelStops ρ L) :
    Order.IsSuccLimit L := by
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
  intro y hy
  by_contra hnot
  have hL : y + 1 = L := le_antisymm (Order.add_one_le_of_lt hy.lt)
    (by
      by_contra hlt
      exact hnot (hy.2 (lt_add_one y) (lt_of_not_ge hlt)))
  exact not_relStops_succ ρ y (hL ▸ hS)

/-- Every `RelStops ρ` ordinal is `rel1 ρ`-minimal. -/
theorem min1_of_relStops {ρ L : O} (hS : RelStops ρ L) : Min1 (rel1 ρ) L := by
  intro x hx hreach
  obtain ⟨y, hxy, hyL, hnr⟩ := hS x hx
  exact hnr (rel1_between hxy.le hyL.le hreach)

/-- **Divisible-wall shift invariance of `RelStops ρ`:**
for any `0 < ρ`, `ρ ∣ d`, `Wall (rel1 ρ) d`, and `0 < x`,
`RelStops ρ (d + x) ↔ RelStops ρ x`. -/
theorem relStops_add_iff_of_dvd_wall {ρ d x : O} (hρ : 0 < ρ) (hD : ρ ∣ d)
    (hW : Wall (rel1 ρ) d) (hx : 0 < x) :
    RelStops ρ (d + x) ↔ RelStops ρ x := by
  have hR := relative_grid_restart hρ hD hW
  constructor
  · intro hS u hu
    obtain ⟨y, huy, hydx, hnr⟩ := hS (d + u) ((add_lt_add_iff_left d).2 hu)
    have hdy : d ≤ y := le_self_add.trans huy.le
    have hyE : d + (y - d) = y := Ordinal.add_sub_cancel_of_le hdy
    refine ⟨y - d, (add_lt_add_iff_left d).1 (huy.trans_eq hyE.symm),
      (add_lt_add_iff_left d).1 (hyE.trans_lt hydx), fun hr => hnr ?_⟩
    rw [← hyE]
    exact (hR u (y - d)).1.2 hr
  · intro hS u hu
    by_cases hud : u ≤ d
    · refine ⟨d + 1, hud.trans_lt (lt_add_one d), ?_, fun hr => hW u hud (d + 1) (lt_add_one d) hr⟩
      have hlim : Order.IsSuccLimit x := isSuccLimit_of_relStops_pos hx hS
      have h1x : (1 : O) < x := by
        simpa [Order.succ_eq_add_one] using hlim.succ_lt hx
      exact (add_lt_add_iff_left d).2 h1x
    · have hdu : d < u := lt_of_not_ge hud
      have huE : d + (u - d) = u := Ordinal.add_sub_cancel_of_le hdu.le
      have husub : u - d < x := (add_lt_add_iff_left d).1 (huE.trans_lt hu)
      obtain ⟨v, huv, hvx, hnr⟩ := hS (u - d) husub
      refine ⟨d + v, huE ▸ (add_lt_add_iff_left d).2 huv, (add_lt_add_iff_left d).2 hvx, ?_⟩
      intro hr
      rw [← huE] at hr
      exact hnr ((hR (u - d) v).1.1 hr)

/-- For any limit index `ξ` where `relKappa ρ η` exists for all `η < ξ`, `relKappa ρ ξ` exists,
is a limit ordinal, and satisfies `Min1 (rel1 ρ)` and `RelStops ρ`. -/
theorem relStops_relKappa_of_isSuccLimit {ρ ξ : O} (hlim : Order.IsSuccLimit ξ)
    (hbelow : ∀ η < ξ, HasRelKappa ρ η) :
    HasRelKappa ρ ξ ∧ Order.IsSuccLimit (relKappa ρ ξ) ∧
      Min1 (rel1 ρ) (relKappa ρ ξ) ∧ RelStops ρ (relKappa ρ ξ) := by
  have Hξ : HasRelKappa ρ ξ := hasRelKappa_limit hlim hbelow
  have hS : RelStops ρ (relKappa ρ ξ) := by
    intro x hx
    rw [relKappa_limit hlim hbelow] at hx
    obtain ⟨⟨η, hηξ⟩, hxη⟩ := Ordinal.lt_iSup_iff.1 hx
    have hKmin : Min1 (rel1 ρ) (relKappa ρ η) := relKappa_min1 (hbelow η hηξ)
    exact ⟨relKappa ρ η, hxη, relKappa_strictMono Hξ hηξ, fun h1 => hKmin x hxη h1⟩
  have hpos : 0 < relKappa ρ ξ := hlim.bot_lt.trans_le (le_relKappa Hξ)
  exact ⟨Hξ, isSuccLimit_of_relStops_pos hpos hS, relKappa_min1 Hξ, hS⟩

/-- Convexity exclusion for `RelStops ρ`: no ordinal strictly inside a relative component
`(relKappa ρ ξ, relLh ρ (relKappa ρ ξ)]` satisfies `Min1 (rel1 ρ)` or `RelStops ρ`. -/
theorem not_relStops_in_rel_component_gap {ρ ξ L : O} (hρ : 0 < ρ)
    (Bξ : BoundedReach (rel1 ρ) (relKappa ρ ξ))
    (hlo : relKappa ρ ξ < L) (hhi : L ≤ relLh ρ (relKappa ρ ξ)) :
    ¬ Min1 (rel1 ρ) L ∧ ¬ RelStops ρ L := by
  have h1LH : rel1 ρ (relKappa ρ ξ) (relLh ρ (relKappa ρ ξ)) := (relLh_spec hρ Bξ).1
  have h1KL : rel1 ρ (relKappa ρ ξ) L := rel1_between hlo.le hhi h1LH
  have hnotMin : ¬ Min1 (rel1 ρ) L := fun hM => hM _ hlo h1KL
  have hnotStops : ¬ RelStops ρ L := fun hS => hnotMin (min1_of_relStops hS)
  exact ⟨hnotMin, hnotStops⟩

/-- Helper: every limit ordinal is divisible on the left by `ω`. -/
private theorem omega0_dvd_of_isSuccLimit {ξ : O} (hlim : Order.IsSuccLimit ξ) :
    ∃ η : O, 0 < η ∧ ξ = ω * η := by
  have hdiv := Ordinal.div_add_mod ξ ω
  have hrem_lt : ξ % ω < ω := Ordinal.mod_lt ξ Ordinal.omega0_pos.ne'
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hrem_lt
  cases k with
  | zero =>
    have hrem0 : ξ % ω = 0 := by simpa using hk
    rw [hrem0, add_zero] at hdiv
    have hpos : 0 < ξ / ω := by
      rcases eq_zero_or_pos (ξ / ω) with hz | hp
      · rw [hz, mul_zero] at hdiv; exact (hlim.bot_lt.ne hdiv).elim
      · exact hp
    exact ⟨ξ / ω, hpos, hdiv.symm⟩
  | succ m =>
    exfalso
    have heq : ξ = Order.succ (ω * (ξ / ω) + (m : O)) := by
      rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ, ← hk, hdiv]
    exact (Order.not_isSuccLimit_succ _) (heq ▸ hlim)

/-- **Exact `(0, ξ)` parameterization of positive `RelStops ρ` points below `relKappa ρ ξ`:**
whenever every `η < ξ` has `HasRelKappa ρ η` and `BoundedReach (rel1 ρ) (relKappa ρ η)`
(for example, whenever `∀ η < ξ, BoundedExceptions ρ η`), for every `0 < L < relKappa ρ ξ`:
`RelStops ρ L ↔ ∃! η : O, 0 < η ∧ ω * η < ξ ∧ relKappa ρ (ω * η) = L`. -/
theorem relStops_pos_lt_relKappa_iff_omega_mul {ρ ξ L : O} (hρ : 0 < ρ)
    (Hξ : HasRelKappa ρ ξ)
    (hpos : 0 < L) (hL : L < relKappa ρ ξ) :
    RelStops ρ L ↔ ∃! η : O, 0 < η ∧ ω * η < ξ ∧ relKappa ρ (ω * η) = L := by
  have hH : ∀ η < ξ, HasRelKappa ρ η := fun η hη => hasRelKappa_of_lt Hξ hη
  have hB : ∀ η < ξ, BoundedReach (rel1 ρ) (relKappa ρ η) :=
    fun η hη => boundedReach_of_lt_hasRelKappa Hξ hη
  constructor
  · intro hS
    have hlimL : Order.IsSuccLimit L := isSuccLimit_of_relStops_pos hpos hS
    have hM : Min1 (rel1 ρ) L := min1_of_relStops hS
    obtain ⟨β, _, hIβ⟩ := exists_isKappaIndex_of_min1 hM
    have hKβ : relKappa ρ β = L := relKappa_eq_of_isKappaIndex hIβ
    have hβξ : β < ξ := by
      by_contra! hge
      have hle : relKappa ρ ξ ≤ relKappa ρ β := relKappa_mono ⟨L, hIβ⟩ hge
      exact hL.not_ge (hKβ ▸ hle)
    have hlimβ : Order.IsSuccLimit β := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
      · rw [relKappa_zero] at hKβ; exact (hpos.ne hKβ).elim
      · exfalso
        have hγξ : γ < ξ := (Order.lt_succ γ).trans hβξ
        have hsucc : relKappa ρ (Order.succ γ) = relLh ρ (relKappa ρ γ) + 1 := by
          rw [Order.succ_eq_add_one]
          exact relKappa_succ hρ (hH γ hγξ) (hB γ hγξ)
        rw [hsucc, ← Order.succ_eq_add_one] at hKβ
        exact (Order.not_isSuccLimit_succ _) (hKβ ▸ hlimL)
      · exact hlim
    obtain ⟨η, hηpos, hηeq⟩ := omega0_dvd_of_isSuccLimit hlimβ
    refine ⟨η, ⟨hηpos, hηeq ▸ hβξ, hηeq ▸ hKβ⟩, ?_⟩
    rintro η' ⟨_, hη'ξ, hKη'⟩
    have heq_mul : ω * η' = ω * η := by
      rcases lt_trichotomy (ω * η') (ω * η) with hlt | heq | hgt
      · exfalso
        exact (relKappa_strictMono (hH (ω * η) (hηeq ▸ hβξ)) hlt).ne
          (hKη'.trans (hηeq ▸ hKβ).symm)
      · exact heq
      · exfalso
        exact (relKappa_strictMono (hH (ω * η') hη'ξ) hgt).ne
          ((hηeq ▸ hKβ).trans hKη'.symm)
    rcases lt_trichotomy η' η with hlt | heq | hgt
    · exact (((mul_lt_mul_iff_right₀ Ordinal.omega0_pos).2 hlt).ne heq_mul).elim
    · exact heq
    · exact (((mul_lt_mul_iff_right₀ Ordinal.omega0_pos).2 hgt).ne' heq_mul).elim
  · rintro ⟨η, ⟨hηpos, hηξ, rfl⟩, _⟩
    have hlim : Order.IsSuccLimit (ω * η) :=
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hηpos
    exact (relStops_relKappa_of_isSuccLimit hlim
      (fun γ hγ => hH γ (hγ.trans hηξ))).2.2.2

/-- **General short-component lemma under `BoundedExceptions`:**
if `BoundedExceptions ρ i` holds and `i` is not an exceptional index (`ρ * ω^i ≠ i`), then
either `relLh ρ (relKappa ρ i) = relKappa ρ i` or
`relLh ρ (relKappa ρ i) < relKappa ρ i + relKappa ρ i`. -/
theorem short_of_boundedExceptions_of_ne_fixed {ρ i : O} (hρ : AddIndec ρ)
    (hb : BoundedExceptions ρ i) (hfix : ρ * (ω : O) ^ i ≠ i) :
    relLh ρ (relKappa ρ i) = relKappa ρ i ∨
      relLh ρ (relKappa ρ i) < relKappa ρ i + relKappa ρ i := by
  have p := hρ.pos
  have data : ∀ j ≤ i, RecData ρ j := fun j hj =>
    recData_of_bounded hρ j (fun k hk => hb k (hk.trans hj))
  obtain ⟨H, -, -, Radd, -⟩ := data i le_rfl
  have D : ρ * (i / ρ) + i % ρ = i := Ordinal.div_add_mod i ρ
  have rl : i % ρ < ρ := Ordinal.mod_lt i p.ne'
  have qle : ρ * (i / ρ) ≤ i := Ordinal.mul_div_le i ρ
  obtain ⟨Hq, Bq, -⟩ := data (ρ * (i / ρ)) qle
  rcases eq_zero_or_pos (i % ρ) with r0 | rpos
  · rw [r0, add_zero] at D
    rcases Ordinal.zero_or_succ_or_isSuccLimit (i / ρ) with q0 | ⟨q0, hq⟩ | ql
    · left
      rw [← D, q0, mul_zero, relKappa_zero, relLh_zero p]
    · left
      have hq' : i / ρ = q0 + 1 := hq.symm
      have I : ρ * q0 + ρ = i := by rw [← D, hq', mul_add_one]
      have qq : ρ * q0 ≤ i := I ▸ le_self_add
      obtain ⟨H0, B0, -⟩ := data (ρ * q0) qq
      have E := relKappa_cell_endpoint hρ H0 B0
      rw [← I, E.2.1]
      exact relLh_eq_of_isLh E.2.2.2.1
    · right
      obtain ⟨q0, β, E, -⟩ := RnCarlsonRecurrence.exists_add_opow_last (i / ρ) ql.bot_lt
      have β0 : 0 < β := by
        rcases eq_zero_or_pos β with b0 | b0
        · rw [b0, Ordinal.opow_zero] at E
          exact False.elim ((ql.add_one_lt ((lt_add_one q0).trans_eq E.symm)).ne E.symm)
        · exact b0
      have Ii : i = ρ * (q0 + (ω : O) ^ β) := by rw [← E]; exact D.symm
      rw [Radd q0 β β0 Ii]
      apply (add_lt_add_iff_left _).2
      apply relLh_lt_relKappa_of_lt p H
      have le : β ≤ i := by
        calc β ≤ (ω : O) ^ β := Ordinal.right_le_opow _ Ordinal.one_lt_omega0
          _ ≤ q0 + (ω : O) ^ β := le_add_self
          _ ≤ ρ * (q0 + (ω : O) ^ β) := by
              simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) (q0 + (ω : O) ^ β)
          _ = i := Ii.symm
      refine lt_of_le_of_ne le ?_
      intro bi
      have big : ρ * (ω : O) ^ i ≤ i := by
        calc ρ * (ω : O) ^ i ≤ ρ * (q0 + (ω : O) ^ β) := by
              rw [bi]; exact mul_le_mul_right le_add_self ρ
          _ = i := Ii.symm
      have other : i ≤ ρ * (ω : O) ^ i := by
        refine (Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans ?_
        simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) ((ω : O) ^ i)
      exact hfix (big.antisymm other)
  · left
    have E := relKappa_cell_interior hρ Hq Bq (i % ρ) rpos rl
    rw [← D, E.2.1]
    exact relLh_eq_of_isLh E.2.2.2.1

end GeneralRelStops

/-! ### Section 2: Unconditional `relKappa` Fixity and `RelStops` Through the Third Epsilon `t` -/

section ThirdEpsilonWindow

/-- Every non-exceptional index `i < t` (`i ≠ d`, `i ≠ e`) below the third epsilon number `t`
above `ρ` is short (`relLh = relKappa` or `relLh < relKappa + relKappa`). -/
theorem short_below_thirdEps_except {ρ d e t i : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t)
    (hit : i < t) (hid : i ≠ d) (hie : i ≠ e) :
    relLh ρ (relKappa ρ i) = relKappa ρ i ∨
      relLh ρ (relKappa ρ i) < relKappa ρ i + relKappa ρ i := by
  apply short_of_boundedExceptions_of_ne_fixed hρ (boundedExceptions_thirdEps hρ H J K hit)
  intro hfix
  obtain ⟨hri, hep⟩ := fixed_index_is_later_epsilon hρ hfix
  rcases lt_trichotomy i d with hlt | rfl | hgt
  · exact H.2.2 i hri hlt hep
  · exact hid rfl
  · rcases lt_trichotomy i e with hlt' | rfl | hgt'
    · exact J.2.2 i hgt hlt' hep
    · exact hie rfl
    · exact K.2.2 i hgt' hit hep

/-- **Uniform exponential bound below the third epsilon number `t`:**
writing `B := e * (ω + 1) + d * (ω + 1) + 1`, for every `i < t`,
`relKappa ρ i ≤ B * ω ^ i ∧ relLh ρ (relKappa ρ i) < B * ω ^ (i + 1)`. -/
theorem bounds_below_thirdEps {ρ d e t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) :
    let B := e * (ω + 1) + d * (ω + 1) + 1
    ∀ i < t, relKappa ρ i ≤ B * (ω : O) ^ i ∧ relLh ρ (relKappa ρ i) < B * (ω : O) ^ (i + 1) := by
  let B := e * (ω + 1) + d * (ω + 1) + 1
  have B0 : 0 < B := zero_le.trans_lt (lt_add_one _)
  have data : ∀ i < t, RecData ρ i := fun i h => thirdEps_window hρ H J K h
  change ∀ i < t, relKappa ρ i ≤ B * (ω : O) ^ i ∧ relLh ρ (relKappa ρ i) < B * (ω : O) ^ (i + 1)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro it
    have hK : relKappa ρ i ≤ B * (ω : O) ^ i := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit i with rfl | ⟨j, rfl⟩ | lim
      · rw [relKappa_zero]; exact zero_le
      · rw [Order.succ_eq_add_one] at it ⊢
        have ji : j < j + 1 := lt_add_one _
        have jt := ji.trans it
        have dj := data j jt
        rw [relKappa_succ hρ.pos dj.1 dj.2.1]
        exact Order.add_one_le_of_lt (ih j ji jt).2
      · rw [relKappa_limit lim (fun j ji => (data j (ji.trans it)).1)]
        apply Ordinal.iSup_le
        intro j
        exact (ih j.val j.2 (j.2.trans it)).1.trans (mul_le_mul_right
          ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone j.2.le) B)
    refine ⟨hK, ?_⟩
    have posX := mul_pos B0 (Ordinal.opow_pos i Ordinal.omega0_pos)
    have step : B * (ω : O) ^ (i + 1) = (B * (ω : O) ^ i) * ω := by
      rw [Ordinal.opow_add_one, mul_assoc]
    have hB_le : B ≤ B * (ω : O) ^ (i + 1) := by
      conv_lhs => rw [← mul_one B]
      exact mul_le_mul_right (Order.one_le_iff_pos.2 (Ordinal.opow_pos _ Ordinal.omega0_pos)) B
    by_cases hid : i = d
    · subst i
      have dK := (relKappa_nextEps hρ H).2
      have eq := relLh_eq_of_isLh (first_relative_component_wall hρ H)
      rw [dK, eq]
      have hltB : d * (ω + 1) < B :=
        le_add_self.trans_lt (lt_add_one (e * (ω + 1) + d * (ω + 1)))
      exact hltB.trans_le hB_le
    · by_cases hie : i = e
      · subst i
        have eK := (kappa_at_secondEps hρ H J).2
        have hde := data e it
        have hreach : rel1 ρ e (relLh ρ e) := eK ▸ (relLh_spec hρ.pos hde.2.1).1
        have hbd : relLh ρ e ≤ e * (ω + 1) + d * (ω + 1) :=
          secondEps_row_one_bound_sharp_tail hρ H J _ hreach
        rw [eK]
        exact (hbd.trans_lt (lt_add_one _)).trans_le hB_le
      · have two : (B * (ω : O) ^ i) * 2 < B * (ω : O) ^ (i + 1) := by
          rw [step]
          exact (mul_lt_mul_iff_right₀ posX).2 (Ordinal.lt_omega0.2 ⟨2, by simp⟩)
        rcases short_below_thirdEps_except hρ H J K it hid hie with eq | lt
        · rw [eq]
          exact hK.trans_lt (by rw [step]; simpa using (mul_lt_mul_iff_right₀ posX).2 Ordinal.one_lt_omega0)
        · exact lt.trans_le ((add_le_add hK hK).trans (by rw [← Ordinal.mul_two]; exact two.le))

/-- The uniform third-epsilon scale `B = e * (ω + 1) + d * (ω + 1) + 1` lies strictly below `t`. -/
theorem scale_lt_thirdEps {ρ d e t : O} (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) :
    e * (ω + 1) + d * (ω + 1) + 1 < t := by
  have om_lt_d : (ω : O) < d := by
    rw [← Ordinal.opow_one (ω : O)]
    exact ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
      (admissible_epsilon H.2.1).1).trans_eq H.2.1
  have om1_lt_d : (ω : O) + 1 < d := (eps_isSuccLimit H.2.1).add_one_lt om_lt_d
  have om1_lt_t : (ω : O) + 1 < t := (om1_lt_d.trans J.1).trans K.1
  have h1 : e * (ω + 1) < t := eps_mul_lt K.2.1 K.1 om1_lt_t
  have h2 : d * (ω + 1) < t := eps_mul_lt K.2.1 (J.1.trans K.1) om1_lt_t
  exact (eps_isSuccLimit K.2.1).add_one_lt (eps_add_lt K.2.1 h1 h2)

/-- Every relative wall strictly below the third epsilon number `t` stays strictly below `t`. -/
theorem walls_lt_thirdEps {ρ d e t i : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) (it : i < t) :
    relLh ρ (relKappa ρ i) < t :=
  ((bounds_below_thirdEps hρ H J K i it).2).trans
    (eps_mul_lt K.2.1 (scale_lt_thirdEps H J K)
      (eps_opow_lt K.2.1 ((eps_isSuccLimit K.2.1).add_one_lt it)))

/-- **Unconditional relative `κ`-fixity at the third epsilon number `t` above any `AddIndec ρ`:**
`HasRelKappa ρ t ∧ relKappa ρ t = t`. -/
theorem kappa_at_thirdEps {ρ d e t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) :
    HasRelKappa ρ t ∧ relKappa ρ t = t := by
  have hlim := eps_isSuccLimit K.2.1
  have all : ∀ i < t, HasRelKappa ρ i := fun i h => (thirdEps_window hρ H J K h).1
  have Ht := hasRelKappa_limit hlim all
  refine ⟨Ht, le_antisymm ?_ (le_relKappa Ht)⟩
  rw [relKappa_limit_eq_iSup_lh hρ.pos hlim all]
  exact Ordinal.iSup_le fun i => (walls_lt_thirdEps hρ H J K i.2).le

/-- **Unconditional `RelStops ρ` classification through the third epsilon number `t`:**
for every `AddIndec ρ` and `NextEps ρ d`, `NextEps d e`, `NextEps e t`:
1. All three epsilons `d, e, t` satisfy `relKappa` fixity, `Min1 (rel1 ρ)`, and `RelStops ρ`.
2. Exact `(0, t)` parameterization: for every `0 < L < t`,
   `RelStops ρ L ↔ ∃! η, 0 < η ∧ ω * η < t ∧ relKappa ρ (ω * η) = L`.
3. Both component gaps `(d, d * (ω + 1)]` and `(e, relLh ρ e]` fail `Min1 (rel1 ρ)` and `RelStops ρ`,
   with `relLh ρ e ≤ e * (ω + 1) + d * (ω + 1) < t`.
4. Explicit new `RelStops ρ` witnesses strictly inside `(d, e)` and `(e, t)`:
   - `d * (ω + 1) < relKappa ρ (d + ω) < e` with `RelStops ρ (relKappa ρ (d + ω))`;
   - `relLh ρ e < relKappa ρ (e + ω) < relKappa ρ (e * ω) < t` with `RelStops ρ` at both. -/
theorem relStops_through_thirdEps {ρ d e t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) :
    (relKappa ρ d = d ∧ Min1 (rel1 ρ) d ∧ RelStops ρ d) ∧
    (relKappa ρ e = e ∧ Min1 (rel1 ρ) e ∧ RelStops ρ e) ∧
    (relKappa ρ t = t ∧ Min1 (rel1 ρ) t ∧ RelStops ρ t) ∧
    (∀ L, 0 < L → L < t →
      (RelStops ρ L ↔ ∃! η : O, 0 < η ∧ ω * η < t ∧ relKappa ρ (ω * η) = L)) ∧
    (∀ L, d < L → L ≤ d * (ω + 1) → ¬ Min1 (rel1 ρ) L ∧ ¬ RelStops ρ L) ∧
    (relLh ρ e ≤ e * (ω + 1) + d * (ω + 1) ∧ relLh ρ e < t ∧
      ∀ L, e < L → L ≤ relLh ρ e → ¬ Min1 (rel1 ρ) L ∧ ¬ RelStops ρ L) ∧
    (d * (ω + 1) < relKappa ρ (d + ω) ∧ relKappa ρ (d + ω) < e ∧
      RelStops ρ (relKappa ρ (d + ω))) ∧
    (relLh ρ e < relKappa ρ (e + ω) ∧ relKappa ρ (e + ω) < relKappa ρ (e * ω) ∧
      relKappa ρ (e * ω) < t ∧
      RelStops ρ (relKappa ρ (e + ω)) ∧ RelStops ρ (relKappa ρ (e * ω))) := by
  have all : ∀ i < t, RecData ρ i := fun i h => thirdEps_window hρ H J K h
  have hdt : d < t := J.1.trans K.1
  have hd_fix := (relKappa_nextEps hρ H).2
  have he_fix := (kappa_at_secondEps hρ H J).2
  obtain ⟨Ht, ht_fix⟩ := kappa_at_thirdEps hρ H J K
  have hd_st := relStops_relKappa_of_isSuccLimit (eps_isSuccLimit H.2.1)
    (fun η hη => (all η (hη.trans hdt)).1)
  have he_st := relStops_relKappa_of_isSuccLimit (eps_isSuccLimit J.2.1)
    (fun η hη => (all η (hη.trans K.1)).1)
  have ht_st := relStops_relKappa_of_isSuccLimit (eps_isSuccLimit K.2.1)
    (fun η hη => (all η hη).1)
  rw [hd_fix] at hd_st
  rw [he_fix] at he_st
  rw [ht_fix] at ht_st
  -- Exact `(0, t)` parameterization
  have hparam : ∀ L, 0 < L → L < t →
      (RelStops ρ L ↔ ∃! η : O, 0 < η ∧ ω * η < t ∧ relKappa ρ (ω * η) = L) :=
    fun L hpos hLt =>
      relStops_pos_lt_relKappa_iff_omega_mul hρ.pos Ht hpos (ht_fix.symm ▸ hLt)
  -- Gap at `d`
  have hgap_d : ∀ L, d < L → L ≤ d * (ω + 1) → ¬ Min1 (rel1 ρ) L ∧ ¬ RelStops ρ L := by
    intro L hlo hhi
    have hLh_d : relLh ρ (relKappa ρ d) = d * (ω + 1) := by
      rw [hd_fix]
      exact relLh_eq_of_isLh (first_relative_component_wall hρ H)
    exact not_relStops_in_rel_component_gap hρ.pos (all d hdt).2.1
      (hd_fix.symm ▸ hlo) (hLh_d.symm ▸ hhi)
  -- Gap at `e`
  have he_reach : rel1 ρ e (relLh ρ e) := he_fix ▸ (relLh_spec hρ.pos (all e K.1).2.1).1
  have he_bd : relLh ρ e ≤ e * (ω + 1) + d * (ω + 1) :=
    secondEps_row_one_bound_sharp_tail hρ H J _ he_reach
  have he_lt_t : relLh ρ e < t :=
    (he_bd.trans_lt (lt_add_one _)).trans (scale_lt_thirdEps H J K)
  have hgap_e : ∀ L, e < L → L ≤ relLh ρ e → ¬ Min1 (rel1 ρ) L ∧ ¬ RelStops ρ L := by
    intro L hlo hhi
    exact not_relStops_in_rel_component_gap hρ.pos (all e K.1).2.1
      (he_fix.symm ▸ hlo) (he_fix.symm ▸ hhi)
  -- Witnesses in `(d, e)` and `(e, t)`
  have hω_lt_d : (ω : O) < d := by
    rw [← Ordinal.opow_one (ω : O)]
    exact ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
      (admissible_epsilon H.2.1).1).trans_eq H.2.1
  have hω_lt_e : (ω : O) < e := hω_lt_d.trans J.1
  have hω_lt_t : (ω : O) < t := hω_lt_e.trans K.1
  have hdω_lt_e : d + ω < e := eps_add_lt J.2.1 J.1 hω_lt_e
  have hdω_lt_t : d + ω < t := hdω_lt_e.trans K.1
  have hd_wall_lt : d * (ω + 1) < relKappa ρ (d + ω) := by
    have hLh_d : relLh ρ (relKappa ρ d) = d * (ω + 1) := by
      rw [hd_fix]
      exact relLh_eq_of_isLh (first_relative_component_wall hρ H)
    rw [← hLh_d]
    exact relLh_lt_relKappa_of_lt hρ.pos (all (d + ω) hdω_lt_t).1
      (lt_add_of_pos_right d Ordinal.omega0_pos)
  have hdω_kap_lt_e : relKappa ρ (d + ω) < e := by
    rw [← he_fix]
    exact relKappa_strictMono (all e K.1).1 hdω_lt_e
  have hdω_st : RelStops ρ (relKappa ρ (d + ω)) :=
    (relStops_relKappa_of_isSuccLimit (Ordinal.isSuccLimit_add d Ordinal.isSuccLimit_omega0)
      (fun η hη => (all η (hη.trans hdω_lt_t)).1)).2.2.2
  have heω_lt_emul : e + ω < e * ω := by
    have hepos : 0 < e := zero_lt_one.trans (admissible_epsilon J.2.1).1
    calc e + ω < e + e := (add_lt_add_iff_left e).2 hω_lt_e
      _ = e * 2 := (Ordinal.mul_two e).symm
      _ < e * ω := (mul_lt_mul_iff_right₀ hepos).2 (Ordinal.natCast_lt_omega0 2)
  have hemul_lt_t : e * ω < t := eps_mul_lt K.2.1 K.1 hω_lt_t
  have heω_lt_t : e + ω < t := heω_lt_emul.trans hemul_lt_t
  have he_wall_lt : relLh ρ e < relKappa ρ (e + ω) := by
    have h1 := relLh_lt_relKappa_of_lt hρ.pos (all (e + ω) heω_lt_t).1
      (lt_add_of_pos_right e Ordinal.omega0_pos)
    rwa [he_fix] at h1
  have heω_lt_kap : relKappa ρ (e + ω) < relKappa ρ (e * ω) :=
    relKappa_strictMono (all (e * ω) hemul_lt_t).1 heω_lt_emul
  have hemul_kap_lt_t : relKappa ρ (e * ω) < t := by
    rw [← ht_fix]
    exact relKappa_strictMono Ht hemul_lt_t
  have heω_st : RelStops ρ (relKappa ρ (e + ω)) :=
    (relStops_relKappa_of_isSuccLimit (Ordinal.isSuccLimit_add e Ordinal.isSuccLimit_omega0)
      (fun η hη => (all η (hη.trans heω_lt_t)).1)).2.2.2
  have hemul_st : RelStops ρ (relKappa ρ (e * ω)) :=
    (relStops_relKappa_of_isSuccLimit
      (Ordinal.isSuccLimit_mul_right (zero_lt_one.trans (admissible_epsilon J.2.1).1)
        Ordinal.isSuccLimit_omega0)
      (fun η hη => (all η (hη.trans hemul_lt_t)).1)).2.2.2
  exact ⟨⟨hd_fix, hd_st.2.2.1, hd_st.2.2.2⟩,
    ⟨he_fix, he_st.2.2.1, he_st.2.2.2⟩,
    ⟨ht_fix, ht_st.2.2.1, ht_st.2.2.2⟩,
    hparam, hgap_d, ⟨he_bd, he_lt_t, hgap_e⟩,
    ⟨hd_wall_lt, hdω_kap_lt_e, hdω_st⟩,
    ⟨he_wall_lt, heω_lt_kap, hemul_kap_lt_t, heω_st, hemul_st⟩⟩

end ThirdEpsilonWindow

/-! ### Section 3: Pure-vs-Relative `Stops` Comparison Through the Third Epsilon Above `α₁` and All `nativeChainIndex (n + 1)` -/

section PureVsRelativeThirdEps

private theorem nextEps_lt_A {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (hx : x < A) : nextEps x < A := by
  rw [← iSup_nativeChainIndex] at hx
  obtain ⟨n, hxn⟩ := Ordinal.lt_iSup_iff.1 hx
  have hinc : nativeChainIndex n < nativeChainIndex (n + 1) :=
    (RnCanonicalValueLimit.valueIndex_lt_iff _ _).2 (HeightChainReachUpsilon.chainValue_lt_succ n)
  have hep : (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  exact (nextEps_le (nextEps_spec x) (hxn.trans hinc) hep).trans_lt (nativeChainIndex_lt_A (n + 1))

/-- **Pure-vs-relative `Stops` comparison across the first three epsilons above `α₁ = nativeChainIndex 1`:**
writing `E₁ := nextEps α₁`, `E₂ := nextEps E₁`, `E₃ := nextEps E₂`:
- `α₁ < E₁ < E₂ < E₃ < A`;
- in `rel1 α₁`, all three epsilons `E₁, E₂, E₃` are unconditionally `relKappa`-fixed and satisfy
  `Min1 (rel1 α₁)` and `RelStops α₁`, with exact `(0, E₃)` parameterization of `RelStops α₁`;
- in pure `R`, `E₁` fails `Stops R` and `TerminalCapClosed R`, `Stops R E₂ ↔ kappaVal R E₂ = E₂`,
  and `kappaVal R E₂ = E₂ ^ (Ordinal.log E₂ (lhVal E₁) + 1)`. -/
theorem alpha1_three_eps_relStops_vs_pure {R : Rows} (hR : presents (· ≤ 2) false R) :
    let α₁ := nativeChainIndex 1
    let E₁ := nextEps α₁
    let E₂ := nextEps E₁
    let E₃ := nextEps E₂
    (α₁ < E₁ ∧ E₁ < E₂ ∧ E₂ < E₃ ∧ E₃ < A) ∧
    (relKappa α₁ E₁ = E₁ ∧ RelStops α₁ E₁) ∧
    (relKappa α₁ E₂ = E₂ ∧ RelStops α₁ E₂) ∧
    (relKappa α₁ E₃ = E₃ ∧ RelStops α₁ E₃) ∧
    (∀ L, 0 < L → L < E₃ →
      (RelStops α₁ L ↔ ∃! η : O, 0 < η ∧ ω * η < E₃ ∧ relKappa α₁ (ω * η) = L)) ∧
    (¬ Stops R E₁ ∧ ¬ TerminalCapClosed R E₁ ∧ kappaVal R E₁ = E₁ * E₁) ∧
    (kappaVal R E₂ = E₂ ↔ Ordinal.log E₂ (lhVal E₁) = 0) ∧
    kappaVal R E₂ = E₂ ^ (Ordinal.log E₂ (lhVal E₁) + 1) := by
  let α₁ := nativeChainIndex 1
  let E₁ := nextEps α₁
  let E₂ := nextEps E₁
  let E₃ := nextEps E₂
  have hα₁_ep : (ω : O) ^ α₁ = α₁ := (nativeChainIndex_one_isLeast_mu hR).1.2.1
  have hE1A : E₁ < A := nextEps_lt_A hR (nativeChainIndex_lt_A 1)
  have hE2A : E₂ < A := nextEps_lt_A hR hE1A
  have hE3A : E₃ < A := nextEps_lt_A hR hE2A
  have H := nextEps_spec α₁
  have J := nextEps_spec E₁
  have K := nextEps_spec E₂
  have h3 := relStops_through_thirdEps (addIndec_of_eps hα₁_ep) H J K
  have hnot1 := not_stops_alpha1Plus hR
  exact ⟨⟨H.1, J.1, K.1, hE3A⟩,
    ⟨h3.1.1, h3.1.2.2⟩,
    ⟨h3.2.1.1, h3.2.1.2.2⟩,
    ⟨h3.2.2.1.1, h3.2.2.1.2.2⟩,
    h3.2.2.2.1,
    ⟨hnot1.2.2.2.2.2.2.1, hnot1.2.2.2.2.2.2.2.1, (exact_kappa_and_stops_alpha1Plus hR).2.1⟩,
    kappaVal_alpha1Plus2_eq_self_iff_log_zero hR,
    (exact_kappa_and_stops_alpha1Plus2 hR).2.1⟩

/-- **All-level pure-vs-relative third-epsilon separation:**
for every `n : ℕ`, at `α := nativeChainIndex (n + 1)` with `d = nextEps α`, `e = nextEps d`,
`t = nextEps e`:
- `α < d < e < t < A`;
- `relKappa α` fixes all three epsilons `d, e, t` and `RelStops α` holds at `d, e, t`;
- in pure `R`, `kappaVal R d ≠ d` and `¬ TerminalCapClosed R d`. -/
theorem nativeChainIndex_three_eps_relStops_vs_pure {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let α := nativeChainIndex (n + 1)
    let d := nextEps α
    let e := nextEps d
    let t := nextEps e
    (α < d ∧ d < e ∧ e < t ∧ t < A) ∧
    (relKappa α d = d ∧ RelStops α d) ∧
    (relKappa α e = e ∧ RelStops α e) ∧
    (relKappa α t = t ∧ RelStops α t) ∧
    (kappaVal R d ≠ d ∧ ¬ TerminalCapClosed R d) := by
  let α := nativeChainIndex (n + 1)
  let d := nextEps α
  let e := nextEps d
  let t := nextEps e
  have hα_ep : (ω : O) ^ α = α := (terminal_data_for_native_chain hR n).1
  have hdA : d < A := nextEps_lt_A hR (nativeChainIndex_lt_A (n + 1))
  have heA : e < A := nextEps_lt_A hR hdA
  have htA : t < A := nextEps_lt_A hR heA
  have H := nextEps_spec α
  have J := nextEps_spec d
  have K := nextEps_spec e
  have h3 := relStops_through_thirdEps (addIndec_of_eps hα_ep) H J K
  have hnf := (nextEps_nativeChainIndex_cofinal_non_fixed hR).1 n
  exact ⟨⟨H.1, J.1, K.1, htA⟩,
    ⟨h3.1.1, h3.1.2.2⟩,
    ⟨h3.2.1.1, h3.2.1.2.2⟩,
    ⟨h3.2.2.1.1, h3.2.2.1.2.2⟩,
    ⟨hnf.2.2.2.2.1, hnf.2.2.2.2.2⟩⟩

end PureVsRelativeThirdEps

/-! ### Section 4: `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nOmegaPowOmegaSq : NONote := ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω³) = ω³ + 3`, with `intervalCheck` true at `ω³ + 3` and false at `ω³ + 4`. -/
theorem r1calc_endpoint_omegaCube :
    endpoint nOmegaCube.val = .oadd nThree.val 1 nThree.val := by decide

theorem r1calc_interval_omegaCube_true :
    intervalCheck nOmegaCube ⟨.oadd nThree.val 1 nThree.val, by decide⟩ = true := by decide

theorem r1calc_interval_omegaCube_false :
    intervalCheck nOmegaCube ⟨.oadd nThree.val 1 (.oadd .zero 4 .zero), by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω^(ω²)) = ω^(ω²) + ω² + 2`, with `intervalCheck` true at the endpoint
and false one step past it. -/
theorem r1calc_endpoint_omegaPowOmegaSq :
    endpoint nOmegaPowOmegaSq.val =
      .oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val) := by decide

theorem r1calc_interval_omegaPowOmegaSq_true :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmegaSq_false :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nThree.val), by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω^ω) = ω^ω + ω + 1` (verifying the `ω`-exponent case). -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nOmegaPowOmega.val =
      .oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val) := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRelStopsThirdEps

#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.relStops_zero
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.not_relStops_succ
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.isSuccLimit_of_relStops_pos
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.min1_of_relStops
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.relStops_add_iff_of_dvd_wall
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.relStops_relKappa_of_isSuccLimit
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.not_relStops_in_rel_component_gap
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.relStops_pos_lt_relKappa_iff_omega_mul
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.short_of_boundedExceptions_of_ne_fixed
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.short_below_thirdEps_except
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.bounds_below_thirdEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.scale_lt_thirdEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.walls_lt_thirdEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.kappa_at_thirdEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.relStops_through_thirdEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.alpha1_three_eps_relStops_vs_pure
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.nativeChainIndex_three_eps_relStops_vs_pure
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_endpoint_omegaCube
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_interval_omegaCube_true
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_interval_omegaCube_false
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_endpoint_omegaPowOmegaSq
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_interval_omegaPowOmegaSq_true
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_interval_omegaPowOmegaSq_false
#print axioms LogicUnity.CrossRepo.HeightRelStopsThirdEps.r1calc_endpoint_omegaPowOmega
