import LogicUnity.CrossRepo.HeightStopsAboveChain3
import LogicUnity.CrossRepo.RnCarlsonRecurrence
import LogicUnity.CrossRepo.HeightStopsKappaOrbits
import LogicUnity.CrossRepo.HeightUniformLevels
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): Exact Non-Epsilon `ω`-Power `κ`/`lh` Band Law,
Multiplicative `nextEps` Identity `κ(α⁺) = lh(α) · α⁺`, Exact `α₁` Power Tower,
and Composite-Limit Sharpness

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally
in pure `R₂` (`hR : presents (· ≤ 2) false R`, zero `sorry`, zero `native_decide`, standard
axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Exact non-epsilon `ω`-power `κ`/`lh` band law on every epsilon band `(α, nextEps α)`:**
   For every epsilon ordinal `α < A` (`ω ^ α = α`) and every `β` with `α < β < nextEps α`:
   - `lhVal_lt_mul_opow_sub`: `lhVal β < lhVal α * ω ^ (β - α)` (strictly).
   - `kappaVal_opow_eq_lhVal_mul_opow_sub`: **`kappaVal R (ω ^ β) = lhVal α * ω ^ (β - α)`**.
   - `lhVal_opow_eq_lhVal_mul_opow_sub_add`: **`lhVal (ω ^ β) = lhVal α * ω ^ (β - α) + lhVal β`**.
   - `kappaVal_mul_opow_eq` & `stops_lhVal_mul_opow`: equivalently, for every `0 < δ < nextEps α`,
     **`kappaVal R (α * ω ^ δ) = lhVal α * ω ^ δ`** satisfies `Min1 (R 1)`, `OpenWall R`,
     `RoadmapHeight.Stops R`, and `< coreBound`.

2. **Exact multiplicative `nextEps` law & all-level `nativeChainIndex` specialization:**
   - `kappaVal_nextEps_eq_lhVal_mul_nextEps`: for **every** epsilon ordinal `α < A`,
     **`kappaVal R (nextEps α) = lhVal α * nextEps α`**
     `= (nextEps α) ^ (Ordinal.log (nextEps α) (lhVal α) + 1)`,
     with `Min1 (R 1)`, `OpenWall R`, `RoadmapHeight.Stops R`, and `< coreBound`.
   - `kappaVal_nextEps_nativeChainIndex_eq_mul`: for **every** `d : ℕ`,
     **`kappaVal R (nextEps (nativeChainIndex d)) = chainValue (d + 2) * nextEps (nativeChainIndex d)`**
     (upgrading `HeightStopsAboveChain3.chainValue_mul_nextEps_le_kappaVal` from `≤` to exact `=`),
     with `Stops R` and supremum `coreBound`.

3. **Exact `α₁ = nativeChainIndex 1` power-tower `Stops` law:**
   Upgrading all inequalities in `HeightStopsAboveChain3` to exact equalities: for every
   `0 < δ < α₁⁺`, **`kappaVal R (α₁ * ω ^ δ) = α₁⁺ * ω ^ (1 + δ)`** (`Stops R`, `< coreBound`),
   yielding exact equalities `kappaVal R (α₁ * ω ^ (k + 1)) = α₁⁺ * ω ^ (k + 2)`,
   `kappaVal R (α₁ * ω ^ ω) = α₁⁺ * ω ^ ω`, `kappaVal R (α₁ ^ (k + 2)) = α₁⁺ * α₁ ^ (k + 1)`,
   `kappaVal R (α₁ ^ ω) = α₁⁺ * α₁ ^ ω`, and `kappaVal R α₁⁺ = α₁⁺ * α₁⁺`.

4. **Sharpness counterexample at composite limit multipliers:**
   For every epsilon ordinal `α < A`,
   - `kappaVal_mul_composite_eq`:
     `kappaVal R (α * (α ^ ω + ω)) = lhVal α * α ^ ω + lhVal α * ω * 2`,
   - `lhVal_mul_composite_lt_kappaVal`:
     **`lhVal α * (α ^ ω + ω) < kappaVal R (α * (α ^ ω + ω))`**.
   Thus `kappaVal R (α * γ) = lhVal α * γ` holds for all additively indecomposable `γ = ω ^ δ`
   (`0 < δ ≤ nextEps α`) and fails strictly at the composite limit `γ = α ^ ω + ω`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** and `#print axioms`.
-/

namespace LogicUnity.CrossRepo.HeightStopsBandPowerLaw

open Classical Ordinal OriginalProblems.Patterns
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (lhVal kappaVal lhVal_add kappaVal_add kappaVal_limit iSup_lhVal_eq_kappaVal_limit
   lhVal_strictMono kappaVal_strictMono kappaVal_le_lhVal lhVal_lt_kappaVal_of_lt
   lhVal_lt_coreBound kappaVal_lt_coreBound)
open LogicUnity.CrossRepo.RnCarlsonRecurrence
  (secondRecurrence_lhVal isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
  (lhVal_mul_nat_eq le_lhVal canonicalAnswer_two_mul_lt)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_of_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightStopsKappaOrbits (nativeChainIndex_isEps)
open LogicUnity.CrossRepo.HeightStopsAboveChain3
  (min1_kappaVal openWall_kappaVal stops_kappaVal_of_isSuccLimit
   nextEps_lt_A kappaVal_mul_omega_eq)
open LogicUnity.CrossRepo.HeightUniformLevels (coreBound_eq_iSup_chainValue)
open LogicUnity.CrossRepo.NativeMuFirstLevel (chainValue_three)
open scoped Ordinal

/-! ### 1. Pure ordinal arithmetic helpers -/

section OrdinalHelpers

private theorem eps_props {E : O} (hE : (ω : O) ^ E = E) :
    (1 : O) < E ∧ (0 : O) < E ∧ IsSuccLimit E ∧ IsPrincipal (· + ·) E ∧
      IsPrincipal (· * ·) E ∧ (ω : O) < E := by
  have h1 : (1 : O) < E := (admissible_epsilon hE).1
  have h0 : (0 : O) < E := zero_lt_one.trans h1
  have hlim : IsSuccLimit E := hE ▸ isSuccLimit_omega0_opow h0
  have hadd : IsPrincipal (· + ·) E := hE ▸ Ordinal.isPrincipal_add_omega0_opow E
  have hmul : IsPrincipal (· * ·) E := by
    have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
    exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E
  have hω : (ω : O) < E := by
    have hlt := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, hE] at hlt
  exact ⟨h1, h0, hlim, hadd, hmul, hω⟩

/-- For every `M > 0` and `d > 0`, `M * ω ^ d` is additively principal. -/
theorem isPrincipal_add_mul_opow {M d : O} (hM : 0 < M) (hd : 0 < d) :
    IsPrincipal (· + ·) (M * (ω : O) ^ d) := by
  have hlim : IsSuccLimit ((ω : O) ^ d) := isSuccLimit_omega0_opow hd
  have hpr : IsPrincipal (· + ·) ((ω : O) ^ d) := Ordinal.isPrincipal_add_omega0_opow d
  have hnorm := Ordinal.isNormal_mul_right hM
  intro a b ha hb
  obtain ⟨u, hu, hau⟩ := (hnorm.lt_iff_exists_lt hlim).1 ha
  obtain ⟨v, hv, hbv⟩ := (hnorm.lt_iff_exists_lt hlim).1 hb
  have huv : u + v < (ω : O) ^ d := hpr hu hv
  calc a + b ≤ M * u + M * v := add_le_add hau.le hbv.le
    _ = M * (u + v) := (mul_add M u v).symm
    _ < M * (ω : O) ^ d := hnorm.strictMono huv

/-- For any epsilon ordinal `E` and any `0 < M`, `M * E = E ^ (Ordinal.log E M + 1)`. -/
theorem mul_eps_eq_opow_succ_log {E M : O} (hE : (ω : O) ^ E = E) (hM : 0 < M) :
    M * E = E ^ (Ordinal.log E M + 1) := by
  obtain ⟨h1E, h0E, hlimE, _, hmulE, _⟩ := eps_props hE
  set q := Ordinal.log E M
  have hlo : E ^ q ≤ M := Ordinal.opow_log_le_self E hM.ne'
  have hhi : M < E ^ (q + 1) := Ordinal.lt_opow_succ_log_self h1E M
  have hlo_mul : E ^ (q + 1) ≤ M * E := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
    exact mul_le_mul_left hlo E
  refine le_antisymm ?_ hlo_mul
  have hdiv : M / E ^ q < E := by
    rw [← Ordinal.lt_mul_iff_div_lt (Ordinal.opow_pos q h0E).ne']
    rw [Ordinal.opow_add, Ordinal.opow_one] at hhi
    exact hhi
  have hbound : M < E ^ q * (M / E ^ q + 1) := by
    rw [mul_add, mul_one]
    calc M = E ^ q * (M / E ^ q) + M % E ^ q := (Ordinal.div_add_mod M (E ^ q)).symm
      _ < E ^ q * (M / E ^ q) + E ^ q :=
          (add_lt_add_iff_left _).2 (Ordinal.mod_lt M (Ordinal.opow_pos q h0E).ne')
  have hsucc_lt : M / E ^ q + 1 < E := by
    simpa [Order.succ_eq_add_one] using hlimE.succ_lt hdiv
  have hmul_E : (M / E ^ q + 1) * E = E := by
    have hpos : (0 : O) < M / E ^ q + 1 := zero_lt_one.trans_le le_add_self
    refine le_antisymm ?_ (le_mul_of_one_le_left (zero_le (a := E)) (Order.one_le_iff_pos.2 hpos))
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ :=
      ((Ordinal.isNormal_mul_right hpos).lt_iff_exists_lt hlimE).1 hz
    exact hzy.trans (hmulE hsucc_lt hy)
  calc M * E ≤ (E ^ q * (M / E ^ q + 1)) * E := mul_le_mul_left hbound.le E
    _ = E ^ q * ((M / E ^ q + 1) * E) := mul_assoc _ _ _
    _ = E ^ q * E := by rw [hmul_E]
    _ = E ^ (q + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]

/-- For every `0 < δ`, `(ω + 1) * ω ^ δ = ω ^ (1 + δ)`. -/
theorem omega_add_one_mul_opow {δ : O} (hδ : 0 < δ) :
    ((ω : O) + 1) * (ω : O) ^ δ = (ω : O) ^ (1 + δ) := by
  have h1δ : (1 : O) ≤ δ := Order.one_le_iff_pos.2 hδ
  have hdecomp : 1 + (δ - 1) = δ := Ordinal.add_sub_cancel_of_le h1δ
  have hbase : ((ω : O) + 1) * ω = ω ^ (2 : O) := by
    have h2 : (ω : O) ^ (2 : O) = ω * ω := by
      rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    rw [h2]
    refine le_antisymm ?_ (mul_le_mul_left le_self_add ω)
    have hlim := Ordinal.isSuccLimit_omega0
    have hnorm := Ordinal.isNormal_mul_right (show (0 : O) < ω + 1 by exact zero_lt_one.trans_le le_add_self)
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := (hnorm.lt_iff_exists_lt hlim).1 hz
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx
    have hlt2 : (ω : O) + 1 < ω * 2 := by
      rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      exact (add_lt_add_iff_left ω).2 Ordinal.one_lt_omega0
    calc z < (ω + 1) * (n : O) := hzx
      _ ≤ (ω * 2) * (n : O) := mul_le_mul_left hlt2.le _
      _ = ω * ((2 * n : ℕ) : O) := by rw [mul_assoc, Ordinal.natCast_mul, Nat.cast_ofNat]
      _ < ω * ω := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 _)
  calc ((ω : O) + 1) * (ω : O) ^ δ
      = ((ω : O) + 1) * (ω : O) ^ (1 + (δ - 1)) := by rw [hdecomp]
    _ = ((ω : O) + 1) * ((ω : O) * (ω : O) ^ (δ - 1)) := by
        rw [Ordinal.opow_add, Ordinal.opow_one]
    _ = (((ω : O) + 1) * ω) * (ω : O) ^ (δ - 1) := (mul_assoc _ _ _).symm
    _ = (ω : O) ^ (2 : O) * (ω : O) ^ (δ - 1) := by rw [hbase]
    _ = (ω : O) ^ ((2 : O) + (δ - 1)) := (Ordinal.opow_add ω 2 (δ - 1)).symm
    _ = (ω : O) ^ (1 + (1 + (δ - 1))) := by
        rw [show (2 : O) = 1 + 1 by norm_num, add_assoc]
    _ = (ω : O) ^ (1 + δ) := by rw [hdecomp]

private theorem opow_lt_nextEps {α β : O} (hβ : β < nextEps α) :
    (ω : O) ^ β < nextEps α := by
  have hE := nextEps_isEps α
  exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hβ).trans_eq hE

private theorem sub_pos_of_lt {α β : O} (h : α < β) : 0 < β - α := by
  by_contra h0
  have h0' : β - α = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
  have hba := Ordinal.add_sub_cancel_of_le h.le
  rw [h0', add_zero] at hba
  exact h.ne hba

private theorem sub_lt_sub_of_lt {α γ β : O} (hαγ : α ≤ γ) (hγβ : γ < β) :
    γ - α < β - α := by
  by_contra hge
  have hle : β - α ≤ γ - α := not_lt.1 hge
  have h1 : α + (β - α) ≤ α + (γ - α) := add_le_add_right hle α
  rw [Ordinal.add_sub_cancel_of_le (hαγ.trans hγβ.le), Ordinal.add_sub_cancel_of_le hαγ] at h1
  exact hγβ.not_ge h1

private theorem sub_isSuccLimit_of_isSuccLimit {α β : O} (hαβ : α < β) (hlim : IsSuccLimit β) :
    IsSuccLimit (β - α) := by
  refine Ordinal.isSuccLimit_iff.2 ⟨(sub_pos_of_lt hαβ).ne', ?_⟩
  intro x hx
  have hlt : x < β - α := hx.lt
  have h1 : α + x < β := by
    calc α + x < α + (β - α) := (add_lt_add_iff_left α).2 hlt
      _ = β := Ordinal.add_sub_cancel_of_le hαβ.le
  have h2 : α + (x + 1) < β := by
    rw [← add_assoc]
    simpa [Order.succ_eq_add_one] using hlim.succ_lt h1
  have h3 : x + 1 < β - α := by
    by_contra hge
    have hle : β - α ≤ x + 1 := not_lt.1 hge
    have h4 : α + (β - α) ≤ α + (x + 1) := add_le_add_right hle α
    rw [Ordinal.add_sub_cancel_of_le hαβ.le] at h4
    exact h2.not_ge h4
  exact hx.2 (lt_add_one x) h3

end OrdinalHelpers

/-! ### 2. Exact Non-Epsilon `ω`-Power `κ`/`lh` Band Law on `(α, nextEps α)` -/

section BandPowerLaw

variable {R : Rows}

/-- Joint strong induction proving on every epsilon band `(α, nextEps α)` below `A`:
1. `lhVal β < lhVal α * ω ^ (β - α)`, and
2. `kappaVal R (ω ^ β) = lhVal α * ω ^ (β - α)`. -/
theorem band_power_law_joint (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    ∀ β : O, α < β → β < nextEps α →
      lhVal β < lhVal α * (ω : O) ^ (β - α) ∧
        kappaVal R ((ω : O) ^ β) = lhVal α * (ω : O) ^ (β - α) := by
  set E := nextEps α
  set M := lhVal α
  have hEA : E < A := nextEps_lt_A hR hαA
  have hαpos : (0 : O) < α := (eps_props hαep).2.1
  have hMpos : (0 : O) < M := hαpos.trans_le (le_lhVal hαA)
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hαβ hβE
    have hβA : β < A := hβE.trans hEA
    have hpowE : (ω : O) ^ β < E := opow_lt_nextEps hβE
    have hpowA : (ω : O) ^ β < A := hpowE.trans hEA
    have hdpos : 0 < β - α := sub_pos_of_lt hαβ
    have hpr_target : IsPrincipal (· + ·) (M * (ω : O) ^ (β - α)) :=
      isPrincipal_add_mul_opow hMpos hdpos
    have hM_lt_target : M < M * (ω : O) ^ (β - α) := by
      have h1lt : (1 : O) < (ω : O) ^ (β - α) := by
        rw [← Ordinal.opow_zero (ω : O)]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hdpos
      simpa using (Ordinal.isNormal_mul_right hMpos).strictMono h1lt
    -- Part A: `lhVal β < M * ω ^ (β - α)`
    have hA : lhVal β < M * (ω : O) ^ (β - α) := by
      set c := Ordinal.log ω β
      have hβpos : (0 : O) < β := hαpos.trans hαβ
      have hcle : (ω : O) ^ c ≤ β := Ordinal.opow_log_le_self ω hβpos.ne'
      have hα_le_c : α ≤ c := by
        by_contra hlt
        have hcα : c < α := lt_of_not_ge hlt
        have hc1α : c + 1 < α := by
          simpa [Order.succ_eq_add_one] using (eps_props hαep).2.2.1.succ_lt hcα
        have hlt_pow : β < (ω : O) ^ (c + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β
        have hpow_lt : (ω : O) ^ (c + 1) < α := by
          rw [← hαep]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hc1α
        exact hαβ.not_ge (hlt_pow.trans hpow_lt).le
      by_cases heq : (ω : O) ^ c = β
      · -- Case A1: `β = ω ^ c` is additively indecomposable (and not an epsilon number)
        have hα_lt_c : α < c := by
          refine lt_of_le_of_ne hα_le_c ?_
          intro hca
          rw [← hca, hαep] at heq
          exact hαβ.ne heq
        have hc_lt_β : c < β := by
          refine lt_of_le_of_ne (by rw [← heq]; exact Ordinal.right_le_opow c Ordinal.one_lt_omega0) ?_
          intro hcβ
          have hcep : (ω : O) ^ c = c := by rw [heq, hcβ]
          have hEc : E ≤ c := nextEps_le_of_lt_eps hα_lt_c hcep
          exact (hEc.trans_lt (hcβ ▸ hβE)).false
        have hih_c := ih c hc_lt_β hα_lt_c (hc_lt_β.trans hβE)
        have hsec : lhVal β = kappaVal R β + lhVal c := by
          rw [← heq]
          exact secondRecurrence_lhVal hR c (heq.symm ▸ hβA)
        have hκc : kappaVal R β = M * (ω : O) ^ (c - α) := by
          rw [← heq]; exact hih_c.2
        have hsub_lt : c - α < β - α := sub_lt_sub_of_lt hα_lt_c.le hc_lt_β
        have hsucc_le : (c - α) + 1 ≤ β - α := Order.add_one_le_of_lt hsub_lt
        calc lhVal β = M * (ω : O) ^ (c - α) + lhVal c := by rw [hsec, hκc]
          _ < M * (ω : O) ^ (c - α) + M * (ω : O) ^ (c - α) :=
              (add_lt_add_iff_left _).2 hih_c.1
          _ = M * ((ω : O) ^ (c - α) * (2 : O)) := by
              rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one, mul_add]
          _ < M * ((ω : O) ^ (c - α) * ω) := by
              apply (Ordinal.isNormal_mul_right hMpos).strictMono
              exact (Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
                (Ordinal.natCast_lt_omega0 2)
          _ = M * (ω : O) ^ ((c - α) + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
          _ ≤ M * (ω : O) ^ (β - α) :=
              mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsucc_le) M
      · -- Case A2: `β = ω ^ c + b` with `0 < b < β`
        have hpow_lt_β : (ω : O) ^ c < β := lt_of_le_of_ne hcle heq
        set b := β - (ω : O) ^ c
        have hβ_decomp : (ω : O) ^ c + b = β := Ordinal.add_sub_cancel_of_le hcle
        have hb_pos : 0 < b := sub_pos_of_lt hpow_lt_β
        have hb_lt_β : b < β := by
          have hle : b ≤ β := Ordinal.sub_le_self β ((ω : O) ^ c)
          refine lt_of_le_of_ne hle ?_
          intro hbβ
          have hlt1 : β < (ω : O) ^ (c + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β
          have hadd_eq : (ω : O) ^ c + β = β := by rwa [hbβ] at hβ_decomp
          have hdiv_lt : β / (ω : O) ^ c < ω := by
            rw [← Ordinal.lt_mul_iff_div_lt (Ordinal.opow_pos c Ordinal.omega0_pos).ne']
            rw [Ordinal.opow_add, Ordinal.opow_one] at hlt1
            exact hlt1
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv_lt
          set r := β % (ω : O) ^ c
          have hβ_eq : β = (ω : O) ^ c * (n : O) + r := by
            rw [← hn]; exact (Ordinal.div_add_mod β ((ω : O) ^ c)).symm
          have h1n : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by norm_cast; omega
          have hsucc_eq : (ω : O) ^ c + β = (ω : O) ^ c * ((n + 1 : ℕ) : O) + r := by
            calc (ω : O) ^ c + β
                = (ω : O) ^ c + ((ω : O) ^ c * (n : O) + r) := by rw [hβ_eq]
              _ = ((ω : O) ^ c * 1 + (ω : O) ^ c * (n : O)) + r := by
                  rw [mul_one, add_assoc]
              _ = (ω : O) ^ c * (1 + (n : O)) + r := by rw [← mul_add]
              _ = (ω : O) ^ c * ((n + 1 : ℕ) : O) + r := by rw [h1n]
          have hge : (ω : O) ^ c * ((n + 1 : ℕ) : O) ≤ β := by
            rw [← hadd_eq, hsucc_eq]; exact le_self_add
          have hlt_n1 : β < (ω : O) ^ c * ((n + 1 : ℕ) : O) := by
            rw [hβ_eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt β (Ordinal.opow_pos c Ordinal.omega0_pos).ne')
          exact hlt_n1.not_ge hge
        have hpow_lh : lhVal ((ω : O) ^ c) < M * (ω : O) ^ (β - α) := by
          rcases hα_le_c.lt_or_eq with hαc | rfl
          · have hα_lt_pow : α < (ω : O) ^ c := by
              rw [← hαep]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαc
            have hih_pow := ih ((ω : O) ^ c) hpow_lt_β hα_lt_pow (hpow_lt_β.trans hβE)
            have hsub_le : (ω : O) ^ c - α ≤ β - α :=
              (sub_lt_sub_of_lt hα_lt_pow.le hpow_lt_β).le
            exact hih_pow.1.trans_le
              (mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsub_le) M)
          · rw [hαep]; exact hM_lt_target
        have hb_lh : lhVal b < M * (ω : O) ^ (β - α) := by
          rcases le_or_gt b α with hbα | hαb
          · have hle : lhVal b ≤ M := by
              rcases hbα.lt_or_eq with hlt | rfl
              · exact (lhVal_strictMono hlt hαA).le
              · exact le_rfl
            exact hle.trans_lt hM_lt_target
          · have hih_b := ih b hb_lt_β hαb (hb_lt_β.trans hβE)
            have hsub_le : b - α ≤ β - α := (sub_lt_sub_of_lt hαb.le hb_lt_β).le
            exact hih_b.1.trans_le
              (mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsub_le) M)
        have hlh_decomp : lhVal β = lhVal ((ω : O) ^ c) + lhVal b := by
          rw [← hβ_decomp, lhVal_add (hpow_lt_β.trans hβA) (hb_lt_β.trans hβA)]
        rw [hlh_decomp]
        exact hpr_target hpow_lh hb_lh
    -- Part B: `kappaVal R (ω ^ β) = M * ω ^ (β - α)`
    have hB : kappaVal R ((ω : O) ^ β) = M * (ω : O) ^ (β - α) := by
      have hlim_pow : IsSuccLimit ((ω : O) ^ β) :=
        isSuccLimit_omega0_opow (hαpos.trans hαβ)
      refine le_antisymm ?_ ?_
      · -- Upper bound via `iSup_lhVal_eq_kappaVal_limit`
        haveI : Small.{0} (Set.Iio ((ω : O) ^ β)) := small_Iio _
        rw [← iSup_lhVal_eq_kappaVal_limit hR hlim_pow hpowA]
        refine Ordinal.iSup_le fun ζ => ?_
        obtain ⟨γ, hγβ, n, hζ⟩ := (Ordinal.lt_omega0_opow (hαpos.trans hαβ).ne').1 ζ.2
        have hγpow_lt : (ω : O) ^ γ < (ω : O) ^ β :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hγβ
        have hγn_lt : (ω : O) ^ γ * (n : O) < (ω : O) ^ β :=
          Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 n) hγβ
        have hγpowA : (ω : O) ^ γ < A := hγpow_lt.trans hpowA
        have hstep : lhVal ζ.1 ≤ lhVal ((ω : O) ^ γ) * (n : O) := by
          calc lhVal ζ.1 ≤ lhVal ((ω : O) ^ γ * (n : O)) :=
                (lhVal_strictMono hζ (hγn_lt.trans hpowA)).le
            _ = lhVal ((ω : O) ^ γ) * (n : O) := lhVal_mul_nat_eq hγpowA n
        refine hstep.trans ?_
        rcases le_or_gt γ α with hγα | hαγ
        · have hleM : lhVal ((ω : O) ^ γ) ≤ M := by
            have hpow_le : (ω : O) ^ γ ≤ α := by
              rw [← hαep]
              exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hγα
            rcases hpow_le.lt_or_eq with hlt | heq
            · exact (lhVal_strictMono hlt hαA).le
            · rw [heq]
          calc lhVal ((ω : O) ^ γ) * (n : O) ≤ M * (n : O) := mul_le_mul_left hleM _
            _ ≤ M * ω := mul_le_mul_right (Ordinal.natCast_lt_omega0 n).le M
            _ = M * (ω : O) ^ (1 : O) := by rw [Ordinal.opow_one]
            _ ≤ M * (ω : O) ^ (β - α) :=
                mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
                  (Order.one_le_iff_pos.2 hdpos)) M
        · have hih_γ := ih γ hγβ hαγ (hγβ.trans hβE)
          have hsec_γ : lhVal ((ω : O) ^ γ) = M * (ω : O) ^ (γ - α) + lhVal γ := by
            rw [secondRecurrence_lhVal hR γ hγpowA, hih_γ.2]
          have hlt2 : lhVal ((ω : O) ^ γ) < M * ((ω : O) ^ (γ - α) * (2 : O)) := by
            calc lhVal ((ω : O) ^ γ) = M * (ω : O) ^ (γ - α) + lhVal γ := hsec_γ
              _ < M * (ω : O) ^ (γ - α) + M * (ω : O) ^ (γ - α) :=
                  (add_lt_add_iff_left _).2 hih_γ.1
              _ = M * ((ω : O) ^ (γ - α) * (2 : O)) := by
                  rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one, mul_add]
          have hsub_lt : γ - α < β - α := sub_lt_sub_of_lt hαγ.le hγβ
          have hsucc_le : (γ - α) + 1 ≤ β - α := Order.add_one_le_of_lt hsub_lt
          calc lhVal ((ω : O) ^ γ) * (n : O)
              ≤ (M * ((ω : O) ^ (γ - α) * (2 : O))) * (n : O) := mul_le_mul_left hlt2.le _
            _ = M * ((ω : O) ^ (γ - α) * ((2 * n : ℕ) : O)) := by
                rw [Ordinal.natCast_mul, Nat.cast_ofNat, mul_assoc, mul_assoc]
            _ ≤ M * ((ω : O) ^ (γ - α) * ω) := by
                apply mul_le_mul_right _ M
                exact mul_le_mul_right (Ordinal.natCast_lt_omega0 (2 * n)).le _
            _ = M * (ω : O) ^ ((γ - α) + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
            _ ≤ M * (ω : O) ^ (β - α) :=
                mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsucc_le) M
      · -- Lower bound: split on successor vs limit `β`
        by_cases hlimβ : IsSuccLimit β
        · have hlim_sub : IsSuccLimit (β - α) := sub_isSuccLimit_of_isSuccLimit hαβ hlimβ
          have hnorm := (Ordinal.isNormal_mul_right hMpos).comp
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
          refine le_of_forall_lt fun z hz => ?_
          obtain ⟨d, hd, hzd⟩ := (hnorm.lt_iff_exists_lt hlim_sub).1 hz
          rcases eq_zero_or_pos d with rfl | hd0
          · simp only [Function.comp_apply, Ordinal.opow_zero, mul_one] at hzd
            have hα_lt_pow : α < (ω : O) ^ β := by
              rw [← hαep]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαβ
            exact hzd.trans (lhVal_lt_kappaVal_of_lt hR hα_lt_pow hpowA)
          · have hαd_lt_β : α + d < β := by
              calc α + d < α + (β - α) := (add_lt_add_iff_left α).2 hd
                _ = β := Ordinal.add_sub_cancel_of_le hαβ.le
            have hα_lt_αd : α < α + d := by simpa using (add_lt_add_iff_left α).2 hd0
            have hih_d := ih (α + d) hαd_lt_β hα_lt_αd (hαd_lt_β.trans hβE)
            rw [Ordinal.add_sub_cancel] at hih_d
            have hpow_lt : (ω : O) ^ (α + d) < (ω : O) ^ β :=
              (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαd_lt_β
            have hκ_lt : M * (ω : O) ^ d < kappaVal R ((ω : O) ^ β) := by
              rw [← hih_d.2]; exact kappaVal_strictMono hR hpow_lt hpowA
            exact hzd.trans hκ_lt
        · have hβne0 : β ≠ 0 := (hαpos.trans hαβ).ne'
          obtain ⟨γ, hγcov⟩ : ∃ γ, γ ⋖ β := by
            rw [Ordinal.isSuccLimit_iff, Order.IsSuccPrelimit] at hlimβ
            push Not at hlimβ
            exact hlimβ hβne0
          have hβeq : γ + 1 = β := by
            simpa [Order.succ_eq_add_one] using hγcov.succ_eq
          subst hβeq
          have hαγ : α ≤ γ := Order.le_of_lt_add_one hαβ
          have hsub_succ : (γ + 1) - α = (γ - α) + 1 := by
            apply (add_right_inj α).1
            rw [Ordinal.add_sub_cancel_of_le hαβ.le, ← add_assoc,
              Ordinal.add_sub_cancel_of_le hαγ]
          rw [hsub_succ, Ordinal.opow_add, Ordinal.opow_one, ← mul_assoc,
            Ordinal.opow_add, Ordinal.opow_one]
          have hpowγA : (ω : O) ^ γ < A :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_add_one γ)).trans hpowA
          have hpowγ_pos : 0 < (ω : O) ^ γ := Ordinal.opow_pos γ Ordinal.omega0_pos
          rw [kappaVal_mul_omega_eq hR hpowγ_pos hpowγA]
          rcases hαγ.lt_or_eq with hα_lt_γ | rfl
          · have hih_γ := ih γ (lt_add_one γ) hα_lt_γ ((lt_add_one γ).trans hβE)
            have hle : M * (ω : O) ^ (γ - α) ≤ lhVal ((ω : O) ^ γ) := by
              rw [← hih_γ.2]; exact kappaVal_le_lhVal hR hpowγA
            exact mul_le_mul_left hle ω
          · rw [Ordinal.sub_self, Ordinal.opow_zero, mul_one, hαep]
    exact ⟨hA, hB⟩

/-- Strict wall bound across every epsilon band `(α, nextEps α)` below `A`:
`lhVal β < lhVal α * ω ^ (β - α)`. -/
theorem lhVal_lt_mul_opow_sub (hR : presents (· ≤ 2) false R)
    {α β : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hαβ : α < β) (hβE : β < nextEps α) :
    lhVal β < lhVal α * (ω : O) ^ (β - α) :=
  (band_power_law_joint hR hαA hαep β hαβ hβE).1

/-- **Exact non-epsilon `ω`-power `κ`-law:** for every epsilon ordinal `α < A` and every
`β ∈ (α, nextEps α)`, `kappaVal R (ω ^ β) = lhVal α * ω ^ (β - α)`. -/
theorem kappaVal_opow_eq_lhVal_mul_opow_sub (hR : presents (· ≤ 2) false R)
    {α β : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hαβ : α < β) (hβE : β < nextEps α) :
    kappaVal R ((ω : O) ^ β) = lhVal α * (ω : O) ^ (β - α) :=
  (band_power_law_joint hR hαA hαep β hαβ hβE).2

/-- **Exact non-epsilon `ω`-power `lh`-law:** for every epsilon ordinal `α < A` and every
`β ∈ (α, nextEps α)`, `lhVal (ω ^ β) = lhVal α * ω ^ (β - α) + lhVal β`. -/
theorem lhVal_opow_eq_lhVal_mul_opow_sub_add (hR : presents (· ≤ 2) false R)
    {α β : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hαβ : α < β) (hβE : β < nextEps α) :
    lhVal ((ω : O) ^ β) = lhVal α * (ω : O) ^ (β - α) + lhVal β := by
  have hpowA : (ω : O) ^ β < A := (opow_lt_nextEps hβE).trans (nextEps_lt_A hR hαA)
  rw [secondRecurrence_lhVal hR β hpowA, kappaVal_opow_eq_lhVal_mul_opow_sub hR hαA hαep hαβ hβE]

/-- **Exact multiplicative `ω`-power scaling:** for every epsilon ordinal `α < A` and every
`0 < δ < nextEps α`, `kappaVal R (α * ω ^ δ) = lhVal α * ω ^ δ`. -/
theorem kappaVal_mul_opow_eq (hR : presents (· ≤ 2) false R)
    {α δ : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hδ0 : 0 < δ) (hδE : δ < nextEps α) :
    kappaVal R (α * (ω : O) ^ δ) = lhVal α * (ω : O) ^ δ := by
  have hEadd := (eps_props (nextEps_isEps α)).2.2.2.1
  have hαδ_lt : α + δ < nextEps α := hEadd (lt_nextEps α) hδE
  have hα_lt : α < α + δ := by simpa using (add_lt_add_iff_left α).2 hδ0
  have hmul : α * (ω : O) ^ δ = (ω : O) ^ (α + δ) := by
    rw [Ordinal.opow_add, hαep]
  rw [hmul, kappaVal_opow_eq_lhVal_mul_opow_sub hR hαA hαep hα_lt hαδ_lt,
    Ordinal.add_sub_cancel]

/-- **Unconditional `Stops` power-ladder across every epsilon band `(α, nextEps α)`:**
for every epsilon ordinal `α < A` and every `0 < δ < nextEps α`, `lhVal α * ω ^ δ` satisfies
`Min1 (R 1)`, `OpenWall R`, `RoadmapHeight.Stops R`, and `< coreBound`. -/
theorem stops_lhVal_mul_opow (hR : presents (· ≤ 2) false R)
    {α δ : O} (hαA : α < A) (hαep : (ω : O) ^ α = α)
    (hδ0 : 0 < δ) (hδE : δ < nextEps α) :
    Min1 (R 1) (lhVal α * (ω : O) ^ δ) ∧ OpenWall R (lhVal α * (ω : O) ^ δ) ∧
      Stops R (lhVal α * (ω : O) ^ δ) ∧ lhVal α * (ω : O) ^ δ < coreBound := by
  have hEadd := (eps_props (nextEps_isEps α)).2.2.2.1
  have hαδ_lt : α + δ < nextEps α := hEadd (lt_nextEps α) hδE
  have hmul : α * (ω : O) ^ δ = (ω : O) ^ (α + δ) := by
    rw [Ordinal.opow_add, hαep]
  have hmulA : α * (ω : O) ^ δ < A := by
    rw [hmul]; exact (opow_lt_nextEps hαδ_lt).trans (nextEps_lt_A hR hαA)
  have hlim : IsSuccLimit (α * (ω : O) ^ δ) := by
    rw [hmul]; exact isSuccLimit_omega0_opow ((eps_props hαep).2.1.trans_le le_self_add)
  have hκ := kappaVal_mul_opow_eq hR hαA hαep hδ0 hδE
  rw [← hκ]
  exact stops_kappaVal_of_isSuccLimit hR hlim hmulA

end BandPowerLaw

/-! ### 3. Exact Multiplicative `nextEps` Law & All-Level `nativeChainIndex` Specialization -/

section NextEpsMultiplicativeLaw

variable {R : Rows}

/-- **Exact multiplicative `nextEps` law:** for every epsilon ordinal `α < A`,
`kappaVal R (nextEps α) = lhVal α * nextEps α`
`= (nextEps α) ^ (Ordinal.log (nextEps α) (lhVal α) + 1)`. -/
theorem kappaVal_nextEps_eq_lhVal_mul_nextEps (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    kappaVal R (nextEps α) = lhVal α * nextEps α ∧
      lhVal α * nextEps α = (nextEps α) ^ (Ordinal.log (nextEps α) (lhVal α) + 1) ∧
      Min1 (R 1) (lhVal α * nextEps α) ∧
      OpenWall R (lhVal α * nextEps α) ∧
      Stops R (lhVal α * nextEps α) ∧
      lhVal α * nextEps α < coreBound := by
  set E := nextEps α
  have hEep : (ω : O) ^ E = E := nextEps_isEps α
  have hEA : E < A := nextEps_lt_A hR hαA
  have hElim : IsSuccLimit E := (eps_props hEep).2.2.1
  have hαpos : (0 : O) < α := (eps_props hαep).2.1
  have hMpos : (0 : O) < lhVal α := hαpos.trans_le (le_lhVal hαA)
  have hκ_eq : kappaVal R E = lhVal α * E := by
    refine le_antisymm ?_ ?_
    · haveI : Small.{0} (Set.Iio E) := small_Iio _
      rw [← iSup_lhVal_eq_kappaVal_limit hR hElim hEA]
      refine Ordinal.iSup_le fun ζ => ?_
      rcases le_or_gt ζ.1 α with hζα | hαζ
      · have hle : lhVal ζ.1 ≤ lhVal α := by
          rcases hζα.lt_or_eq with hlt | heq
          · exact (lhVal_strictMono hlt hαA).le
          · rw [heq]
        exact hle.trans (le_mul_of_one_le_right (zero_le (a := lhVal α)) (eps_props hEep).1.le)
      · have hlt := lhVal_lt_mul_opow_sub hR hαA hαep hαζ ζ.2
        have hsubE : ζ.1 - α < E := (Ordinal.sub_le_self ζ.1 α).trans_lt ζ.2
        have hpow_lt : (ω : O) ^ (ζ.1 - α) < E := opow_lt_nextEps hsubE
        exact hlt.le.trans (mul_le_mul_right hpow_lt.le (lhVal α))
    · have hnorm := (Ordinal.isNormal_mul_right hMpos).comp
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
      have hsup : lhVal α * E = lhVal α * (ω : O) ^ E := by rw [hEep]
      rw [hsup]
      refine le_of_forall_lt fun z hz => ?_
      obtain ⟨δ, hδE, hzd⟩ := (hnorm.lt_iff_exists_lt hElim).1 hz
      rcases eq_zero_or_pos δ with rfl | hδ0
      · simp only [Function.comp_apply, Ordinal.opow_zero, mul_one] at hzd
        exact hzd.trans (lhVal_lt_kappaVal_of_lt hR (lt_nextEps α) hEA)
      · have hmulE : α * (ω : O) ^ δ < E := by
          rw [← hαep, ← Ordinal.opow_add]
          exact opow_lt_nextEps ((eps_props hEep).2.2.2.1 (lt_nextEps α) hδE)
        have hκδ := kappaVal_mul_opow_eq hR hαA hαep hδ0 hδE
        have hlt_κ : lhVal α * (ω : O) ^ δ < kappaVal R E := by
          rw [← hκδ]; exact kappaVal_strictMono hR hmulE hEA
        exact hzd.trans hlt_κ
  have hlog := mul_eps_eq_opow_succ_log hEep hMpos
  have hS := stops_kappaVal_of_isSuccLimit hR hElim hEA
  rw [hκ_eq] at hS
  exact ⟨hκ_eq, hlog, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩

/-- **All-level exact `nextEps (nativeChainIndex d)` law** (upgrading
`HeightStopsAboveChain3.chainValue_mul_nextEps_le_kappaVal` from `≤` to exact `=`):
for every `d : ℕ`,
`kappaVal R (nextEps (nativeChainIndex d)) = chainValue (d + 2) * nextEps (nativeChainIndex d)`,
with `Min1 (R 1)`, `OpenWall R`, `Stops R`, and `< coreBound`. -/
theorem kappaVal_nextEps_nativeChainIndex_eq_mul (hR : presents (· ≤ 2) false R) (d : ℕ) :
    kappaVal R (nextEps (nativeChainIndex d)) =
        chainValue (d + 2) * nextEps (nativeChainIndex d) ∧
      Min1 (R 1) (chainValue (d + 2) * nextEps (nativeChainIndex d)) ∧
      OpenWall R (chainValue (d + 2) * nextEps (nativeChainIndex d)) ∧
      Stops R (chainValue (d + 2) * nextEps (nativeChainIndex d)) ∧
      chainValue (d + 2) * nextEps (nativeChainIndex d) < coreBound := by
  have h := kappaVal_nextEps_eq_lhVal_mul_nextEps hR (nativeChainIndex_lt_A d)
    (nativeChainIndex_isEps d)
  rw [lhVal_nativeChainIndex d] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Cofinality of the exact `nextEps (nativeChainIndex d)` multiplicative `Stops` tower in `coreBound`. -/
theorem iSup_chainValue_mul_nextEps_eq_coreBound (hR : presents (· ≤ 2) false R) :
    (⨆ d : ℕ, chainValue (d + 2) * nextEps (nativeChainIndex d)) = coreBound := by
  refine le_antisymm ?_ ?_
  · exact Ordinal.iSup_le fun d => (kappaVal_nextEps_nativeChainIndex_eq_mul hR d).2.2.2.2.le
  · rw [coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun d => ?_
    have h1 : (1 : O) ≤ nextEps (nativeChainIndex d) :=
      (eps_props (nextEps_isEps (nativeChainIndex d))).1.le
    calc chainValue (d + 2)
        ≤ chainValue (d + 2) * nextEps (nativeChainIndex d) :=
            le_mul_of_one_le_right (zero_le (a := chainValue (d + 2))) h1
      _ ≤ ⨆ n : ℕ, chainValue (n + 2) * nextEps (nativeChainIndex n) :=
            Ordinal.le_iSup (fun n : ℕ => chainValue (n + 2) * nextEps (nativeChainIndex n)) d

end NextEpsMultiplicativeLaw

/-! ### 4. Exact `α₁ = nativeChainIndex 1` Power-Tower `Stops` Law -/

section Alpha1ExactPowerTower

variable {R : Rows}

private noncomputable abbrev a1 : O := nativeChainIndex 1
private noncomputable abbrev a1Plus : O := nextEps a1

/-- **Exact `α₁` band power law:** for every `0 < δ < α₁⁺`,
`kappaVal R (α₁ * ω ^ δ) = α₁⁺ * ω ^ (1 + δ)`, with `Min1`, `OpenWall`, `Stops`, `< coreBound`. -/
theorem kappaVal_alpha1_mul_opow_eq (hR : presents (· ≤ 2) false R)
    {δ : O} (hδ0 : 0 < δ) (hδE : δ < a1Plus) :
    kappaVal R (a1 * (ω : O) ^ δ) = a1Plus * (ω : O) ^ (1 + δ) ∧
      Min1 (R 1) (a1Plus * (ω : O) ^ (1 + δ)) ∧
      OpenWall R (a1Plus * (ω : O) ^ (1 + δ)) ∧
      Stops R (a1Plus * (ω : O) ^ (1 + δ)) ∧
      a1Plus * (ω : O) ^ (1 + δ) < coreBound := by
  have hαA : a1 < A := nativeChainIndex_lt_A 1
  have hαep : (ω : O) ^ a1 = a1 := nativeChainIndex_isEps 1
  have hlh : lhVal a1 = a1Plus * (ω + 1) := by
    rw [lhVal_nativeChainIndex 1]; exact chainValue_three hR
  have hκ := kappaVal_mul_opow_eq hR hαA hαep hδ0 hδE
  have hS := stops_lhVal_mul_opow hR hαA hαep hδ0 hδE
  have hsimp : lhVal a1 * (ω : O) ^ δ = a1Plus * (ω : O) ^ (1 + δ) := by
    rw [hlh, mul_assoc, omega_add_one_mul_opow hδ0]
  rw [hsimp] at hκ hS
  exact ⟨hκ, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩

/-- Exact finite-power `α₁` `Stops` tower (upgrading `HeightStopsAboveChain3.alpha1Plus_mul_opow_le_kappaVal`
from `≤` to exact `=`): `kappaVal R (α₁ * ω ^ (k + 1)) = α₁⁺ * ω ^ (k + 2)`. -/
theorem kappaVal_alpha1_mul_opow_nat_eq (hR : presents (· ≤ 2) false R) (k : ℕ) :
    kappaVal R (a1 * (ω : O) ^ ((k + 1 : ℕ) : O)) = a1Plus * (ω : O) ^ ((k + 2 : ℕ) : O) ∧
      Stops R (a1Plus * (ω : O) ^ ((k + 2 : ℕ) : O)) := by
  have hpos : (0 : O) < ((k + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos k
  have hlt : ((k + 1 : ℕ) : O) < a1Plus :=
    (Ordinal.natCast_lt_omega0 (k + 1)).trans (eps_props (nextEps_isEps a1)).2.2.2.2.2
  have h := kappaVal_alpha1_mul_opow_eq hR hpos hlt
  have h1k : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by
    norm_cast; omega
  rw [h1k] at h
  exact ⟨h.1, h.2.2.2.1⟩

/-- Exact `α₁ * ω ^ ω` `Stops` law (upgrading `HeightStopsAboveChain3.alpha1Plus_mul_opow_omega_le_kappaVal`
from `≤` to exact `=`): `kappaVal R (α₁ * ω ^ ω) = α₁⁺ * ω ^ ω`. -/
theorem kappaVal_alpha1_mul_opow_omega_eq (hR : presents (· ≤ 2) false R) :
    kappaVal R (a1 * (ω : O) ^ (ω : O)) = a1Plus * (ω : O) ^ (ω : O) ∧
      Stops R (a1Plus * (ω : O) ^ (ω : O)) := by
  have hlt : (ω : O) < a1Plus := (eps_props (nextEps_isEps a1)).2.2.2.2.2
  have h := kappaVal_alpha1_mul_opow_eq hR Ordinal.omega0_pos hlt
  rw [Ordinal.one_add_omega0] at h
  exact ⟨h.1, h.2.2.2.1⟩

/-- Exact `α₁ ^ (k + 2)` `Stops` law: `kappaVal R (α₁ ^ (k + 2)) = α₁⁺ * α₁ ^ (k + 1)` for all `k : ℕ`. -/
theorem kappaVal_alpha1_opow_nat_eq (hR : presents (· ≤ 2) false R) (k : ℕ) :
    kappaVal R (a1 ^ ((k + 2 : ℕ) : O)) = a1Plus * a1 ^ ((k + 1 : ℕ) : O) ∧
      Stops R (a1Plus * a1 ^ ((k + 1 : ℕ) : O)) := by
  have hαep : (ω : O) ^ a1 = a1 := nativeChainIndex_isEps 1
  have hE := eps_props (nextEps_isEps a1)
  have hδpos : (0 : O) < a1 * ((k + 1 : ℕ) : O) :=
    mul_pos (eps_props hαep).2.1 (by exact_mod_cast Nat.succ_pos k)
  have hδlt : a1 * ((k + 1 : ℕ) : O) < a1Plus :=
    hE.2.2.2.2.1 (lt_nextEps a1) ((Ordinal.natCast_lt_omega0 (k + 1)).trans hE.2.2.2.2.2)
  have h := kappaVal_alpha1_mul_opow_eq hR hδpos hδlt
  have h1add : (1 : O) + a1 * ((k + 1 : ℕ) : O) = a1 * ((k + 1 : ℕ) : O) := by
    have h1a : (1 : O) + a1 = a1 := by
      refine le_antisymm ?_ le_add_self
      refine le_of_forall_lt fun z hz => ?_
      obtain ⟨y, hy, hzy⟩ :=
        ((Ordinal.isNormal_add_right 1).lt_iff_exists_lt (eps_props hαep).2.2.1).1 hz
      exact hzy.trans ((eps_props hαep).2.2.2.1 (eps_props hαep).1 hy)
    have hsplit : a1 * ((k + 1 : ℕ) : O) = a1 + a1 * (k : O) := by
      have hk : ((k + 1 : ℕ) : O) = 1 + (k : O) := by norm_cast; omega
      rw [hk, mul_add, mul_one]
    rw [hsplit, ← add_assoc, h1a]
  have hpow_rhs : (ω : O) ^ (a1 * ((k + 1 : ℕ) : O)) = a1 ^ ((k + 1 : ℕ) : O) := by
    rw [Ordinal.opow_mul, hαep]
  have hpow_lhs : a1 * a1 ^ ((k + 1 : ℕ) : O) = a1 ^ ((k + 2 : ℕ) : O) := by
    have hk2 : ((k + 2 : ℕ) : O) = 1 + ((k + 1 : ℕ) : O) := by norm_cast; omega
    rw [hk2, Ordinal.opow_add, Ordinal.opow_one]
  rw [h1add, hpow_rhs, hpow_lhs] at h
  exact ⟨h.1, h.2.2.2.1⟩

/-- Exact `α₁ ^ ω` `Stops` law: `kappaVal R (α₁ ^ ω) = α₁⁺ * α₁ ^ ω`. -/
theorem kappaVal_alpha1_opow_omega_eq (hR : presents (· ≤ 2) false R) :
    kappaVal R (a1 ^ (ω : O)) = a1Plus * a1 ^ (ω : O) ∧
      Stops R (a1Plus * a1 ^ (ω : O)) := by
  have hαep : (ω : O) ^ a1 = a1 := nativeChainIndex_isEps 1
  have hE := eps_props (nextEps_isEps a1)
  have hδpos : (0 : O) < a1 * ω := mul_pos (eps_props hαep).2.1 Ordinal.omega0_pos
  have hδlt : a1 * ω < a1Plus := hE.2.2.2.2.1 (lt_nextEps a1) hE.2.2.2.2.2
  have h := kappaVal_alpha1_mul_opow_eq hR hδpos hδlt
  have h1add : (1 : O) + a1 * ω = a1 * ω := by
    refine le_antisymm ?_ le_add_self
    have hpr : IsPrincipal (· + ·) (a1 * ω) := by
      have : a1 * ω = (ω : O) ^ (a1 + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one, hαep]
      rw [this]; exact Ordinal.isPrincipal_add_omega0_opow (a1 + 1)
    have h1lt : (1 : O) < a1 * ω := (eps_props hαep).1.trans_le
      (le_mul_of_one_le_right (zero_le (a := a1)) Ordinal.one_lt_omega0.le)
    have hlim : IsSuccLimit (a1 * ω) := by
      have : a1 * ω = (ω : O) ^ (a1 + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one, hαep]
      rw [this]; exact isSuccLimit_omega0_opow (zero_lt_one.trans_le le_add_self)
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := ((Ordinal.isNormal_add_right 1).lt_iff_exists_lt hlim).1 hz
    exact hzy.trans (hpr h1lt hy)
  have hpow_rhs : (ω : O) ^ (a1 * ω) = a1 ^ (ω : O) := by
    rw [Ordinal.opow_mul, hαep]
  have hpow_lhs : a1 * a1 ^ (ω : O) = a1 ^ (ω : O) := by
    calc a1 * a1 ^ (ω : O) = a1 ^ (1 : O) * a1 ^ (ω : O) := by rw [Ordinal.opow_one]
      _ = a1 ^ ((1 : O) + ω) := (Ordinal.opow_add a1 1 ω).symm
      _ = a1 ^ (ω : O) := by rw [Ordinal.one_add_omega0]
  rw [h1add, hpow_rhs, hpow_lhs] at h
  exact ⟨h.1, h.2.2.2.1⟩

/-- Recovery of `kappaVal R α₁⁺ = α₁⁺ * α₁⁺` directly from `kappaVal_nextEps_eq_lhVal_mul_nextEps`. -/
theorem kappaVal_alpha1Plus_eq_sq (hR : presents (· ≤ 2) false R) :
    kappaVal R a1Plus = a1Plus * a1Plus ∧ Stops R (a1Plus * a1Plus) := by
  have h := kappaVal_nextEps_eq_lhVal_mul_nextEps hR (nativeChainIndex_lt_A 1)
    (nativeChainIndex_isEps 1)
  have hlh : lhVal a1 = a1Plus * (ω + 1) := by
    rw [lhVal_nativeChainIndex 1]; exact chainValue_three hR
  have hE := eps_props (nextEps_isEps a1)
  have hω1_lt : (ω : O) + 1 < a1Plus := by
    simpa [Order.succ_eq_add_one] using hE.2.2.1.succ_lt hE.2.2.2.2.2
  have hω1_mul : ((ω : O) + 1) * a1Plus = a1Plus := by
    have hpos : (0 : O) < ω + 1 := zero_lt_one.trans_le le_add_self
    refine le_antisymm ?_ (le_mul_of_one_le_left (zero_le (a := a1Plus)) (Order.one_le_iff_pos.2 hpos))
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := ((Ordinal.isNormal_mul_right hpos).lt_iff_exists_lt hE.2.2.1).1 hz
    exact hzy.trans (hE.2.2.2.2.1 hω1_lt hy)
  have hsimp : lhVal a1 * a1Plus = a1Plus * a1Plus := by
    rw [hlh, mul_assoc, hω1_mul]
  rw [hsimp] at h
  exact ⟨h.1, h.2.2.2.2.1⟩

end Alpha1ExactPowerTower

/-! ### 5. Sharpness Counterexample at Composite Limit Multipliers (`α ^ ω + ω`) -/

section CompositeLimitSharpness

variable {R : Rows}

/-- Exact `lhVal (α ^ ω)` for every epsilon ordinal `α < A`:
`lhVal (α ^ ω) = lhVal α * α ^ ω + lhVal α * ω + lhVal α + 1`. -/
theorem lhVal_eps_opow_omega_eq (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    lhVal (α ^ (ω : O)) = lhVal α * α ^ (ω : O) + lhVal α * ω + lhVal α + 1 := by
  have hE := eps_props (nextEps_isEps α)
  have hα_lt : α < α * ω := by
    simpa using (Ordinal.isNormal_mul_right (eps_props hαep).2.1).strictMono Ordinal.one_lt_omega0
  have hαω_lt : α * ω < nextEps α := hE.2.2.2.2.1 (lt_nextEps α) hE.2.2.2.2.2
  have hpow_eq : (ω : O) ^ (α * ω) = α ^ (ω : O) := by rw [Ordinal.opow_mul, hαep]
  have hsub : α * ω - α = α * ω := by
    have hadd : α + α * ω = α * ω := by
      calc α + α * ω = α * 1 + α * ω := by rw [mul_one]
        _ = α * (1 + ω) := (mul_add α 1 ω).symm
        _ = α * ω := by rw [Ordinal.one_add_omega0]
    conv_lhs => rw [← hadd]
    exact Ordinal.add_sub_cancel α (α * ω)
  have hlh_αω : lhVal (α * ω) = lhVal α * ω + lhVal α + 1 := by
    have h1 : α * ω = (ω : O) ^ (α + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one, hαep]
    have hα1_lt : α + 1 < nextEps α := by
      simpa [Order.succ_eq_add_one] using hE.2.2.1.succ_lt (lt_nextEps α)
    have h := lhVal_opow_eq_lhVal_mul_opow_sub_add hR hαA hαep (lt_add_one α) hα1_lt
    rw [← h1, Ordinal.add_sub_cancel, Ordinal.opow_one] at h
    have h1A : (1 : O) < A := (eps_props hαep).1.trans hαA
    have hlh1 : lhVal (α + 1) = lhVal α + 1 := by
      rw [lhVal_add hαA h1A, RnKappaRecursion.lhVal_one]
    rw [hlh1, ← add_assoc] at h
    exact h
  have h := lhVal_opow_eq_lhVal_mul_opow_sub_add hR hαA hαep hα_lt hαω_lt
  rw [hpow_eq, hsub, hpow_eq, hlh_αω, ← add_assoc, ← add_assoc] at h
  exact h

/-- **Exact evaluation at the composite limit `γ = α ^ ω + ω`:**
for every epsilon ordinal `α < A`,
`kappaVal R (α * (α ^ ω + ω)) = lhVal α * α ^ ω + lhVal α * ω * 2`. -/
theorem kappaVal_mul_composite_eq (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    kappaVal R (α * (α ^ (ω : O) + ω)) = lhVal α * α ^ (ω : O) + lhVal α * ω * (2 : O) := by
  have hE := eps_props (nextEps_isEps α)
  have hEA : nextEps α < A := nextEps_lt_A hR hαA
  have hαpos : (0 : O) < α := (eps_props hαep).2.1
  have hMpos : (0 : O) < lhVal α := hαpos.trans_le (le_lhVal hαA)
  have hα_mul_pow : α * α ^ (ω : O) = α ^ (ω : O) := by
    calc α * α ^ (ω : O) = α ^ (1 : O) * α ^ (ω : O) := by rw [Ordinal.opow_one]
      _ = α ^ ((1 : O) + ω) := (Ordinal.opow_add α 1 ω).symm
      _ = α ^ (ω : O) := by rw [Ordinal.one_add_omega0]
  have hαω_lt_E : α * ω < nextEps α := hE.2.2.2.2.1 (lt_nextEps α) hE.2.2.2.2.2
  have hpow_lt_E : α ^ (ω : O) < nextEps α := by
    calc α ^ (ω : O) = (ω : O) ^ (α * ω) := by rw [Ordinal.opow_mul, hαep]
      _ < nextEps α := opow_lt_nextEps hαω_lt_E
  have hpow_lt_A : α ^ (ω : O) < A := hpow_lt_E.trans hEA
  have hαω_lt_A : α * ω < A := hαω_lt_E.trans hEA
  have hαω_pos : (0 : O) < α * ω := mul_pos hαpos Ordinal.omega0_pos
  rw [mul_add, hα_mul_pow, kappaVal_add hR hpow_lt_A hαω_lt_A hαω_pos,
    lhVal_eps_opow_omega_eq hR hαA hαep, kappaVal_mul_omega_eq hR hαpos hαA]
  -- Now simplify `(M * α^ω + M * ω + M + 1) + M * ω = M * α^ω + M * ω * 2`
  have hpr : IsPrincipal (· + ·) (lhVal α * ω) := by
    simpa [Ordinal.opow_one] using isPrincipal_add_mul_opow hMpos zero_lt_one
  have hM1_lt : lhVal α + 1 < lhVal α * ω := by
    have hM_lt : lhVal α < lhVal α * ω := by
      simpa using (Ordinal.isNormal_mul_right hMpos).strictMono Ordinal.one_lt_omega0
    have h1_lt : (1 : O) < lhVal α * ω := (eps_props hαep).1.trans_le
      ((le_lhVal hαA).trans hM_lt.le)
    exact hpr hM_lt h1_lt
  have habsorb : (lhVal α + 1) + lhVal α * ω = lhVal α * ω := by
    have hnorm := (Ordinal.isNormal_add_right (lhVal α + 1)).comp
      (Ordinal.isNormal_mul_right hMpos)
    refine le_antisymm ?_ le_add_self
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := (hnorm.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).1 hz
    exact hzy.trans (hpr hM1_lt ((Ordinal.isNormal_mul_right hMpos).strictMono hy))
  calc lhVal α * α ^ (ω : O) + lhVal α * ω + lhVal α + 1 + lhVal α * ω
      = lhVal α * α ^ (ω : O) + lhVal α * ω + ((lhVal α + 1) + lhVal α * ω) := by
          simp only [add_assoc]
    _ = lhVal α * α ^ (ω : O) + (lhVal α * ω + lhVal α * ω) := by
          rw [habsorb, add_assoc]
    _ = lhVal α * α ^ (ω : O) + lhVal α * ω * (2 : O) := by
          rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]

/-- **Sharpness of the `ω`-power scaling law:** for every epsilon ordinal `α < A`,
`lhVal α * (α ^ ω + ω) < kappaVal R (α * (α ^ ω + ω))` strictly. -/
theorem lhVal_mul_composite_lt_kappaVal (hR : presents (· ≤ 2) false R)
    {α : O} (hαA : α < A) (hαep : (ω : O) ^ α = α) :
    lhVal α * (α ^ (ω : O) + ω) < kappaVal R (α * (α ^ (ω : O) + ω)) := by
  rw [kappaVal_mul_composite_eq hR hαA hαep, mul_add]
  have hMpos : (0 : O) < lhVal α := (eps_props hαep).2.1.trans_le (le_lhVal hαA)
  have hMω_pos : (0 : O) < lhVal α * ω := mul_pos hMpos Ordinal.omega0_pos
  apply (add_lt_add_iff_left _).2
  simpa using (Ordinal.isNormal_mul_right hMω_pos).strictMono (show (1 : O) < 2 by norm_num)

end CompositeLimitSharpness

/-! ### 6. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1Checks

private def nOm1 : ONote := ONote.omega
private def nOm1_end : ONote := ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1)
private def nOmOm : ONote := ONote.oadd ONote.omega 1 ONote.zero
private def nOmOm_end : ONote :=
  ONote.oadd ONote.omega 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1))
private def nOmOm1 : ONote := ONote.oadd (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1)) 1 ONote.zero
private def nOmOm1_end : ONote :=
  ONote.oadd (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1)) 1
    (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 2))

/-- Below `ε₀`, `endpoint ω = ω + 1`, `endpoint (ω^ω) = ω^ω + ω + 1 = ω^ω + endpoint ω`,
and `endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2 = ω^(ω + 1) + endpoint (ω + 1)`,
illustrating `lh(κ_{ω^β}) = κ_{ω^β} + lh(κ_β)` (`secondRecurrence_lhVal`). -/
theorem r1calc_second_recurrence_samples :
    R1Calculator.endpoint nOm1 = nOm1_end ∧
      R1Calculator.endpoint nOmOm = nOmOm_end ∧
      R1Calculator.endpoint nOmOm1 = nOmOm1_end ∧
      R1Calculator.intervalCheck ⟨nOm1, by decide⟩ ⟨nOm1_end, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nOmOm, by decide⟩ ⟨nOmOm_end, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nOmOm1, by decide⟩ ⟨nOmOm1_end, by decide⟩ = true := by
  decide

end R1Checks

#print axioms isPrincipal_add_mul_opow
#print axioms mul_eps_eq_opow_succ_log
#print axioms omega_add_one_mul_opow
#print axioms band_power_law_joint
#print axioms lhVal_lt_mul_opow_sub
#print axioms kappaVal_opow_eq_lhVal_mul_opow_sub
#print axioms lhVal_opow_eq_lhVal_mul_opow_sub_add
#print axioms kappaVal_mul_opow_eq
#print axioms stops_lhVal_mul_opow
#print axioms kappaVal_nextEps_eq_lhVal_mul_nextEps
#print axioms kappaVal_nextEps_nativeChainIndex_eq_mul
#print axioms iSup_chainValue_mul_nextEps_eq_coreBound
#print axioms kappaVal_alpha1_mul_opow_eq
#print axioms kappaVal_alpha1_mul_opow_nat_eq
#print axioms kappaVal_alpha1_mul_opow_omega_eq
#print axioms kappaVal_alpha1_opow_nat_eq
#print axioms kappaVal_alpha1_opow_omega_eq
#print axioms kappaVal_alpha1Plus_eq_sq
#print axioms lhVal_eps_opow_omega_eq
#print axioms kappaVal_mul_composite_eq
#print axioms lhVal_mul_composite_lt_kappaVal
#print axioms r1calc_second_recurrence_samples

end LogicUnity.CrossRepo.HeightStopsBandPowerLaw
