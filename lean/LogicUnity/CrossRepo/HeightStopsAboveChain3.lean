import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.HeightRichChainUpper
import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
import LogicUnity.CrossRepo.AnswerCoreChainFixed
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): Unconditional Native `Stops` Strictly Above `chainValue 3`,
Exact `κ(α₁ · ω) = α₁⁺ · ω²`, and Quadratic Lower Bound `α₁⁺ · α₁⁺ ≤ κ(α₁⁺)`

Advances `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, `Stops` priority) unconditionally in ZFC
for every pure-`R₂` presentation `hR : presents (· ≤ 2) false R`:

1. **Global `Stops` for all limit `κ`-values and hard-wall shifts:**
   - Every `kappaVal R β` (`β < A`) satisfies `Min1 (R 1)` and `OpenWall R`.
   - Every limit `β < A` (`Order.IsSuccLimit β`) yields a limit ordinal `kappaVal R β < coreBound`
     satisfying `Min1 (R 1)`, `OpenWall R`, and `RoadmapHeight.Stops R`.
   - Every hard-wall shift `H + L` (`HardWall R H`, `Order.IsSuccLimit L`, `Stops R L`) satisfies
     `Min1 (R 1)`, `OpenWall R`, `RoadmapHeight.Stops R`, and `H + L ≤ coreBound`.
2. **Exact multiplicative scaling of `kappaVal` and `lhVal`:**
   - For every `0 < α < A`: `kappaVal R (α * ω) = lhVal α * ω`, giving an explicit closed-form
     `Stops` point strictly above `lhVal α`.
   - For every `0 < α < A` and limit `γ` with `α * γ < A`: `lhVal α * γ ≤ kappaVal R (α * γ)`.
   - For every `0 < α < A` and epsilon ordinal `E < A` with `α < E`:
     `lhVal α * E ≤ kappaVal R E` (and `Stops R (kappaVal R E)`).
3. **Unconditional native `Stops` strictly above `chainValue 3`:**
   With `a1 := nativeChainIndex 1`, `a1Plus := nextEps a1`, `a1Plus2 := nextEps a1Plus`,
   `chainValue 3 = lhVal a1 = a1Plus * (ω + 1)`:
   - Exact finite-multiple hard walls
     `lhVal (a1 * (n + 1)) = chainValue 3 * (n + 1) = a1Plus * (ω * (n + 1) + 1)`
     and shifted `Stops` points `chainValue 3 * (n + 1) + a1`.
   - Exact closed-form `Stops` point strictly above `chainValue 3`:
     `kappaVal R (a1 * ω) = chainValue 3 * ω = a1Plus * ω ^ (2 : O)`,
     with `chainValue 3 < a1Plus * ω ^ (2 : O) < a1Plus2 < A` and `Stops R (a1Plus * ω ^ (2 : O))`.
   - Finite-power tower `a1Plus * ω ^ (k + 2) ≤ kappaVal R (a1 * ω ^ (k + 1))` and
     `a1Plus * ω ^ ω ≤ kappaVal R (a1 * ω ^ ω)` (all `Stops R`).
   - Sharp quadratic lower bound
     `chainValue 3 < a1Plus * ω ^ (2 : O) < a1Plus * a1Plus ≤ kappaVal R a1Plus < coreBound`
     with `Stops R (kappaVal R a1Plus)`.
4. **All-level cofinal `Stops` family `chainValue (d + 2) * ω` and `nextEps` jumps:**
   For every `d : ℕ`, `kappaVal R (nativeChainIndex d * ω) = chainValue (d + 2) * ω` satisfies
   `Stops R`, strictly dominates `chainValue (d + 2)`, and `⨆ d, chainValue (d + 2) * ω = coreBound`;
   moreover `chainValue (d + 2) * nextEps (nativeChainIndex d) ≤ kappaVal R (nextEps (nativeChainIndex d))`.
5. **`R1Calculator` `< ε₀` kernel checks (`by decide`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.HeightStopsAboveChain3

open Classical Ordinal OriginalProblems.Patterns
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A)
open LogicUnity.CrossRepo.DotWilkenHeight
  (nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex terminal_data_for_native_chain)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 root root_mem root_le_of laws canonical_hardWall)
open LogicUnity.CrossRepo.RnKappaRecursion
  (lhVal kappaVal lhVal_add kappaVal_add kappaVal_limit iSup_lhVal_eq_kappaVal_limit
   lhVal_strictMono kappaVal_strictMono kappaVal_le_lhVal lhVal_lt_kappaVal_of_lt
   lhVal_lt_coreBound kappaVal_lt_coreBound kappaVal_eq_root_lhVal
   min1_add_iff_of_hardWall lhVal_mem lhVal_zero)
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (canonicalAnswer_two_add_indecomp)
open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex_lt_answer)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
  (canonicalAnswer_two_mul_lt canonicalAnswer_two_mul_opow_lt
   canonicalAnswer_two_mul_opow_omega_lt lhVal_mul_nat_eq lhVal_mul_le)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_of_min1_of_isSuccLimit stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (nativeChainIndex_strictMono lhVal_nativeChainIndex)
open LogicUnity.CrossRepo.NativeMuFirstLevel
  (nativeChainIndex_one_isLeast_mu kappa_nativeChainIndex_one_fixed
   chainValue_three eps_principal eps_limit nextEps_pos)
open scoped Ordinal

/-! ### Auxiliary pure ordinal arithmetic lemmas -/

private theorem omega0_lt_A : (ω : O) < A := by
  have hP : (ε_ 0 : O) < A := by
    rw [← RnIndexCalibration.valueIndex_P]
    exact valueIndex_lt_answer RnIndexCalibration.Pv
  have hω : (ω : O) < ε_ 0 := by
    rw [Ordinal.lt_epsilon_zero]
    refine ⟨3, ?_⟩
    change (ω : O) < ω ^ (ω ^ (ω ^ (0 : O)))
    rw [Ordinal.opow_zero, Ordinal.opow_one]
    simpa [Ordinal.opow_one] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono Ordinal.one_lt_omega0
  exact hω.trans hP

theorem mul_omega_lt_A {α : O} (hα : α < A) : α * ω < A :=
  canonicalAnswer_two_mul_lt hα omega0_lt_A

private theorem mul_eq_of_lt_eps {α E : O} (hαpos : 0 < α)
    (hEep : (ω : O) ^ E = E) (hαE : α < E) : α * E = E := by
  have hEpos : (0 : O) < E := hαpos.trans hαE
  have hElim : Order.IsSuccLimit E := eps_limit hEep hEpos
  refine le_antisymm ?_ (le_mul_of_one_le_left (zero_le (a := E)) (Order.one_le_iff_pos.2 hαpos))
  have hlog : Ordinal.log ω α + 1 < E := by
    have h1 : Ordinal.log ω α < E := (Ordinal.log_le_self ω α).trans_lt hαE
    simpa [Order.succ_eq_add_one] using hElim.succ_lt h1
  have hbound : α < ω ^ (Ordinal.log ω α + 1) :=
    Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
  have hadd : (Ordinal.log ω α + 1) + E = E := by
    apply le_antisymm _ le_add_self
    refine le_of_forall_lt fun z hz => ?_
    obtain ⟨β, hβ, hzb⟩ :=
      ((Ordinal.isNormal_add_right (Ordinal.log ω α + 1)).lt_iff_exists_lt hElim).1 hz
    exact hzb.trans ((eps_principal hEep).1 hlog hβ)
  calc α * E ≤ ω ^ (Ordinal.log ω α + 1) * ω ^ E := by
        rw [hEep]; exact mul_le_mul_left hbound.le _
    _ = ω ^ ((Ordinal.log ω α + 1) + E) := (Ordinal.opow_add ω _ E).symm
    _ = ω ^ E := by rw [hadd]
    _ = E := hEep

private theorem ω_plus_one_mul_nat (n : ℕ) :
    ((ω : O) + 1) * ((n + 1 : ℕ) : O) = ω * ((n + 1 : ℕ) : O) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n + 1 + 1 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 := by norm_cast
    rw [hcast, mul_add, mul_one, ih, add_assoc]
    have h1ω : (1 : O) + ω = ω := Ordinal.one_add_omega0
    calc ω * ((n + 1 : ℕ) : O) + (1 + (ω + 1))
        = ω * ((n + 1 : ℕ) : O) + ((1 + ω) + 1) := by rw [add_assoc]
      _ = ω * ((n + 1 : ℕ) : O) + (ω + 1) := by rw [h1ω]
      _ = (ω * ((n + 1 : ℕ) : O) + ω) + 1 := by rw [add_assoc]
      _ = ω * (((n + 1 : ℕ) : O) + 1) + 1 := by rw [mul_add, mul_one]

private theorem ω_plus_one_mul_ω : ((ω : O) + 1) * ω = ω ^ (2 : O) := by
  have h2 : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  rw [h2]
  have hnorm1 := Ordinal.isNormal_mul_right
    (show (0 : O) < ω + 1 by exact zero_lt_one.trans_le le_add_self)
  apply le_antisymm
  · refine le_of_forall_lt fun z hz => ?_
    obtain ⟨β, hβ, hzb⟩ := (hnorm1.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).1 hz
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hβ
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero] at hzb
      exact False.elim ((not_lt_of_ge (zero_le (a := z))) hzb)
    | succ n =>
      rw [ω_plus_one_mul_nat n] at hzb
      have hle : ω * ((n + 1 : ℕ) : O) + 1 < ω * ((n + 2 : ℕ) : O) := by
        have hcast : ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 := by norm_cast
        rw [hcast, mul_add, mul_one]
        exact (add_lt_add_iff_left _).2 Ordinal.one_lt_omega0
      exact hzb.trans (hle.trans ((mul_lt_mul_iff_right₀ Ordinal.omega0_pos).2
        (Ordinal.natCast_lt_omega0 (n + 2))))
  · exact mul_le_mul_left le_self_add ω

/-! ### Section 1: Global `Stops` for All Limit `κ`-Values and Hard-Wall Shifts -/

section GlobalLimitKappaStops

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- Every `kappaVal R β` (`β < A`) is `≤₁`-minimal. -/
theorem min1_kappaVal {β : O} (hβ : β < A) : Min1 (R 1) (kappaVal R β) := by
  rw [kappaVal_eq_root_lhVal R hβ]
  intro u hu hr
  have h1 : R 1 u (lhVal β) := (laws hR).trans hr (root_mem (laws hR) (lhVal β))
  exact hu.not_ge (root_le_of h1)

/-- Every `kappaVal R β` (`β < A`) is an open wall. -/
theorem openWall_kappaVal {β : O} (hβ : β < A) : OpenWall R (kappaVal R β) :=
  (min1_iff_openWall hR _).1 (min1_kappaVal hR hβ)

/-- For every limit ordinal `β < A`, `kappaVal R β` is a limit ordinal. -/
theorem isSuccLimit_kappaVal_of_isSuccLimit {β : O}
    (hlim : Order.IsSuccLimit β) (hβ : β < A) :
    Order.IsSuccLimit (kappaVal R β) := by
  have hpos : (0 : O) < kappaVal R β := by
    have h0 : (0 : O) < β := hlim.bot_lt
    have hlt := kappaVal_strictMono hR h0 hβ
    exact (zero_le (a := kappaVal R 0)).trans_lt hlt
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
  intro a ha
  have ha' : a < ⨆ ξ : Set.Iio β, kappaVal R ξ.1 := by
    rw [← kappaVal_limit hR hlim hβ]
    exact ha.lt
  haveI : Small.{0} (Set.Iio β) := small_Iio β
  obtain ⟨⟨ξ, hξ⟩, haξ⟩ := Ordinal.lt_iSup_iff.1 ha'
  have hξ1 : ξ + 1 < β := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hξ
  have hlt1 : a + 1 ≤ kappaVal R (ξ + 1) := by
    have hstep : kappaVal R ξ < kappaVal R (ξ + 1) :=
      kappaVal_strictMono hR (lt_add_one ξ) (hξ1.trans hβ)
    exact Order.add_one_le_of_lt (haξ.trans hstep)
  have hlt2 : kappaVal R (ξ + 1) < kappaVal R β :=
    kappaVal_strictMono hR hξ1 hβ
  exact ha.2 (lt_add_one a) (hlt1.trans_lt hlt2)

/-- **Global limit `κ`-`Stops` theorem:** for every limit ordinal `β < A`,
`kappaVal R β` satisfies `Min1 (R 1)`, `OpenWall R`, `RoadmapHeight.Stops R`,
and `kappaVal R β < coreBound`. -/
theorem stops_kappaVal_of_isSuccLimit {β : O}
    (hlim : Order.IsSuccLimit β) (hβ : β < A) :
    Min1 (R 1) (kappaVal R β) ∧
      OpenWall R (kappaVal R β) ∧
      Stops R (kappaVal R β) ∧
      kappaVal R β < coreBound := by
  have hmin := min1_kappaVal hR hβ
  have hopen := openWall_kappaVal hR hβ
  have hlimK := isSuccLimit_kappaVal_of_isSuccLimit hR hlim hβ
  exact ⟨hmin, hopen, stops_of_min1_of_isSuccLimit hR hlimK hmin, kappaVal_lt_coreBound hR hβ⟩

/-- **Hard-wall shift invariance of `Stops`:** adding any limit `Stops` ordinal `L`
above a hard wall `H` yields a `Stops` ordinal `H + L ≤ coreBound`. -/
theorem stops_add_of_hardWall {H L : O}
    (hH : HardWall R H) (hLlim : Order.IsSuccLimit L) (hLS : Stops R L) :
    Min1 (R 1) (H + L) ∧
      OpenWall R (H + L) ∧
      Stops R (H + L) ∧
      H + L ≤ coreBound := by
  have hLpos : (0 : O) < L := hLlim.bot_lt
  have hminL : Min1 (R 1) L := (stops_iff_min1_of_isSuccLimit hR hLlim).1 hLS
  have hminHL : Min1 (R 1) (H + L) := (min1_add_iff_of_hardWall hR hH hLpos).2 hminL
  have hopenHL : OpenWall R (H + L) := (min1_iff_openWall hR _).1 hminHL
  have hlimHL : Order.IsSuccLimit (H + L) := Ordinal.isSuccLimit_add H hLlim
  have hSHL : Stops R (H + L) := stops_of_min1_of_isSuccLimit hR hlimHL hminHL
  exact ⟨hminHL, hopenHL, hSHL, stops_upper hR (H + L) hSHL⟩

/-- For any `α < A` and limit `ξ < A`, `kappaVal R (α + ξ) = lhVal α + kappaVal R ξ`
is a `Stops` point strictly below `coreBound`. -/
theorem kappaVal_add_stops {α ξ : O}
    (hα : α < A) (hξlim : Order.IsSuccLimit ξ) (hξ : ξ < A) :
    kappaVal R (α + ξ) = lhVal α + kappaVal R ξ ∧
      Stops R (lhVal α + kappaVal R ξ) ∧
      lhVal α + kappaVal R ξ < coreBound := by
  have hsum_lt : α + ξ < A := by
    calc α + ξ < α + A := (add_lt_add_iff_left α).2 hξ
      _ = A := canonicalAnswer_two_add_indecomp hα
  have hsum_lim : Order.IsSuccLimit (α + ξ) := Ordinal.isSuccLimit_add α hξlim
  have heq : kappaVal R (α + ξ) = lhVal α + kappaVal R ξ :=
    kappaVal_add hR hα hξ hξlim.bot_lt
  have hS := stops_kappaVal_of_isSuccLimit hR hsum_lim hsum_lt
  rw [heq] at hS
  exact ⟨heq, hS.2.2.1, hS.2.2.2⟩

/-- `A = canonicalAnswer 2` is closed under `nextEps`. -/
theorem nextEps_lt_A {x : O} (hx : x < A) : nextEps x < A := by
  rw [← iSup_nativeChainIndex] at hx
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  have hlt : x < nativeChainIndex (n + 1) :=
    hn.trans (nativeChainIndex_strictMono (Nat.lt_succ_self n))
  have hep : (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  exact (nextEps_le_of_lt_eps hlt hep).trans_lt (nativeChainIndex_lt_A (n + 1))

end GlobalLimitKappaStops

/-! ### Section 2: Exact Multiplicative Scaling of `kappaVal` and `lhVal` -/

section MultiplicativeScaling

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- **Exact `α · ω` scaling of `kappaVal`:** for every `0 < α < A`,
`kappaVal R (α * ω) = lhVal α * ω`. -/
theorem kappaVal_mul_omega_eq {α : O} (hαpos : 0 < α) (hα : α < A) :
    kappaVal R (α * ω) = lhVal α * ω := by
  have hαω : α * ω < A := mul_omega_lt_A hα
  have hlim : Order.IsSuccLimit (α * ω) :=
    Ordinal.isSuccLimit_mul_right hαpos Ordinal.isSuccLimit_omega0
  rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hαω]
  haveI : Small.{0} (Set.Iio (α * ω)) := small_Iio (α * ω)
  have hlhpos : 0 < lhVal α := by
    rw [← lhVal_zero]
    exact lhVal_strictMono hαpos hα
  apply le_antisymm
  · refine ciSup_le' fun ξ => ?_
    have hdiv : ξ.1 / α < ω := (Ordinal.lt_mul_iff_div_lt hαpos.ne').1 ξ.2
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv
    have hlt_n : ξ.1 < α * ((n + 1 : ℕ) : O) := by
      have h1 : ξ.1 < α * (ξ.1 / α + 1) := Ordinal.lt_mul_succ_div ξ.1 hαpos.ne'
      rw [hn] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hαn : α * ((n + 1 : ℕ) : O) < A :=
      canonicalAnswer_two_mul_lt hα ((Ordinal.natCast_lt_omega0 (n + 1)).trans omega0_lt_A)
    have h1 : lhVal ξ.1 ≤ lhVal (α * ((n + 1 : ℕ) : O)) := (lhVal_strictMono hlt_n hαn).le
    rw [lhVal_mul_nat_eq hα (n + 1)] at h1
    exact h1.trans ((mul_lt_mul_iff_right₀ hlhpos).2 (Ordinal.natCast_lt_omega0 (n + 1))).le
  · refine le_of_forall_lt fun z hz => ?_
    have hdiv : z / lhVal α < ω := (Ordinal.lt_mul_iff_div_lt hlhpos.ne').1 hz
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv
    have hlt_n : z < lhVal α * ((n + 1 : ℕ) : O) := by
      have h1 : z < lhVal α * (z / lhVal α + 1) := Ordinal.lt_mul_succ_div z hlhpos.ne'
      rw [hn] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hlt : α * ((n + 1 : ℕ) : O) < α * ω :=
      (mul_lt_mul_iff_right₀ hαpos).2 (Ordinal.natCast_lt_omega0 (n + 1))
    have h1 : lhVal α * ((n + 1 : ℕ) : O) = lhVal (α * ((n + 1 : ℕ) : O)) :=
      (lhVal_mul_nat_eq hα (n + 1)).symm
    exact (hlt_n.trans_eq h1).trans_le
      (le_ciSup Ordinal.bddAbove_of_small (⟨α * ((n + 1 : ℕ) : O), hlt⟩ : Set.Iio (α * ω)))

/-- For every `0 < α < A`, `lhVal α * ω` is an explicit closed-form `Stops` point
strictly above `lhVal α` and strictly below `coreBound`. -/
theorem stops_lhVal_mul_omega {α : O} (hαpos : 0 < α) (hα : α < A) :
    lhVal α < lhVal α * ω ∧
      Min1 (R 1) (lhVal α * ω) ∧
      OpenWall R (lhVal α * ω) ∧
      Stops R (lhVal α * ω) ∧
      lhVal α * ω < coreBound := by
  have hαω : α * ω < A := mul_omega_lt_A hα
  have hlim : Order.IsSuccLimit (α * ω) :=
    Ordinal.isSuccLimit_mul_right hαpos Ordinal.isSuccLimit_omega0
  have hlhpos : 0 < lhVal α := by
    rw [← lhVal_zero]
    exact lhVal_strictMono hαpos hα
  have hlt : lhVal α < lhVal α * ω := by
    simpa [mul_one] using (mul_lt_mul_iff_right₀ hlhpos).2 Ordinal.one_lt_omega0
  have hS := stops_kappaVal_of_isSuccLimit hR hlim hαω
  rw [kappaVal_mul_omega_eq hR hαpos hα] at hS
  exact ⟨hlt, hS⟩

/-- **General limit multiplicative lower bound:** for `0 < α < A` and any limit ordinal `γ`
with `α * γ < A`, `lhVal α * γ ≤ kappaVal R (α * γ)`. -/
theorem kappaVal_mul_limit_ge {α γ : O} (hαpos : 0 < α) (hα : α < A)
    (hγlim : Order.IsSuccLimit γ) (hαγ : α * γ < A) :
    lhVal α * γ ≤ kappaVal R (α * γ) := by
  have hlim : Order.IsSuccLimit (α * γ) :=
    Ordinal.isSuccLimit_mul_right hαpos hγlim
  rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hαγ]
  haveI : Small.{0} (Set.Iio (α * γ)) := small_Iio (α * γ)
  have hlhpos : 0 < lhVal α := by
    rw [← lhVal_zero]
    exact lhVal_strictMono hαpos hα
  refine le_of_forall_lt fun z hz => ?_
  have hdiv : z / lhVal α < γ := (Ordinal.lt_mul_iff_div_lt hlhpos.ne').1 hz
  have hsucc : z / lhVal α + 1 < γ := by
    simpa [Order.succ_eq_add_one] using hγlim.succ_lt hdiv
  have hzlt : z < lhVal α * (z / lhVal α + 1) := Ordinal.lt_mul_succ_div z hlhpos.ne'
  have hlt : α * (z / lhVal α + 1) < α * γ := (mul_lt_mul_iff_right₀ hαpos).2 hsucc
  have hfac_lt : z / lhVal α + 1 < A :=
    (le_mul_of_one_le_left (zero_le (a := z / lhVal α + 1)) (Order.one_le_iff_pos.2 hαpos)).trans_lt
      (hlt.trans hαγ)
  have hle : lhVal α * (z / lhVal α + 1) ≤ lhVal (α * (z / lhVal α + 1)) :=
    lhVal_mul_le hα hfac_lt
  exact (hzlt.trans_le hle).trans_le
    (le_ciSup Ordinal.bddAbove_of_small (⟨α * (z / lhVal α + 1), hlt⟩ : Set.Iio (α * γ)))

/-- **Epsilon-index multiplication jump:** for any `0 < α < A` and any epsilon ordinal `E < A`
with `α < E`, `lhVal α * E ≤ kappaVal R E` (and `Stops R (kappaVal R E)`). -/
theorem lhVal_mul_eps_le_kappaVal {α E : O} (hαpos : 0 < α) (hα : α < A)
    (hE : E < A) (hEep : (ω : O) ^ E = E) (hαE : α < E) :
    lhVal α * E ≤ kappaVal R E ∧ Stops R (kappaVal R E) ∧ kappaVal R E < coreBound := by
  have hElim : Order.IsSuccLimit E := eps_limit hEep (hαpos.trans hαE)
  have habs : α * E = E := mul_eq_of_lt_eps hαpos hEep hαE
  have hge := kappaVal_mul_limit_ge hR hαpos hα hElim (habs.symm ▸ hE)
  rw [habs] at hge
  have hS := stops_kappaVal_of_isSuccLimit hR hElim hE
  exact ⟨hge, hS.2.2.1, hS.2.2.2⟩

end MultiplicativeScaling

/-! ### Section 3: Unconditional Native `Stops` Strictly Above `chainValue 3` -/

section StopsAboveChain3

private noncomputable abbrev a1 : O := nativeChainIndex 1
private noncomputable abbrev a1Plus : O := nextEps (nativeChainIndex 1)
private noncomputable abbrev a1Plus2 : O := nextEps (nextEps (nativeChainIndex 1))

private theorem a1_lt_A : a1 < A := nativeChainIndex_lt_A 1

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

private theorem a1_eps : (ω : O) ^ a1 = a1 := (nativeChainIndex_one_isLeast_mu hR).1.2.1

private theorem a1_pos : (0 : O) < a1 := by
  by_contra h0
  have heq : a1 = 0 := le_antisymm (not_lt.1 h0) (zero_le (a := a1))
  have h := a1_eps hR
  rw [heq, Ordinal.opow_zero] at h
  exact one_ne_zero h

/-- **Exact finite-multiple hard walls above `chainValue 3`:** for every `n : ℕ`,
`lhVal (a1 * (n + 1)) = chainValue 3 * (n + 1) = a1Plus * (ω * (n + 1) + 1)` is a `HardWall R`. -/
theorem lhVal_nativeChainIndex_one_mul_nat (n : ℕ) :
    lhVal (a1 * ((n + 1 : ℕ) : O)) = chainValue 3 * ((n + 1 : ℕ) : O) ∧
      chainValue 3 * ((n + 1 : ℕ) : O) = a1Plus * (ω * ((n + 1 : ℕ) : O) + 1) ∧
      HardWall R (chainValue 3 * ((n + 1 : ℕ) : O)) := by
  have h1 : lhVal (a1 * ((n + 1 : ℕ) : O)) = chainValue 3 * ((n + 1 : ℕ) : O) := by
    rw [lhVal_mul_nat_eq a1_lt_A (n + 1), lhVal_nativeChainIndex 1]
  have h2 : chainValue 3 * ((n + 1 : ℕ) : O) = a1Plus * (ω * ((n + 1 : ℕ) : O) + 1) := by
    rw [chainValue_three hR, mul_assoc, ω_plus_one_mul_nat n]
  have hlt : a1 * ((n + 1 : ℕ) : O) < A :=
    canonicalAnswer_two_mul_lt a1_lt_A ((Ordinal.natCast_lt_omega0 (n + 1)).trans omega0_lt_A)
  have hW : HardWall R (lhVal (a1 * ((n + 1 : ℕ) : O))) :=
    canonical_hardWall hR ⟨lhVal (a1 * ((n + 1 : ℕ) : O)), lhVal_mem hlt⟩
  rw [h1] at hW
  exact ⟨h1, h2, hW⟩

/-- **Shifted `Stops` points at every finite multiple of `chainValue 3`:**
for every `n : ℕ`, `chainValue 3 * (n + 1) + a1 = kappaVal R (a1 * (n + 1) + a1)` is an
unconditional `Stops` point strictly above `chainValue 3`. -/
theorem stops_chainValue_three_mul_nat_add_alpha1 (n : ℕ) :
    kappaVal R (a1 * ((n + 1 : ℕ) : O) + a1) = chainValue 3 * ((n + 1 : ℕ) : O) + a1 ∧
      chainValue 3 < chainValue 3 * ((n + 1 : ℕ) : O) + a1 ∧
      Stops R (chainValue 3 * ((n + 1 : ℕ) : O) + a1) ∧
      chainValue 3 * ((n + 1 : ℕ) : O) + a1 < coreBound := by
  have hαn : a1 * ((n + 1 : ℕ) : O) < A :=
    canonicalAnswer_two_mul_lt a1_lt_A ((Ordinal.natCast_lt_omega0 (n + 1)).trans omega0_lt_A)
  have hα1lim : Order.IsSuccLimit a1 := eps_limit (a1_eps hR) (a1_pos hR)
  have hadd := kappaVal_add_stops hR hαn hα1lim a1_lt_A
  rw [(lhVal_nativeChainIndex_one_mul_nat hR n).1, kappa_nativeChainIndex_one_fixed hR] at hadd
  have hge : chainValue 3 ≤ chainValue 3 * ((n + 1 : ℕ) : O) := by
    have h1 : (1 : O) ≤ ((n + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos n
    simpa [mul_one] using mul_le_mul_right h1 (chainValue 3)
  have hgt : chainValue 3 < chainValue 3 * ((n + 1 : ℕ) : O) + a1 :=
    hge.trans_lt (lt_add_of_pos_right _ (a1_pos hR))
  exact ⟨hadd.1, hgt, hadd.2.1, hadd.2.2⟩

/-- **Exact closed-form `κ`-value strictly above `chainValue 3`:**
`kappaVal R (a1 * ω) = chainValue 3 * ω = a1Plus * ω²`. -/
theorem kappaVal_nativeChainIndex_one_mul_omega :
    kappaVal R (a1 * ω) = chainValue 3 * ω ∧
      chainValue 3 * ω = a1Plus * ω ^ (2 : O) := by
  have h1 : kappaVal R (a1 * ω) = chainValue 3 * ω := by
    rw [kappaVal_mul_omega_eq hR (a1_pos hR) a1_lt_A, lhVal_nativeChainIndex 1]
  have h2 : chainValue 3 * ω = a1Plus * ω ^ (2 : O) := by
    rw [chainValue_three hR, mul_assoc, ω_plus_one_mul_ω]
  exact ⟨h1, h2⟩

/-- **Unconditional closed-form `Stops` point strictly above `chainValue 3`:**
`a1Plus * ω²` lies strictly between `chainValue 3` and `a1Plus2 < A`, and satisfies
`Min1 (R 1)`, `OpenWall R`, `RoadmapHeight.Stops R`, and `< coreBound`. -/
theorem stops_alpha1Plus_mul_omegaSq :
    chainValue 3 < a1Plus * ω ^ (2 : O) ∧
      a1Plus * ω ^ (2 : O) < a1Plus2 ∧
      a1Plus2 < A ∧
      Min1 (R 1) (a1Plus * ω ^ (2 : O)) ∧
      OpenWall R (a1Plus * ω ^ (2 : O)) ∧
      Stops R (a1Plus * ω ^ (2 : O)) ∧
      a1Plus * ω ^ (2 : O) < coreBound := by
  have hS := stops_lhVal_mul_omega hR (a1_pos hR) a1_lt_A
  rw [lhVal_nativeChainIndex 1, (kappaVal_nativeChainIndex_one_mul_omega hR).2] at hS
  have hlt2 : a1Plus * ω ^ (2 : O) < a1Plus2 := by
    have hE2 : (ω : O) ^ a1Plus2 = a1Plus2 := nextEps_isEps a1Plus
    have h1 : a1Plus < a1Plus2 := lt_nextEps a1Plus
    have hmul : a1Plus * ω ^ (2 : O) < ω ^ a1Plus2 := by
      calc a1Plus * ω ^ (2 : O) = ω ^ a1Plus * ω ^ (2 : O) := by rw [nextEps_isEps a1]
        _ = ω ^ (a1Plus + 2) := (Ordinal.opow_add ω a1Plus 2).symm
        _ < ω ^ a1Plus2 := by
            apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
            have hlim := eps_limit hE2 (nextEps_pos a1Plus)
            have h1' : a1Plus + 1 < a1Plus2 := by simpa [Order.succ_eq_add_one] using hlim.succ_lt h1
            have h2' : a1Plus + 1 + 1 < a1Plus2 := by
              simpa [Order.succ_eq_add_one] using hlim.succ_lt h1'
            simpa [add_assoc, show (1 : O) + 1 = 2 by norm_num] using h2'
    exact hE2 ▸ hmul
  have hA2 : a1Plus2 < A := nextEps_lt_A hR (nextEps_lt_A hR a1_lt_A)
  exact ⟨hS.1, hlt2, hA2, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩

/-- **Finite-power tower of `Stops` points above `chainValue 3`:**
for every `k : ℕ`, `a1Plus * ω ^ (k + 2) ≤ kappaVal R (a1 * ω ^ (k + 1))` with `Stops R`. -/
theorem alpha1Plus_mul_opow_le_kappaVal (k : ℕ) :
    a1Plus * ω ^ ((k + 2 : ℕ) : O) ≤ kappaVal R (a1 * ω ^ ((k + 1 : ℕ) : O)) ∧
      Stops R (kappaVal R (a1 * ω ^ ((k + 1 : ℕ) : O))) ∧
      kappaVal R (a1 * ω ^ ((k + 1 : ℕ) : O)) < coreBound := by
  have hk_lt_A : ((k + 1 : ℕ) : O) < A :=
    (Ordinal.natCast_lt_omega0 (k + 1)).trans omega0_lt_A
  have harg_lt : a1 * ω ^ ((k + 1 : ℕ) : O) < A :=
    canonicalAnswer_two_mul_opow_lt a1_lt_A hk_lt_A
  have hlim_pow : Order.IsSuccLimit ((ω : O) ^ ((k + 1 : ℕ) : O)) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (by exact_mod_cast Nat.succ_ne_zero k)
  have hlim_arg : Order.IsSuccLimit (a1 * ω ^ ((k + 1 : ℕ) : O)) :=
    Ordinal.isSuccLimit_mul_right (a1_pos hR) hlim_pow
  have hge := kappaVal_mul_limit_ge hR (a1_pos hR) a1_lt_A hlim_pow harg_lt
  rw [lhVal_nativeChainIndex 1, chainValue_three hR, mul_assoc] at hge
  have hpow_eq : ((ω : O) + 1) * ω ^ ((k + 1 : ℕ) : O) = ω ^ ((k + 2 : ℕ) : O) := by
    have hsplit : (ω : O) ^ ((k + 1 : ℕ) : O) = ω * ω ^ (k : O) := by
      have hcast : ((k + 1 : ℕ) : O) = 1 + (k : O) := by exact_mod_cast Nat.add_comm k 1
      rw [hcast, Ordinal.opow_add, Ordinal.opow_one]
    rw [hsplit, ← mul_assoc, ω_plus_one_mul_ω, ← Ordinal.opow_add]
    congr 1
    have : ((k + 2 : ℕ) : O) = 2 + (k : O) := by exact_mod_cast Nat.add_comm k 2
    exact this.symm
  rw [hpow_eq] at hge
  have hS := stops_kappaVal_of_isSuccLimit hR hlim_arg harg_lt
  exact ⟨hge, hS.2.2.1, hS.2.2.2⟩

/-- **ω-power `Stops` lower bound above `chainValue 3`:**
`a1Plus * ω ^ ω ≤ kappaVal R (a1 * ω ^ ω)` with `Stops R (kappaVal R (a1 * ω ^ ω))`. -/
theorem alpha1Plus_mul_opow_omega_le_kappaVal :
    a1Plus * ω ^ ω ≤ kappaVal R (a1 * ω ^ ω) ∧
      Stops R (kappaVal R (a1 * ω ^ ω)) ∧
      kappaVal R (a1 * ω ^ ω) < coreBound := by
  have harg_lt : a1 * ω ^ ω < A := canonicalAnswer_two_mul_opow_omega_lt a1_lt_A
  have hlim_pow : Order.IsSuccLimit ((ω : O) ^ ω) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 Ordinal.omega0_pos.ne'
  have hlim_arg : Order.IsSuccLimit (a1 * ω ^ ω) :=
    Ordinal.isSuccLimit_mul_right (a1_pos hR) hlim_pow
  have hge := kappaVal_mul_limit_ge hR (a1_pos hR) a1_lt_A hlim_pow harg_lt
  rw [lhVal_nativeChainIndex 1, chainValue_three hR, mul_assoc] at hge
  have hpow_le : (ω : O) ^ ω ≤ ((ω : O) + 1) * ω ^ ω :=
    le_mul_of_one_le_left (zero_le (a := (ω : O) ^ ω)) (Ordinal.one_lt_omega0.le.trans le_self_add)
  have hS := stops_kappaVal_of_isSuccLimit hR hlim_arg harg_lt
  exact ⟨(mul_le_mul_right hpow_le a1Plus).trans hge, hS.2.2.1, hS.2.2.2⟩

/-- **Sharp quadratic lower bound on `kappaVal R a1Plus`:**
`chainValue 3 < a1Plus * ω² < a1Plus * a1Plus ≤ kappaVal R a1Plus < coreBound`,
with `Min1 (R 1)`, `OpenWall R`, and `RoadmapHeight.Stops R` at `kappaVal R a1Plus`. -/
theorem alpha1Plus_sq_le_kappaVal_alpha1Plus :
    chainValue 3 < a1Plus * ω ^ (2 : O) ∧
      a1Plus * ω ^ (2 : O) < a1Plus * a1Plus ∧
      a1Plus * a1Plus ≤ kappaVal R a1Plus ∧
      Min1 (R 1) (kappaVal R a1Plus) ∧
      OpenWall R (kappaVal R a1Plus) ∧
      Stops R (kappaVal R a1Plus) ∧
      kappaVal R a1Plus < coreBound := by
  have hα1p_lt_A : a1Plus < A := nextEps_lt_A hR a1_lt_A
  have hα1p_ep : (ω : O) ^ a1Plus = a1Plus := nextEps_isEps a1
  have hα1p_pos : (0 : O) < a1Plus := nextEps_pos a1
  have hα1p_lim : Order.IsSuccLimit a1Plus := eps_limit hα1p_ep hα1p_pos
  have hjump := lhVal_mul_eps_le_kappaVal hR (a1_pos hR) a1_lt_A hα1p_lt_A hα1p_ep (lt_nextEps a1)
  rw [lhVal_nativeChainIndex 1, chainValue_three hR, mul_assoc] at hjump
  have h1lt : (1 : O) < a1Plus := by
    have h01 : (0 : O) + 1 < a1Plus := by
      simpa [Order.succ_eq_add_one] using hα1p_lim.succ_lt hα1p_pos
    simpa using h01
  have hω_lt : (ω : O) < a1Plus := by
    simpa [Ordinal.opow_one, hα1p_ep] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1lt
  have hω1_abs : ((ω : O) + 1) * a1Plus = a1Plus := by
    have hω1_lt : (ω : O) + 1 < a1Plus := by
      simpa [Order.succ_eq_add_one] using hα1p_lim.succ_lt hω_lt
    exact mul_eq_of_lt_eps (zero_lt_one.trans_le le_add_self) hα1p_ep hω1_lt
  rw [hω1_abs] at hjump
  have hω2_lt : (ω : O) ^ (2 : O) < a1Plus := by
    have h2lt : (2 : O) < a1Plus :=
      (show (2 : O) < ω from by exact_mod_cast Ordinal.natCast_lt_omega0 2).trans hω_lt
    exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h2lt).trans_eq hα1p_ep
  have hsq_gt : a1Plus * ω ^ (2 : O) < a1Plus * a1Plus :=
    (mul_lt_mul_iff_right₀ hα1p_pos).2 hω2_lt
  have hS := stops_kappaVal_of_isSuccLimit hR hα1p_lim hα1p_lt_A
  exact ⟨(stops_alpha1Plus_mul_omegaSq hR).1, hsq_gt, hjump.1,
    hS.1, hS.2.1, hS.2.2.1, hS.2.2.2⟩

end StopsAboveChain3

/-! ### Section 4: All-Level Cofinal `Stops` Family `chainValue (d + 2) * ω` and `nextEps` Jumps -/

section AllLevelCofinalStops

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

private theorem nativeChainIndex_pos (d : ℕ) : 0 < nativeChainIndex d := by
  have h0 : (0 : O) < ε_ 0 := by
    rw [Ordinal.lt_epsilon_zero]
    exact ⟨1, by simp [Ordinal.opow_zero]⟩
  have h0eq : nativeChainIndex 0 = ε_ 0 := HeightRichChainUpper.nativeChainIndex_zero_eq_eps0 hR
  cases d with
  | zero => exact h0eq ▸ h0
  | succ d =>
    exact (h0eq ▸ h0).trans (nativeChainIndex_strictMono (Nat.succ_pos d))

/-- **All-level closed-form `Stops` sequence:** for every `d : ℕ`,
`kappaVal R (nativeChainIndex d * ω) = chainValue (d + 2) * ω` is an explicit `Stops` point
strictly above `chainValue (d + 2)` and strictly below `coreBound`. -/
theorem stops_chainValue_mul_omega (d : ℕ) :
    kappaVal R (nativeChainIndex d * ω) = chainValue (d + 2) * ω ∧
      chainValue (d + 2) < chainValue (d + 2) * ω ∧
      Min1 (R 1) (chainValue (d + 2) * ω) ∧
      OpenWall R (chainValue (d + 2) * ω) ∧
      Stops R (chainValue (d + 2) * ω) ∧
      chainValue (d + 2) * ω < coreBound := by
  have heq : kappaVal R (nativeChainIndex d * ω) = chainValue (d + 2) * ω := by
    rw [kappaVal_mul_omega_eq hR (nativeChainIndex_pos hR d) (nativeChainIndex_lt_A d),
      lhVal_nativeChainIndex d]
  have hS := stops_lhVal_mul_omega hR (nativeChainIndex_pos hR d) (nativeChainIndex_lt_A d)
  rw [lhVal_nativeChainIndex d] at hS
  exact ⟨heq, hS⟩

/-- The explicit closed-form `Stops` sequence `d ↦ chainValue (d + 2) * ω` is cofinal in `coreBound`. -/
theorem iSup_chainValue_mul_omega_eq_coreBound :
    (⨆ d : ℕ, chainValue (d + 2) * ω) = coreBound := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => (stops_chainValue_mul_omega hR d).2.2.2.2.2.le
  · rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
    exact Ordinal.iSup_le fun d =>
      (stops_chainValue_mul_omega hR d).2.1.le.trans
        (Ordinal.le_iSup (fun n : ℕ => chainValue (n + 2) * ω) d)

/-- For every `d : ℕ`, `chainValue (d + 2) * nextEps (nativeChainIndex d) ≤
kappaVal R (nextEps (nativeChainIndex d))`, with `Stops R` at `kappaVal R (nextEps (nativeChainIndex d))`. -/
theorem chainValue_mul_nextEps_le_kappaVal (d : ℕ) :
    chainValue (d + 2) * nextEps (nativeChainIndex d) ≤
        kappaVal R (nextEps (nativeChainIndex d)) ∧
      Stops R (kappaVal R (nextEps (nativeChainIndex d))) ∧
      kappaVal R (nextEps (nativeChainIndex d)) < coreBound := by
  have hE_lt : nextEps (nativeChainIndex d) < A := nextEps_lt_A hR (nativeChainIndex_lt_A d)
  have hjump := lhVal_mul_eps_le_kappaVal hR (nativeChainIndex_pos hR d) (nativeChainIndex_lt_A d)
    hE_lt (nextEps_isEps _) (lt_nextEps _)
  rw [lhVal_nativeChainIndex d] at hjump
  exact hjump

end AllLevelCofinalStops

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) and `#print axioms` -/

section R1Checks

private def nOm2 : ONote := ONote.oadd (ONote.ofNat 2) 1 ONote.zero
private def nOm2_mul2 : ONote := ONote.oadd (ONote.ofNat 2) 2 ONote.zero
private def nOm2_end : ONote := ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2)
private def nOm2_mul2_end : ONote := ONote.oadd (ONote.ofNat 2) 2 (ONote.ofNat 2)

private def nOmOm : ONote := ONote.oadd ONote.omega 1 ONote.zero
private def nOmOm_mul2 : ONote := ONote.oadd ONote.omega 2 ONote.zero
private def nOmOm_end : ONote :=
  ONote.oadd ONote.omega 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1))
private def nOmOm_mul2_end : ONote :=
  ONote.oadd ONote.omega 2 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1))

/-- Below `ε₀`, `endpoint (ω^2) = ω^2 + 2` and `endpoint (ω^2 · 2) = ω^2 · 2 + 2 = (ω^2 + 2) · 2`,
illustrating `lhVal (α · 2) = lhVal α · 2`. -/
theorem r1calc_mul_two_omegaSq :
    R1Calculator.endpoint nOm2 = nOm2_end ∧
      R1Calculator.endpoint nOm2_mul2 = nOm2_mul2_end ∧
      R1Calculator.intervalCheck ⟨nOm2, by decide⟩ ⟨nOm2_end, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nOm2_mul2, by decide⟩ ⟨nOm2_mul2_end, by decide⟩ = true := by
  decide

/-- Below `ε₀`, `endpoint (ω^ω) = ω^ω + ω + 1` and
`endpoint (ω^ω · 2) = ω^ω · 2 + ω + 1 = (ω^ω + ω + 1) · 2`. -/
theorem r1calc_mul_two_omegaPowOmega :
    R1Calculator.endpoint nOmOm = nOmOm_end ∧
      R1Calculator.endpoint nOmOm_mul2 = nOmOm_mul2_end ∧
      R1Calculator.intervalCheck ⟨nOmOm, by decide⟩ ⟨nOmOm_end, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nOmOm_mul2, by decide⟩ ⟨nOmOm_mul2_end, by decide⟩ = true := by
  decide

end R1Checks

#print axioms min1_kappaVal
#print axioms openWall_kappaVal
#print axioms isSuccLimit_kappaVal_of_isSuccLimit
#print axioms stops_kappaVal_of_isSuccLimit
#print axioms stops_add_of_hardWall
#print axioms kappaVal_add_stops
#print axioms nextEps_lt_A
#print axioms kappaVal_mul_omega_eq
#print axioms stops_lhVal_mul_omega
#print axioms kappaVal_mul_limit_ge
#print axioms lhVal_mul_eps_le_kappaVal
#print axioms lhVal_nativeChainIndex_one_mul_nat
#print axioms stops_chainValue_three_mul_nat_add_alpha1
#print axioms kappaVal_nativeChainIndex_one_mul_omega
#print axioms stops_alpha1Plus_mul_omegaSq
#print axioms alpha1Plus_mul_opow_le_kappaVal
#print axioms alpha1Plus_mul_opow_omega_le_kappaVal
#print axioms alpha1Plus_sq_le_kappaVal_alpha1Plus
#print axioms stops_chainValue_mul_omega
#print axioms iSup_chainValue_mul_omega_eq_coreBound
#print axioms chainValue_mul_nextEps_le_kappaVal
#print axioms r1calc_mul_two_omegaSq
#print axioms r1calc_mul_two_omegaPowOmega

end LogicUnity.CrossRepo.HeightStopsAboveChain3
