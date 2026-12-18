import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.DotCompilerSerialAll

/-!
# `A = C` for pure `R₂`: reduction to the epsilon indices

`A = canonicalAnswer 2` is the number of hard walls below the core, `C = coreBound` is the
core.  `A ≤ C` is known; `A = C` is open in Lean.  This module does not prove it.  It proves
that the whole question sits at the epsilon indices, and records what the top of the core can
and cannot contribute.

* `lhVal_opow_le`: a uniform upper bound for Carlson's second recurrence,
  `lh(κ_{ω^β}) ≤ M · ω^β · 2` whenever `lh(κ_β) ≤ M` and `1 ≤ M`.
* `lhVal_lt_answer_step`: an index that is not an epsilon number cannot be the first one whose
  wall leaves `A`.
* `answer_eq_coreBound_iff_epsilon`: `A = C` iff every epsilon index below `A` has its wall
  below `A`.
* `obstruction`, `answer_ne_coreBound_iff`: `A ≠ C` iff `A` lies inside the `≤₁`-component of
  an epsilon index `α < A`; then `κ_α ≤₁ A` and every earlier wall is below `A`.
* `obstruction_long_reach`: at that index `κ_α = A`, or `κ_α ≤₁ κ_α · x` for all `0 < x < A`.
* `kappaVal_eq_self_iff`, `answer_eq_coreBound_of_fixed_cofinal`: fixed points of `κ`, and
  `A = C` when they are cofinal in `A`.
* `answer_eq_coreBound_iff_codes`: the same question for pattern codes: every code value is
  bounded by the wall index of some code.
* `coreBound_shift_iff`, `coreBound_no_row2`: above `C` the structure is a copy of the
  positive ordinals with `C` added as a bottom for row one and no row-two edge across `C`.
-/

namespace LogicUnity.CrossRepo.RnAnswerCoreReduction

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType_le_coreBound)
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaIndex (canonical_lt_coreBound)
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRecurrence
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of)
open LogicUnity.CrossRepo.DotCompilerSerialAll (asValue)
open scoped Ordinal

private abbrev O := Ordinal.{0}

private theorem hW : presents (· ≤ 2) false RnWilken313.rows := RnWilken313.presents_rows

variable {rows : Rows}

/-! ### 1. Closure of `A` used below -/

theorem answer_add_lt {a b : O} (ha : a < canonicalAnswer 2) (hb : b < canonicalAnswer 2) :
    a + b < canonicalAnswer 2 := by
  calc a + b < a + canonicalAnswer 2 := (add_lt_add_iff_left a).2 hb
    _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp ha

private theorem one_lt_answer : (1 : O) < canonicalAnswer 2 := by
  simpa using nat_lt_canonicalAnswer_two 1

private theorem two_lt_answer : (2 : O) < canonicalAnswer 2 := by
  simpa using nat_lt_canonicalAnswer_two 2

theorem answer_le_coreBound : canonicalAnswer 2 ≤ coreBound := by
  rw [canonicalAnswer_two_eq_unmarkedOrderType]
  exact unmarkedOrderType_le_coreBound

private theorem opow_mul_nat_lt {c β : O} (h : c < β) (n : ℕ) :
    (ω : O) ^ c * (n : O) < (ω : O) ^ β :=
  Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 n) h

/-! ### 2. A uniform bound for the second recurrence -/

/-- If the walls of all smaller powers are at most `M · ω^c · 2`, then `κ_{ω^β} ≤ M · ω^β`. -/
theorem kappaVal_opow_le (hR : presents (· ≤ 2) false rows) {β M : O}
    (hpow : (ω : O) ^ β < canonicalAnswer 2) (hβ0 : β ≠ 0)
    (h : ∀ c < β, lhVal ((ω : O) ^ c) ≤ M * (ω : O) ^ c * 2) :
    kappaVal rows ((ω : O) ^ β) ≤ M * (ω : O) ^ β := by
  have hlim : IsSuccLimit ((ω : O) ^ β) := isSuccLimit_omega0_opow (pos_iff_ne_zero.2 hβ0)
  haveI : Small.{0} (Set.Iio ((ω : O) ^ β)) := small_Iio _
  rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hpow]
  refine Ordinal.iSup_le fun ξ => ?_
  obtain ⟨c, hc, n, hn⟩ := (Ordinal.lt_omega0_opow hβ0).1 ξ.2
  have hcn : (ω : O) ^ c * (n : O) < (ω : O) ^ β := opow_mul_nat_lt hc n
  have hcA : (ω : O) ^ c < canonicalAnswer 2 :=
    ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hc).trans hpow
  calc lhVal ξ.1 ≤ lhVal ((ω : O) ^ c * (n : O)) :=
        (lhVal_strictMono hn (hcn.trans hpow)).le
    _ = lhVal ((ω : O) ^ c) * (n : O) := lhVal_mul_nat_eq hcA n
    _ ≤ M * (ω : O) ^ c * 2 * (n : O) := mul_le_mul_left (h c hc) _
    _ = M * ((ω : O) ^ c * ((2 * n : ℕ) : O)) := by
        rw [Ordinal.natCast_mul, Nat.cast_ofNat, mul_assoc, mul_assoc]
    _ ≤ M * (ω : O) ^ β := mul_le_mul_right (opow_mul_nat_lt hc (2 * n)).le M

/-- **Uniform bound for Carlson's second recurrence.** If `lh(κ_β) ≤ M` and `1 ≤ M`, then
`lh(κ_{ω^β}) ≤ M · ω^β · 2`. -/
theorem lhVal_opow_le {M : O} (hM : 1 ≤ M) :
    ∀ β : O, (ω : O) ^ β < canonicalAnswer 2 → lhVal β ≤ M →
      lhVal ((ω : O) ^ β) ≤ M * (ω : O) ^ β * 2 := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hpow hβM
    have hβA : β < canonicalAnswer 2 :=
      (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans_lt hpow
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [Ordinal.opow_zero, lhVal_one, mul_one]
      calc (1 : O) ≤ M := hM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * 2 := mul_le_mul_right one_le_two M
    · have hκ : kappaVal RnWilken313.rows ((ω : O) ^ β) ≤ M * (ω : O) ^ β :=
        kappaVal_opow_le hW hpow hβ0 fun c hc =>
          ih c hc (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hc).trans hpow)
            ((lhVal_strictMono hc hβA).le.trans hβM)
      have hone : M ≤ M * (ω : O) ^ β := by
        calc M = M * 1 := (mul_one M).symm
          _ ≤ M * (ω : O) ^ β :=
            mul_le_mul_right
              (Order.one_le_iff_ne_zero.2 (Ordinal.opow_pos β Ordinal.omega0_pos).ne') M
      rw [secondRecurrence_lhVal hW β hpow]
      calc kappaVal RnWilken313.rows ((ω : O) ^ β) + lhVal β
          ≤ M * (ω : O) ^ β + M := add_le_add hκ hβM
        _ ≤ M * (ω : O) ^ β + M * (ω : O) ^ β := add_le_add le_rfl hone
        _ = M * (ω : O) ^ β * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]

/-- If the wall of `β` is below `A`, so is the wall of `ω^β`. -/
theorem lhVal_opow_lt_answer {β : O} (hβ : β < canonicalAnswer 2)
    (h : lhVal β < canonicalAnswer 2) : lhVal ((ω : O) ^ β) < canonicalAnswer 2 := by
  have hpow := opow_lt_canonicalAnswer_two hβ
  have hM : lhVal β + 1 < canonicalAnswer 2 := answer_add_lt h one_lt_answer
  refine (lhVal_opow_le (M := lhVal β + 1) le_add_self β hpow le_self_add).trans_lt ?_
  exact canonicalAnswer_two_mul_lt (canonicalAnswer_two_mul_lt hM hpow) two_lt_answer

/-! ### 3. Only epsilon indices can obstruct -/

/-- An index that is not an epsilon number is never the first whose wall leaves `A`. -/
theorem lhVal_lt_answer_step {α : O} (hα : α < canonicalAnswer 2)
    (ih : ∀ ξ < α, lhVal ξ < canonicalAnswer 2) (hne : (ω : O) ^ α ≠ α) :
    lhVal α < canonicalAnswer 2 := by
  rcases eq_or_ne α 0 with rfl | h0
  · rw [lhVal_zero]; exact zero_lt_canonicalAnswer_two
  obtain ⟨γ, β, hαeq, hle⟩ := exists_add_opow_last α (pos_iff_ne_zero.2 h0)
  rcases hle.lt_or_eq with hlt | heq
  · have hγ : γ < α := by
      conv_rhs => rw [hαeq]
      exact lt_add_of_pos_right γ (Ordinal.opow_pos β Ordinal.omega0_pos)
    have hsum : lhVal α = lhVal γ + lhVal ((ω : O) ^ β) := by
      conv_lhs => rw [hαeq]
      exact lhVal_add (hγ.trans hα) (hlt.trans hα)
    rw [hsum]
    exact answer_add_lt (ih γ hγ) (ih _ hlt)
  · have hβle : β ≤ α := by
      rw [← heq]; exact Ordinal.right_le_opow β Ordinal.one_lt_omega0
    have hβα : β < α := by
      refine lt_of_le_of_ne hβle fun hβ => hne ?_
      subst hβ
      exact heq
    rw [← heq]
    exact lhVal_opow_lt_answer (hβα.trans hα) (ih β hβα)

/-- If every epsilon index below `A` has its wall below `A`, then every index does. -/
theorem lhVal_lt_answer_of_epsilon
    (h : ∀ α < canonicalAnswer 2, (ω : O) ^ α = α → lhVal α < canonicalAnswer 2) :
    ∀ α < canonicalAnswer 2, lhVal α < canonicalAnswer 2 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    by_cases he : (ω : O) ^ α = α
    · exact h α hα he
    · exact lhVal_lt_answer_step hα (fun ξ hξ => ih ξ hξ (hξ.trans hα)) he

/-- `A = C` iff the walls of indices below `A` stay below `A`. -/
theorem answer_eq_coreBound_iff_lhVal :
    canonicalAnswer 2 = coreBound ↔
      ∀ α < canonicalAnswer 2, lhVal α < canonicalAnswer 2 := by
  constructor
  · intro h α hα
    have hlt := lhVal_lt_coreBound hα
    rwa [← h] at hlt
  · intro h
    refine le_antisymm answer_le_coreBound ?_
    haveI : Small.{0} (Set.Iio (canonicalAnswer 2)) := small_Iio _
    rw [← iSup_lhVal_eq_coreBound]
    exact Ordinal.iSup_le fun ξ => (h ξ.1 ξ.2).le

/-- **`A = C` iff every epsilon index below `A` has its wall below `A`.** -/
theorem answer_eq_coreBound_iff_epsilon :
    canonicalAnswer 2 = coreBound ↔
      ∀ α < canonicalAnswer 2, (ω : O) ^ α = α → lhVal α < canonicalAnswer 2 :=
  ⟨fun h α hα _ => answer_eq_coreBound_iff_lhVal.1 h α hα,
    fun h => answer_eq_coreBound_iff_lhVal.2 (lhVal_lt_answer_of_epsilon h)⟩

/-- `A = C` iff `κ` maps `A` into `A`. -/
theorem answer_eq_coreBound_iff_kappaVal (hR : presents (· ≤ 2) false rows) :
    canonicalAnswer 2 = coreBound ↔
      ∀ α < canonicalAnswer 2, kappaVal rows α < canonicalAnswer 2 := by
  rw [answer_eq_coreBound_iff_lhVal]
  constructor
  · intro h α hα
    exact (kappaVal_le_lhVal hR hα).trans_lt (h α hα)
  · intro h α hα
    have h1 : α + 1 < canonicalAnswer 2 := answer_add_lt hα one_lt_answer
    exact (lhVal_lt_kappaVal_of_lt hR (lt_add_one α) h1).trans (h _ h1)

/-! ### 4. The obstruction, if there is one -/

/-- **Shape of a failure.** If `A ≠ C`, then `A` lies in the `≤₁`-component of an epsilon
index `α < A`: every earlier wall is below `A`, `κ_α ≤ A ≤ lh(κ_α)`, and `κ_α ≤₁ A`. -/
theorem obstruction (hR : presents (· ≤ 2) false rows) (hne : canonicalAnswer 2 ≠ coreBound) :
    ∃ α < canonicalAnswer 2, (ω : O) ^ α = α ∧
      (∀ ξ < α, lhVal ξ < canonicalAnswer 2) ∧
      kappaVal rows α ≤ canonicalAnswer 2 ∧ canonicalAnswer 2 ≤ lhVal α ∧
      rows 1 (kappaVal rows α) (canonicalAnswer 2) := by
  have hex : ∃ α, α < canonicalAnswer 2 ∧ canonicalAnswer 2 ≤ lhVal α := by
    by_contra hno
    push Not at hno
    exact hne (answer_eq_coreBound_iff_lhVal.2 hno)
  have key : ∀ α : O, α < canonicalAnswer 2 → canonicalAnswer 2 ≤ lhVal α →
      ∃ α' < canonicalAnswer 2, canonicalAnswer 2 ≤ lhVal α' ∧
        ∀ ξ < α', lhVal ξ < canonicalAnswer 2 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα hle
      by_cases hall : ∀ ξ < α, lhVal ξ < canonicalAnswer 2
      · exact ⟨α, hα, hle, hall⟩
      · push Not at hall
        obtain ⟨ξ, hξ, hξle⟩ := hall
        exact ih ξ hξ (hξ.trans hα) hξle
  obtain ⟨α₀, hα₀, hle₀⟩ := hex
  obtain ⟨α, hα, hle, hall⟩ := key α₀ hα₀ hle₀
  have heps : (ω : O) ^ α = α := by
    by_contra hne'
    exact (lhVal_lt_answer_step hα hall hne').not_ge hle
  have hpos : 0 < α := by
    rw [← heps]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hlim : IsSuccLimit α := by
    have h := isSuccLimit_omega0_opow hpos
    rwa [heps] at h
  have hκ : kappaVal rows α ≤ canonicalAnswer 2 := by
    haveI : Small.{0} (Set.Iio α) := small_Iio _
    rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hα]
    exact Ordinal.iSup_le fun ξ => (hall ξ.1 ξ.2).le
  exact ⟨α, hα, heps, hall, hκ, hle,
    (laws hR).between (kappaVal_spec hR hα).2.1.1 hκ hle⟩

/-- **Long reach at the obstruction.** If `A ≠ C`, the obstructing epsilon index `α` has
`κ_α = A`, or `κ_α ≤₁ κ_α · x` for every positive `x < A`. -/
theorem obstruction_long_reach (hR : presents (· ≤ 2) false rows)
    (hne : canonicalAnswer 2 ≠ coreBound) :
    ∃ α < canonicalAnswer 2, (ω : O) ^ α = α ∧ canonicalAnswer 2 ≤ lhVal α ∧
      (kappaVal rows α = canonicalAnswer 2 ∨
        ∀ x < canonicalAnswer 2, 0 < x → rows 1 (kappaVal rows α) (kappaVal rows α * x)) := by
  obtain ⟨α, hα, heps, _, hκ, hle, h1⟩ := obstruction hR hne
  refine ⟨α, hα, heps, hle, ?_⟩
  rcases hκ.lt_or_eq with hlt | heq
  · refine Or.inr fun x hx hx0 => ?_
    have hmul : kappaVal rows α * x < canonicalAnswer 2 := canonicalAnswer_two_mul_lt hlt hx
    have hge : kappaVal rows α ≤ kappaVal rows α * x := by
      calc kappaVal rows α = kappaVal rows α * 1 := (mul_one _).symm
        _ ≤ kappaVal rows α * x := mul_le_mul_right (Order.one_le_iff_pos.2 hx0) _
    exact (laws hR).between h1 hge hmul.le
  · exact Or.inl heq

/-- `A ≠ C` iff some epsilon index below `A` has its wall at or above `A`. -/
theorem answer_ne_coreBound_iff :
    canonicalAnswer 2 ≠ coreBound ↔
      ∃ α < canonicalAnswer 2, (ω : O) ^ α = α ∧ canonicalAnswer 2 ≤ lhVal α := by
  constructor
  · intro hne
    obtain ⟨α, hα, heps, _, _, hle, _⟩ := obstruction hW hne
    exact ⟨α, hα, heps, hle⟩
  · rintro ⟨α, hα, _, hle⟩ h
    exact (answer_eq_coreBound_iff_lhVal.1 h α hα).not_ge hle

/-! ### 5. Fixed points of `κ` -/

/-- A limit index is a fixed point of `κ` iff it is closed under the wall function. -/
theorem kappaVal_eq_self_iff (hR : presents (· ≤ 2) false rows) {ξ : O}
    (hlim : IsSuccLimit ξ) (hξ : ξ < canonicalAnswer 2) :
    kappaVal rows ξ = ξ ↔ ∀ x < ξ, lhVal x < ξ := by
  constructor
  · intro h x hx
    have hlt := lhVal_lt_kappaVal_of_lt hR hx hξ
    rwa [h] at hlt
  · intro h
    refine le_antisymm ?_ (le_kappaVal hR hξ)
    haveI : Small.{0} (Set.Iio ξ) := small_Iio _
    rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hξ]
    exact Ordinal.iSup_le fun x => (h x.1 x.2).le

/-- If the fixed points of `κ` are cofinal in `A`, then `A = C`. -/
theorem answer_eq_coreBound_of_fixed_cofinal (hR : presents (· ≤ 2) false rows)
    (h : ∀ β < canonicalAnswer 2, ∃ ξ < canonicalAnswer 2, β < ξ ∧ kappaVal rows ξ = ξ) :
    canonicalAnswer 2 = coreBound := by
  refine answer_eq_coreBound_iff_lhVal.2 fun α hα => ?_
  obtain ⟨ξ, hξ, hαξ, hfix⟩ := h α hα
  have hlt := lhVal_lt_kappaVal_of_lt hR hαξ hξ
  rw [hfix] at hlt
  exact hlt.trans hξ

/-! ### 6. The same question for pattern codes -/

/-- `A = C` iff every code value is bounded by the wall index of some code. -/
theorem answer_eq_coreBound_iff_codes :
    canonicalAnswer 2 = coreBound ↔
      ∀ c, pattern 2 c → ∃ (c' : ℕ) (hc' : pattern 2 c'),
        canonicalValue 2 c ≤ valueIndex (asValue c' hc') := by
  constructor
  · intro h c hc
    have hlt : canonicalValue 2 c < canonicalAnswer 2 := by
      rw [h]; exact canonical_lt_coreBound (asValue c hc)
    obtain ⟨c', hc', ec⟩ := lhVal_mem hlt
    refine ⟨c', hc', ?_⟩
    have eq : asValue c' hc' = ⟨lhVal (canonicalValue 2 c), lhVal_mem hlt⟩ := Subtype.ext ec
    rw [eq, valueIndex_lhVal hlt]
  · intro h
    refine answer_eq_coreBound_iff_lhVal.2 fun α hα => ?_
    obtain ⟨c, hc, ec⟩ := lhVal_mem hα
    obtain ⟨c', hc', hle⟩ := h c hc
    rw [← ec]
    exact hle.trans_lt (valueIndex_lt_answer _)

/-! ### 7. What the top of the core sees -/

/-- Above `C` the positive offsets carry an exact copy of both rows. -/
theorem coreBound_shift_iff (hR : presents (· ≤ 2) false rows) {a b : O}
    (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (coreBound + a) (coreBound + b) ↔ rows 1 a b) ∧
      (rows 2 (coreBound + a) (coreBound + b) ↔ rows 2 a b) :=
  min1_shift_iff hR (coreBound_min1_of hR) ha hab

/-- No row-two edge crosses `C`. -/
theorem coreBound_no_row2 (hR : presents (· ≤ 2) false rows) {u y : O}
    (hu : u ≤ coreBound) (hy : coreBound < y) : ¬ rows 2 u y :=
  noRow2Across_of_min1 hR (coreBound_min1_of hR) (y - coreBound + 1) u hu y hy (by
    rw [← add_assoc, Ordinal.add_sub_cancel_of_le hy.le]; exact lt_add_one y)

end LogicUnity.CrossRepo.RnAnswerCoreReduction

section AxiomAudit
open LogicUnity.CrossRepo.RnAnswerCoreReduction
#print axioms lhVal_opow_le
#print axioms answer_eq_coreBound_iff_epsilon
#print axioms answer_eq_coreBound_iff_kappaVal
#print axioms obstruction
#print axioms obstruction_long_reach
#print axioms answer_ne_coreBound_iff
#print axioms kappaVal_eq_self_iff
#print axioms answer_eq_coreBound_of_fixed_cofinal
#print axioms answer_eq_coreBound_iff_codes
#print axioms coreBound_shift_iff
#print axioms coreBound_no_row2
end AxiomAudit
