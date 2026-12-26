-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAnswerCoreReduction; 72 of 357 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure

/-! # RnAnswerCoreReduction

7 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnAnswerCoreReduction:
`answer_add_lt`, `lhVal_opow_le`, `kappaVal_eq_self_iff`.
-/

namespace LogicUnity.CrossRepo.RnAnswerCoreReduction

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open Order (IsSuccLimit)

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws

open LogicUnity.CrossRepo.RnKappaIndex

open LogicUnity.CrossRepo.RnKappaIndex (canonical_lt_coreBound)

open LogicUnity.CrossRepo.RnKappaRecursion

open LogicUnity.CrossRepo.RnCarlsonRecurrence

open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure

open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of)

open scoped Ordinal

private abbrev O := Ordinal.{0}

private theorem hW : presents (· ≤ 2) false RnWilken313.rows := RnWilken313.presents_rows

variable {rows : Rows}

theorem answer_add_lt {a b : O} (ha : a < canonicalAnswer 2) (hb : b < canonicalAnswer 2) :
    a + b < canonicalAnswer 2 := by
  calc a + b < a + canonicalAnswer 2 := (add_lt_add_iff_left a).2 hb
    _ = canonicalAnswer 2 := canonicalAnswer_two_add_indecomp ha

private theorem opow_mul_nat_lt {c β : O} (h : c < β) (n : ℕ) :
    (ω : O) ^ c * (n : O) < (ω : O) ^ β :=
  Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 n) h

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

end LogicUnity.CrossRepo.RnAnswerCoreReduction
