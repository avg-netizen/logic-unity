import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenLower
import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact

/-!
# Unconditional Native Lower Bound Through All Finite-Arity Veblen Ordinals and `SVO`

Combines:
1. Polynomial `EpsilonHull.Code` representations for arbitrary `polyAt a L η`;
2. Direct global `SuccGrid` classification for `relativeWallIndex b (b * polyAt b L η)`
   (without any `b < oneInf stdΩ` hypothesis), plus `DotWilkenBridgeNoAlignedTerminalLimit`
   to obtain the exact native `χ = 1` jump `(ω:O)^(polyAt a L 0 + 1) ≤ muVal R a`;
3. `WilkenBridgeGeneralRoomClimbing`'s `strict_at_succ_code_of_normal_fixed` and
   `strict_at_limit_code_of_normal_fixed` inside a lexicographic well-founded induction on `(L, η)`.

This yields:
- The exact native lower bound
  `(ω:O)^(polyAt a L (limPart η) + (if η < ω ∧ ¬ IsSuccLimit c then 1 else 0) + η % ω) ≤ muVal R a`
  for every finite-arity Veblen ordinal `a = V (ω ^ ·) (L ++ [η]) i ≤ nativeChainIndex 1`
  (with all entries `< a` and `lastNonzero L = some c`);
- Exact match `muBase 1 a ≤ muVal R a` at `i = 0` (`a ≤ nativeChainIndex 1`) and the
  unconditional dichotomy
  `muBase 1 a ≤ muVal R a ∨ (nativeChainIndex 1 < a ∧ muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1))`
  for all ternary Veblen ordinals, all finite-arity Veblen ordinals `< smallVeblenOrdinal`,
  `svoStep (k + 1)`, Ackermann's ordinal `svoStep 2`, and `smallVeblenOrdinal` (`SVO`) itself.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnCarlsonRow2Recurrence (muVal omega0_le_muVal muVal_exists_opow)
open DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A towerID towerID_eq_thetaSup)
open NativeMuFirstLevel (nativeChainIndex_one_data nativeChainIndex_one_isLeast_mu)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open WilkenBridgeGeneralRoomClimbing
  (strict_at_succ_code_of_normal_fixed strict_at_limit_code_of_normal_fixed)
open LogicUnity.CrossRepo.FiniteArityVeblen
  (Sec V LexLt Dom V_normal V_pos V_pad V_zeros V_allzero base_fixes coord_le arg_le
   fixed_point svoStep svo_eq_iSup V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open WilkenBridgeFiniteArityVeblenMu
  (polyAt polyAt_nil polyAt_cons polyAt_add_tail lastNonzero lastNonzero_eq_some_of_head_pos
   finite_arity_veblen_wilken_mu ternary_veblen_wilken_mu svoStep_succ_wilken_mu
   ackermann_wilken_mu svo_isEps svo_wilken_mu)
open HeightThetaSvo (svo_lt_oneInf svo_lt_bigTheta_std_two_three_zero
  bigTheta_std_two_three_zero_lt_thetaSup)
noncomputable section
set_option maxHeartbeats 1200000

/-! ### Section 0: Small Ordinal Helpers -/

private theorem wn : IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
private theorem wp : (0 : O) < (ω : O) ^ (0 : O) := by simp

private theorem strict_step_to_succ_opow {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e : O} (aA : a < A) (E : (ω : O) ^ a = a) (hlt : (ω : O) ^ e < muVal R a) :
    (ω : O) ^ (e + 1) ≤ muVal R a := by
  obtain ⟨β, _, hβ⟩ := muVal_exists_opow hR aA E
  rw [hβ] at hlt ⊢
  exact wn.monotone (Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 hlt))

private theorem sub_opow_log_lt {y : O} (hy : 0 < y) : y - (ω : O) ^ (log ω y) < y := by
  let p : O := (ω : O) ^ (log ω y)
  have hp_pos : 0 < p := opow_pos _ omega0_pos
  have hp_le : p ≤ y := opow_log_le_self ω hy.ne'
  have hlt : y < p * ω := by
    rw [← opow_add_one]
    exact Ordinal.lt_opow_succ_log_self one_lt_omega0 y
  by_contra hge
  push Not at hge
  have hadd : p + y = y := le_antisymm
    (((add_le_add_right hge p).trans_eq (Ordinal.add_sub_cancel_of_le hp_le))) le_add_self
  have hmul : ∀ n : ℕ, p * (n : O) + y = y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, mul_add_one, add_assoc, hadd, ih]
  have hle_w : p * ω ≤ y := by
    rw [(Ordinal.isNormal_mul_right hp_pos).apply_of_isSuccLimit isSuccLimit_omega0]
    refine Ordinal.iSup_le fun z => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 z.2
    rw [hn]
    exact le_self_add.trans (hmul n).le
  exact hlt.not_ge hle_w

private theorem add_natCast_eq_self {x : O} {n : ℕ} (h : x + (n : O) = (n : O)) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at h
    exact ih (Order.succ_injective (by simpa only [Order.succ_eq_add_one] using h))

private theorem limPart_eq_zero_of_lt_omega {η : O} (hη : η < ω) : limPart η = 0 := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hη
  exact add_natCast_eq_self (by simpa only [Ordinal.mod_eq_of_lt hη] using limPart_add_mod (n : O))

private theorem one_add_natCast (m : ℕ) : (1 : O) + (m : O) = ((m + 1 : ℕ) : O) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, ih, ← Nat.cast_succ]

private theorem add_mul_natCast (a : O) (m : ℕ) :
    a + a * (m : O) = a * ((m + 1 : ℕ) : O) := by
  calc
    a + a * (m : O) = a * 1 + a * (m : O) := by rw [mul_one]
    _ = a * (1 + (m : O)) := (mul_add _ _ _).symm
    _ = a * ((m + 1 : ℕ) : O) := by rw [one_add_natCast]

private theorem eps_mul_nat_opow {a : O} (E : (ω : O) ^ a = a) (m : ℕ) :
    (ω : O) ^ (a * (m : O)) = a ^ (m : O) := by
  rw [opow_mul, E]

private theorem isSuccLimit_iff_ne_zero_and_add_one_lt {x : O} :
    IsSuccLimit x ↔ x ≠ 0 ∧ ∀ b < x, b + 1 < x := by
  constructor
  · intro h
    refine ⟨by simpa [bot_eq_zero] using h.ne_bot, fun b hb => ?_⟩
    simpa only [Order.succ_eq_add_one] using h.succ_lt hb
  · rintro ⟨hx0, h⟩
    refine ⟨by simpa [bot_eq_zero] using hx0, fun b hbc => ?_⟩
    exact hbc.2 (lt_add_one b) (h b hbc.1)

private theorem exists_add_one_of_pos_not_limit {c : O} (hc : 0 < c)
    (hlim : ¬ IsSuccLimit c) : ∃ c' : O, c = c' + 1 := by
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt] at hlim
  push Not at hlim
  obtain ⟨b, hbc, hle⟩ := hlim hc.ne'
  exact ⟨b, le_antisymm hle (Order.add_one_le_of_lt hbc)⟩

private theorem isSuccLimit_opow_omega0 {r : O} (hr : 0 < r) :
    IsSuccLimit ((ω : O) ^ r) := by
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt]
  refine ⟨(opow_pos r omega0_pos).ne', fun b hb => ?_⟩
  have h1lt : (1 : O) < (ω : O) ^ r :=
    one_lt_omega0.trans_le (by simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hr))
  exact isPrincipal_add_omega0_opow r hb h1lt

private theorem isSuccLimit_add_iff_right {p c : O} (hc : 0 < c) :
    IsSuccLimit (p + c) ↔ IsSuccLimit c := by
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt, isSuccLimit_iff_ne_zero_and_add_one_lt]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨hc.ne', fun b hb => ?_⟩
    have hlt := h (p + b) ((add_lt_add_iff_left p).2 hb)
    rw [add_assoc] at hlt
    exact (add_lt_add_iff_left p).1 hlt
  · rintro ⟨hc0, h⟩
    refine ⟨fun hz => hc0 (add_eq_zero_iff.1 hz).2, fun b hb => ?_⟩
    rcases lt_or_ge b p with hbp | hpb
    · exact (Order.add_one_le_of_lt hbp).trans_lt (lt_add_of_pos_right p hc)
    · have hsub : b - p < c := by
        have := (Ordinal.add_sub_cancel_of_le hpb).symm ▸ hb
        exact (add_lt_add_iff_left p).1 this
      calc
        b + 1 = p + (b - p) + 1 := by rw [Ordinal.add_sub_cancel_of_le hpb]
        _ = p + ((b - p) + 1) := add_assoc _ _ _
        _ < p + c := (add_lt_add_iff_left p).2 (h (b - p) hsub)

private theorem cnf_last_term {c : O} (hc : 0 < c) :
    ∃ q r : O, r ≤ c ∧ c = q + (ω : O) ^ r ∧ (r = 0 ↔ ¬ IsSuccLimit c) := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    let p : O := (ω : O) ^ (log ω c)
    have hple : p ≤ c := opow_log_le_self ω hc.ne'
    let c₂ : O := c - p
    have hceq : c = p + c₂ := (Ordinal.add_sub_cancel_of_le hple).symm
    by_cases hc₂ : c₂ = 0
    · have hcp : c = p := by rw [hceq, hc₂, add_zero]
      refine ⟨0, log ω c, log_le_self ω c, by rw [zero_add]; exact hcp, ?_⟩
      constructor
      · intro hr0 hlim
        have hc1 : c = 1 := by rw [hcp]; simp [p, hr0]
        rw [hc1, isSuccLimit_iff_ne_zero_and_add_one_lt] at hlim
        have := hlim.2 0 zero_lt_one
        rw [zero_add] at this
        exact lt_irrefl _ this
      · intro hnlim
        by_contra hr0
        exact hnlim (hcp ▸ isSuccLimit_opow_omega0 (pos_iff_ne_zero.2 hr0))
    · have hc₂_pos : 0 < c₂ := pos_iff_ne_zero.2 hc₂
      have hc₂_lt : c₂ < c := sub_opow_log_lt hc
      obtain ⟨q, r, hrc₂, hqeq, hiff⟩ := ih c₂ hc₂_lt hc₂_pos
      refine ⟨p + q, r, hrc₂.trans hc₂_lt.le, by rw [hceq, hqeq, add_assoc], ?_⟩
      rw [hiff, hceq, isSuccLimit_add_iff_right hc₂_pos]

private theorem eps_principal_add {a : O} (E : (ω : O) ^ a = a) : IsPrincipal (· + ·) a := by
  rw [← E]
  exact isPrincipal_add_omega0_opow a

private theorem omega_lt_eps {a : O} (E : (ω : O) ^ a = a) : (ω : O) < a := by
  calc
    (ω : O) = (ω : O) ^ (1 : O) := (opow_one _).symm
    _ < (ω : O) ^ a := wn.strictMono (admissible_epsilon E).1
    _ = a := E

private theorem isSuccLimit_eps {a : O} (E : (ω : O) ^ a = a) : IsSuccLimit a := by
  rw [← E]
  exact isSuccLimit_opow_omega0 (admissible_epsilon E).1.pos

/-! ### Section 1: Polynomial `EpsilonHull.Code` Representation -/

/-- `markAdd m r` represents `a * m + atBase a r` at any epsilon base `a`. -/
def markAdd : ℕ → Code → Code
  | 0, r => r
  | m + 1, r => .cons .mark (markAdd m r)

theorem markAdd_eval {a : O} (E : (ω : O) ^ a = a) (m : ℕ) (r : Code) :
    atBase a (markAdd m r) = a * (m : O) + atBase a r := by
  induction m with
  | zero => simp [markAdd]
  | succ m ih =>
    simp only [markAdd, atBase, E, ih]
    rw [← add_assoc, add_mul_natCast]

theorem markAdd_high (m : ℕ) (r : Code) : high (markAdd (m + 1) r) := by
  trivial

theorem markAdd_head (m : ℕ) (r : Code) : head (markAdd (m + 1) r) = .mark := rfl

theorem markAdd_fits {a k : O} (m : ℕ) {α : O} (hα : α < k) :
    Fits a k (markAdd m (.low α)) := by
  induction m with
  | zero => exact .low hα
  | succ m ih =>
    refine .cons .mark ih trivial ?_
    intro hr
    cases m with
    | zero => exact False.elim hr
    | succ m' => simp [markAdd_head]

/-- `cnfMulCode m c rest` represents `a^(m + 1) * c + atBase a rest` by decomposing `c`
in Cantor normal form. -/
def cnfMulCode (m : ℕ) (c : O) (rest : Code) : Code :=
  if hc : c = 0 then rest
  else
    let r := log ω c
    let c' := c - (ω : O) ^ r
    have _ : c' < c := sub_opow_log_lt (pos_iff_ne_zero.2 hc)
    .cons (markAdd (m + 1) (.low r)) (cnfMulCode m c' rest)
termination_by c

theorem cnfMulCode_zero (m : ℕ) (rest : Code) : cnfMulCode m 0 rest = rest := by
  rw [cnfMulCode]; simp

theorem cnfMulCode_ne_zero (m : ℕ) {c : O} (hc : c ≠ 0) (rest : Code) :
    cnfMulCode m c rest =
      .cons (markAdd (m + 1) (.low (log ω c))) (cnfMulCode m (c - (ω : O) ^ (log ω c)) rest) := by
  rw [cnfMulCode, dif_neg hc]

theorem cnfMulCode_eval {a : O} (E : (ω : O) ^ a = a) (m : ℕ) (c : O) (rest : Code) :
    atBase a (cnfMulCode m c rest) = a ^ ((m : O) + 1) * c + atBase a rest := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    by_cases hc : c = 0
    · subst hc; rw [cnfMulCode_zero, mul_zero, zero_add]
    · have hcpos : 0 < c := pos_iff_ne_zero.2 hc
      let r := log ω c
      let c' := c - (ω : O) ^ r
      have hc' : c' < c := sub_opow_log_lt hcpos
      rw [cnfMulCode_ne_zero m hc, atBase, markAdd_eval E, atBase, ih c' hc']
      have hpow : (ω : O) ^ (a * ((m + 1 : ℕ) : O) + r) = a ^ ((m : O) + 1) * (ω : O) ^ r := by
        rw [opow_add, eps_mul_nat_opow E, Nat.cast_succ]
      rw [hpow, ← add_assoc, ← mul_add, Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hc)]

theorem cnfMulCode_high_of_ne_zero (m : ℕ) {c : O} (hc : c ≠ 0) (rest : Code) :
    high (cnfMulCode m c rest) := by
  rw [cnfMulCode_ne_zero m hc]; trivial

theorem cnfMulCode_fits_and_head {a k : O} (E : (ω : O) ^ a = a) (ka : k ≤ a)
    (m : ℕ) (c : O) (hc : c < k) (rest : Code) (hrestF : Fits a k rest)
    (hrestH : high rest → atBase a (head rest) < a * ((m + 1 : ℕ) : O)) :
    Fits a k (cnfMulCode m c rest) ∧
      (high (cnfMulCode m c rest) → atBase a (head (cnfMulCode m c rest)) < a * ((m + 2 : ℕ) : O)) := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    by_cases hc0 : c = 0
    · subst hc0
      rw [cnfMulCode_zero]
      refine ⟨hrestF, fun hr => (hrestH hr).trans ?_⟩
      have a0 : 0 < a := (admissible_epsilon E).1.pos
      have hlt : ((m + 1 : ℕ) : O) < ((m + 2 : ℕ) : O) := by exact_mod_cast Nat.lt_succ_self (m + 1)
      exact (Ordinal.isNormal_mul_right a0).strictMono hlt
    · have hcpos : 0 < c := pos_iff_ne_zero.2 hc0
      let r := log ω c
      let c' := c - (ω : O) ^ r
      have hc'lt : c' < c := sub_opow_log_lt hcpos
      have hrk : r < k := (log_le_self ω c).trans_lt hc
      have hrec := ih c' hc'lt (hc'lt.trans hc)
      rw [cnfMulCode_ne_zero m hc0]
      refine ⟨.cons (markAdd_fits (m + 1) hrk) hrec.1 (markAdd_high m _) ?_, fun _ => ?_⟩
      · intro hr
        by_cases hc'0 : c' = 0
        · change high (cnfMulCode m c' rest) at hr
          change atBase a (head (cnfMulCode m c' rest)) ≤ _
          rw [hc'0, cnfMulCode_zero] at hr ⊢
          rw [markAdd_eval E, atBase]
          exact (hrestH hr).le.trans le_self_add
        · change atBase a (head (cnfMulCode m c' rest)) ≤ _
          rw [cnfMulCode_ne_zero m hc'0, head, markAdd_eval E, markAdd_eval E, atBase, atBase]
          exact add_le_add_right (Ordinal.log_mono_right ω hc'lt.le) _
      · rw [head, markAdd_eval E, atBase]
        have hra : r < a := hrk.trans_le ka
        calc
          a * ((m + 1 : ℕ) : O) + r < a * ((m + 1 : ℕ) : O) + a := (add_lt_add_iff_left _).2 hra
          _ = a * (((m + 1 : ℕ) : O) + 1) := (mul_add_one _ _).symm
          _ = a * ((m + 2 : ℕ) : O) := by rw [← Nat.cast_succ]

/-- `polyCode L η` represents `polyAt a L η` at any epsilon base `a`. -/
def polyCode : List O → O → Code
  | [], η => .low η
  | c :: l, η => cnfMulCode l.length c (polyCode l η)

theorem polyCode_eval {a : O} (E : (ω : O) ^ a = a) (L : List O) (η : O) :
    atBase a (polyCode L η) = polyAt a L η := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    rw [polyCode, cnfMulCode_eval E, ih, polyAt_cons]

theorem polyCode_fits_and_head {a k : O} (E : (ω : O) ^ a = a) (ka : k ≤ a)
    (L : List O) (η : O) (hL : ∀ x ∈ L, x < k) (hη : η < k) :
    Fits a k (polyCode L η) ∧
      (high (polyCode L η) → atBase a (head (polyCode L η)) < a * ((L.length + 1 : ℕ) : O)) := by
  induction L with
  | nil =>
    exact ⟨.low hη, fun h => False.elim h⟩
  | cons c l ih =>
    have hc : c < k := hL c (by simp)
    have hl : ∀ x ∈ l, x < k := fun x hx => hL x (by simp [hx])
    obtain ⟨hF, hH⟩ := ih hl
    simpa only [polyCode, List.length_cons] using
      cnfMulCode_fits_and_head E ka l.length c hc (polyCode l η) hF hH

theorem polyCode_fits {a k : O} (E : (ω : O) ^ a = a) (ka : k ≤ a)
    (L : List O) (η : O) (hL : ∀ x ∈ L, x < k) (hη : η < k) :
    Fits a k (polyCode L η) :=
  (polyCode_fits_and_head E ka L η hL hη).1

theorem polyCode_high_of_lastNonzero {L : List O} {c : O} (hc : lastNonzero L = some c) (η : O) :
    high (polyCode L η) := by
  induction L generalizing c with
  | nil => simp [lastNonzero] at hc
  | cons d l ih =>
    rw [polyCode]
    by_cases hd : d = 0
    · subst hd
      rw [cnfMulCode_zero]
      simp only [lastNonzero] at hc
      cases hl : lastNonzero l with
      | none => simp [hl] at hc
      | some c' => exact ih hl
    · exact cnfMulCode_high_of_ne_zero l.length hd _

/-- `polyExpCode L η` represents `(ω:O)^(polyAt a L η)`. -/
def polyExpCode (L : List O) (η : O) : Code :=
  .cons (polyCode L η) (.low 0)

theorem polyExpCode_eval {a : O} (E : (ω : O) ^ a = a) (L : List O) (η : O) :
    atBase a (polyExpCode L η) = (ω : O) ^ (polyAt a L η) := by
  simp [polyExpCode, atBase, polyCode_eval E]

theorem polyExpCode_fits {a k : O} (E : (ω : O) ^ a = a) (k0 : 0 < k) (ka : k ≤ a)
    {L : List O} {c : O} (hc : lastNonzero L = some c) (η : O)
    (hL : ∀ x ∈ L, x < k) (hη : η < k) :
    Fits a k (polyExpCode L η) :=
  .cons (polyCode_fits E ka L η hL hη) (.low k0) (polyCode_high_of_lastNonzero hc η)
    (fun h => False.elim h)

/-! ### Section 2: Global `SuccGrid` Classification & Native `χ = 1` Jump -/

private theorem mul_lt_nextEps {b x y : O}
    (hx : x < nextEps b) (hy : y < nextEps b) : x * y < nextEps b := by
  have En := nextEps_isEps b
  have h1 : x * y ≤ (ω : O) ^ (x + y) := by
    calc
      x * y ≤ (ω : O) ^ x * (ω : O) ^ y :=
        mul_le_mul' (Ordinal.right_le_opow x one_lt_omega0) (Ordinal.right_le_opow y one_lt_omega0)
      _ = (ω : O) ^ (x + y) := (opow_add ω x y).symm
  exact h1.trans_lt ((wn.strictMono (eps_principal_add En hx hy)).trans_eq En)

private theorem opow_nat_lt_nextEps {b : O} (m : ℕ) :
    b ^ (m : O) < nextEps b := by
  have hb : b < nextEps b := lt_nextEps b
  have En := nextEps_isEps b
  induction m with
  | zero =>
    rw [Nat.cast_zero, opow_zero]
    exact (admissible_epsilon En).1
  | succ m ih =>
    rw [Nat.cast_succ, opow_add_one]
    exact mul_lt_nextEps ih hb

private theorem polyAt_lt_nextEps {b : O}
    (L : List O) (η : O) (hL : ∀ x ∈ L, x < b) (hη : η < b) :
    polyAt b L η < nextEps b := by
  have hb : b < nextEps b := lt_nextEps b
  have En := nextEps_isEps b
  induction L with
  | nil => exact hη.trans hb
  | cons c l ih =>
    rw [polyAt_cons]
    have hc : c < nextEps b := (hL c (by simp)).trans hb
    have hl : polyAt b l η < nextEps b := ih (fun x hx => hL x (by simp [hx]))
    have hpow : b ^ ((l.length : O) + 1) < nextEps b := by
      rw [← Nat.cast_succ]
      exact opow_nat_lt_nextEps (l.length + 1)
    exact eps_principal_add En (mul_lt_nextEps hpow hc) hl

private theorem mul_polyAt_lt_nextEps {b : O}
    (L : List O) (η : O) (hL : ∀ x ∈ L, x < b) (hη : η < b) :
    b * polyAt b L η < nextEps b :=
  mul_lt_nextEps (lt_nextEps b) (polyAt_lt_nextEps L η hL hη)

private theorem relativeWall_mul_nat {b : O} (E : (ω : O) ^ b = b) (m : ℕ) :
    relativeWallIndex b (b * (m : O)) = b * (m : O) := by
  have hb : b < nextEps b := lt_nextEps b
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact relativeWall_lt_base E (admissible_epsilon E).1.pos
  | succ m ih =>
    have hm : b * (m : O) < nextEps b :=
      mul_lt_nextEps hb ((natCast_lt_omega0 m).trans ((omega_lt_eps E).trans hb))
    rw [Nat.cast_succ, mul_add_one, relativeWall_add_base E hm, ih]

private theorem relativeWall_mul_opow_nat_mul_omega_opow {b : O} (E : (ω : O) ^ b = b)
    (m : ℕ) {r : O} (hr : r < b) :
    relativeWallIndex b (b * (b ^ ((m : O) + 1) * (ω : O) ^ r)) =
      b * (b ^ ((m : O) + 1) * (ω : O) ^ r) + b * ((m + 1 : ℕ) : O) + r := by
  have hb : b < nextEps b := lt_nextEps b
  have h1 : b ^ ((m : O) + 1) * (ω : O) ^ r = (ω : O) ^ (b * ((m + 1 : ℕ) : O) + r) := by
    rw [opow_add ω (b * ((m + 1 : ℕ) : O)) r, eps_mul_nat_opow E (m + 1), Nat.cast_succ]
  have hlt_pow : b ^ ((m : O) + 1) < nextEps b := by
    rw [← Nat.cast_succ]; exact opow_nat_lt_nextEps (m + 1)
  have hlt_wr : (ω : O) ^ r < nextEps b := ((wn.strictMono hr).trans_eq E).trans hb
  have hlt_prod : b * (ω : O) ^ (b * ((m + 1 : ℕ) : O) + r) < nextEps b := by
    rw [← h1]
    exact mul_lt_nextEps hb (mul_lt_nextEps hlt_pow hlt_wr)
  have hbm_lt : b * ((m + 1 : ℕ) : O) < nextEps b :=
    mul_lt_nextEps hb ((natCast_lt_omega0 (m + 1)).trans ((omega_lt_eps E).trans hb))
  rw [h1, relativeWall_principal_grid E hlt_prod,
    relativeWall_add_subbase E hbm_lt hr, relativeWall_mul_nat E (m + 1), ← add_assoc]

private theorem succGrid_relativeWall_monomial_iff {b : O} (E : (ω : O) ^ b = b)
    (m : ℕ) {c : O} (hc0 : 0 < c) (hcb : c < b) :
    SuccGrid b (relativeWallIndex b (b * (b ^ ((m : O) + 1) * c))) ↔ ¬ IsSuccLimit c := by
  have hb : b < nextEps b := lt_nextEps b
  have b0 : 0 < b := (admissible_epsilon E).1.pos
  obtain ⟨q, r, hrc, hceq, hriff⟩ := cnf_last_term hc0
  have hrb : r < b := hrc.trans_lt hcb
  have hsplit : b * (b ^ ((m : O) + 1) * c) =
      b * (b ^ ((m : O) + 1) * q) + b * (b ^ ((m : O) + 1) * (ω : O) ^ r) := by
    rw [hceq, mul_add, mul_add]
  have hlt_pow : b ^ ((m : O) + 1) < nextEps b := by
    rw [← Nat.cast_succ]; exact opow_nat_lt_nextEps (m + 1)
  have hlt_tot : b * (b ^ ((m : O) + 1) * c) < nextEps b :=
    mul_lt_nextEps hb (mul_lt_nextEps hlt_pow (hcb.trans hb))
  rw [hsplit] at hlt_tot ⊢
  rw [relativeWall_add E hlt_tot, relativeWall_mul_opow_nat_mul_omega_opow E m hrb]
  have hterm_ge : b ≤ b * (b ^ ((m : O) + 1) * (ω : O) ^ r) + b * ((m + 1 : ℕ) : O) + r := by
    have hp1 : (1 : O) ≤ b ^ ((m : O) + 1) * (ω : O) ^ r := by
      have hp_pos : (0 : O) < b ^ ((m : O) + 1) * (ω : O) ^ r :=
        mul_pos (opow_pos _ b0) (opow_pos _ omega0_pos)
      exact Order.one_le_iff_pos.2 hp_pos
    calc
      b = b * 1 := (mul_one b).symm
      _ ≤ b * (b ^ ((m : O) + 1) * (ω : O) ^ r) := mul_le_mul_right hp1 b
      _ ≤ b * (b ^ ((m : O) + 1) * (ω : O) ^ r) + b * ((m + 1 : ℕ) : O) := le_self_add
      _ ≤ _ := le_self_add
  rw [succGrid_add_large E hterm_ge]
  rcases eq_zero_or_pos r with rfl | hr0
  · rw [add_zero]
    have hbm_ge : b ≤ b * ((m + 1 : ℕ) : O) := by
      have h1m : (1 : O) ≤ ((m + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos m
      simpa only [mul_one] using mul_le_mul_right h1m b
    rw [succGrid_add_large E hbm_ge]
    refine ⟨fun _ => hriff.1 rfl, fun _ => ⟨(m : O), by rw [Nat.cast_succ]⟩⟩
  · exact ⟨fun h => (not_succGrid_add_small E hr0 hrb h).elim,
      fun h => (hr0.ne' (hriff.2 h)).elim⟩

theorem lastNonzero_split : ∀ (L : List O) {c : O},
    lastNonzero L = some c → ∃ L₁ : List O, ∃ p : ℕ, 0 < c ∧ L = L₁ ++ [c] ++ List.replicate p 0
  | [], _, h => by simp [lastNonzero] at h
  | d :: l, c, h => by
    simp only [lastNonzero] at h
    cases hl : lastNonzero l with
    | some c' =>
      rw [hl] at h
      have hc' : c' = c := Option.some.inj h
      subst hc'
      obtain ⟨L₁, p, hc0, hEq⟩ := lastNonzero_split l hl
      exact ⟨d :: L₁, p, hc0, by rw [hEq]; simp⟩
    | none =>
      rw [hl] at h
      by_cases hd : d = 0
      · simp [hd] at h
      · simp [hd] at h
        subst h
        have hl0 : ∀ x ∈ l, x = 0 := by
          clear hd
          induction l with
          | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
          | cons y ys ih =>
            simp only [lastNonzero] at hl
            cases hys : lastNonzero ys with
            | some _ => simp [hys] at hl
            | none =>
              rw [hys] at hl
              by_cases hy : y = 0
              · intro x hx
                rcases List.mem_cons.1 hx with rfl | hx
                · exact hy
                · exact ih hys x hx
              · simp [hy] at hl
        exact ⟨[], l.length, pos_iff_ne_zero.2 hd, by
          have hrep : l = List.replicate l.length 0 := List.eq_replicate_iff.2 ⟨rfl, hl0⟩
          conv_lhs => rw [hrep]
          simp⟩

private theorem polyAt_replicate_zero (b : O) (p : ℕ) (y : O) :
    polyAt b (List.replicate p 0) y = y := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, polyAt_cons, mul_zero, zero_add, ih]

private theorem polyAt_append (b : O) (L₁ L₂ : List O) (y : O) :
    polyAt b (L₁ ++ L₂) y = polyAt b (L₁ ++ List.replicate L₂.length 0) 0 + polyAt b L₂ y := by
  induction L₁ with
  | nil =>
    simp [polyAt_replicate_zero]
  | cons d l ih =>
    rw [List.cons_append, List.cons_append, polyAt_cons, polyAt_cons,
      List.length_append, List.length_append, List.length_replicate, ih, add_assoc]

theorem polyAt_lastNonzero_split (b : O) (L₁ : List O) (c : O) (p : ℕ) :
    polyAt b (L₁ ++ [c] ++ List.replicate p 0) 0 =
      polyAt b (L₁ ++ List.replicate (p + 1) 0) 0 + b ^ ((p : O) + 1) * c := by
  rw [List.append_assoc, polyAt_append]
  simp only [List.length_cons, List.length_replicate, List.cons_append, List.nil_append,
    polyAt_cons, polyAt_replicate_zero, add_zero]

private theorem polyAt_zero_pos_of_lastNonzero {b : O} (E : (ω : O) ^ b = b)
    {L : List O} {c : O} (hc : lastNonzero L = some c) :
    0 < polyAt b L 0 := by
  obtain ⟨L₁, p, hc0, rfl⟩ := lastNonzero_split L hc
  rw [polyAt_lastNonzero_split]
  have b0 : 0 < b := (admissible_epsilon E).1.pos
  exact (mul_pos (opow_pos _ b0) hc0).trans_le le_add_self

private theorem polyAt_zero_isSuccLimit_of_lastNonzero {b : O} (E : (ω : O) ^ b = b)
    {L : List O} {c : O} (hc : lastNonzero L = some c) :
    IsSuccLimit (polyAt b L 0) := by
  obtain ⟨L₁, p, hc0, rfl⟩ := lastNonzero_split L hc
  rw [polyAt_lastNonzero_split]
  have b0 : 0 < b := (admissible_epsilon E).1.pos
  have hterm_pos : 0 < b ^ ((p : O) + 1) * c := mul_pos (opow_pos _ b0) hc0
  rw [isSuccLimit_add_iff_right hterm_pos]
  have hpow : b ^ ((p : O) + 1) = b ^ (p : O) * b := opow_add_one b (p : O)
  rw [hpow, mul_assoc]
  have hbc_lim : IsSuccLimit (b * c) := by
    have hmul : b * c = (ω : O) ^ b * c := by rw [E]
    obtain ⟨q, r, _, hceq, _⟩ := cnf_last_term hc0
    rw [hceq, mul_add]
    have hr_pos : 0 < b * (ω : O) ^ r := mul_pos b0 (opow_pos _ omega0_pos)
    rw [isSuccLimit_add_iff_right hr_pos, ← E, ← opow_add]
    exact isSuccLimit_opow_omega0 (b0.trans_le le_self_add)
  -- `b^p * (b * c)` is a limit since `b^p > 0` and `b * c` is a limit
  have hbp : 0 < b ^ (p : O) := opow_pos _ b0
  rw [isSuccLimit_iff_ne_zero_and_add_one_lt] at hbc_lim ⊢
  refine ⟨(mul_pos hbp (pos_iff_ne_zero.2 hbc_lim.1)).ne', fun x hx => ?_⟩
  have hq : x / b ^ (p : O) < b * c := (Ordinal.lt_mul_iff_div_lt hbp.ne').1 hx
  have hlt1 : x / b ^ (p : O) + 1 < b * c := hbc_lim.2 _ hq
  have hxlt : x + 1 ≤ b ^ (p : O) * (x / b ^ (p : O) + 1) := by
    have h1 : x < b ^ (p : O) * (x / b ^ (p : O) + 1) := by
      rw [mul_add_one]
      calc
        x = b ^ (p : O) * (x / b ^ (p : O)) + x % b ^ (p : O) := (div_add_mod x _).symm
        _ < b ^ (p : O) * (x / b ^ (p : O)) + b ^ (p : O) :=
          (add_lt_add_iff_left _).2 (Ordinal.mod_lt x hbp.ne')
    exact Order.add_one_le_of_lt h1
  exact hxlt.trans_lt ((Ordinal.isNormal_mul_right hbp).strictMono hlt1)

/-- Global `SuccGrid` classification for `polyAt b L 0` at ANY epsilon base `b`
(no `b < oneInf stdΩ` hypothesis). -/
theorem succGrid_relativeWall_polyAt_zero {b : O} (E : (ω : O) ^ b = b)
    {L : List O} {c : O} (hc : lastNonzero L = some c) (hL : ∀ x ∈ L, x < b) :
    SuccGrid b (relativeWallIndex b (b * polyAt b L 0)) ↔ ¬ IsSuccLimit c := by
  obtain ⟨L₁, p, hc0, rfl⟩ := lastNonzero_split L hc
  have hcb : c < b := hL c (by simp)
  have hlt : b * polyAt b (L₁ ++ [c] ++ List.replicate p 0) 0 < nextEps b :=
    mul_polyAt_lt_nextEps _ 0 hL (admissible_epsilon E).1.pos
  rw [polyAt_lastNonzero_split, mul_add] at hlt ⊢
  rw [relativeWall_add E hlt]
  have b0 : 0 < b := (admissible_epsilon E).1.pos
  have hterm_ge : b ≤ relativeWallIndex b (b * (b ^ ((p : O) + 1) * c)) := by
    have hp1 : (1 : O) ≤ b ^ ((p : O) + 1) * c :=
      Order.one_le_iff_pos.2 (mul_pos (opow_pos _ b0) hc0)
    have h1 : b ≤ b * (b ^ ((p : O) + 1) * c) := by
      simpa only [mul_one] using mul_le_mul_right hp1 b
    -- Use `relativeWall_add` on `cnf_last_term` to show `x ≤ relativeWallIndex b x` for this term
    obtain ⟨q, r, hrc, hceq, _⟩ := cnf_last_term hc0
    have hrb : r < b := hrc.trans_lt hcb
    have hsplit : b * (b ^ ((p : O) + 1) * c) =
        b * (b ^ ((p : O) + 1) * q) + b * (b ^ ((p : O) + 1) * (ω : O) ^ r) := by
      rw [hceq, mul_add, mul_add]
    have hlt_term : b * (b ^ ((p : O) + 1) * c) < nextEps b := le_add_self.trans_lt hlt
    rw [hsplit] at hlt_term ⊢
    rw [relativeWall_add E hlt_term, relativeWall_mul_opow_nat_mul_omega_opow E p hrb]
    have h1r : (1 : O) ≤ b ^ ((p : O) + 1) * (ω : O) ^ r :=
      Order.one_le_iff_pos.2 (mul_pos (opow_pos _ b0) (opow_pos _ omega0_pos))
    calc
      b = b * 1 := (mul_one b).symm
      _ ≤ b * (b ^ ((p : O) + 1) * (ω : O) ^ r) := mul_le_mul_right h1r b
      _ ≤ b * (b ^ ((p : O) + 1) * (ω : O) ^ r) + b * ((p + 1 : ℕ) : O) := le_self_add
      _ ≤ b * (b ^ ((p : O) + 1) * (ω : O) ^ r) + b * ((p + 1 : ℕ) : O) + r := le_self_add
      _ ≤ _ := le_add_self
  rw [succGrid_add_large E hterm_ge]
  exact succGrid_relativeWall_monomial_iff E p hc0 hcb

/-- Global non-`SuccGrid` certificate for `polyAt b L η` whenever `0 < η < b` is a limit ordinal
(no `b < oneInf stdΩ` hypothesis). -/
theorem not_succGrid_relativeWall_polyAt_limit {b : O} (E : (ω : O) ^ b = b)
    (L : List O) {η : O} (hL : ∀ x ∈ L, x < b) (hηb : η < b) (hηlim : IsSuccLimit η) :
    ¬ SuccGrid b (relativeWallIndex b (b * polyAt b L η)) := by
  have hη0 : 0 < η := pos_iff_ne_zero.2 (by simpa [bot_eq_zero] using hηlim.ne_bot)
  obtain ⟨q, r, hrη, hηeq, hriff⟩ := cnf_last_term hη0
  have hr0 : 0 < r := pos_iff_ne_zero.2 (fun h => (hriff.1 h) hηlim)
  have hrb : r < b := hrη.trans_lt hηb
  have hlt : b * polyAt b L η < nextEps b := mul_polyAt_lt_nextEps L η hL hηb
  have hsplit : b * polyAt b L η = (b * polyAt b L 0 + b * q) + b * (ω : O) ^ r := by
    rw [polyAt_add_tail, hηeq, mul_add, mul_add, add_assoc]
  rw [hsplit] at hlt ⊢
  have hlt_r : b * (ω : O) ^ r < nextEps b := le_add_self.trans_lt hlt
  rw [relativeWall_add E hlt, relativeWall_principal_grid E hlt_r,
    relativeWall_lt_base E hrb, ← add_assoc]
  exact not_succGrid_add_small E hr0 hrb

/-- Exact native `χ = 1` jump: whenever `lastNonzero L = some c` with `¬ IsSuccLimit c`,
`a < A` is an epsilon number above all entries of `L`, and `(ω:O)^(polyAt a L 0) ≤ muVal R a`,
the terminal limit obstruction `terminal_limit_no_successor_grid` forces strict exceedance
and hence `(ω:O)^(polyAt a L 0 + 1) ≤ muVal R a`. -/
theorem native_chi_one_jump {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aA : a < A) (E : (ω : O) ^ a = a)
    {L : List O} {c : O} (hc : lastNonzero L = some c) (hnlim : ¬ IsSuccLimit c)
    (hL : ∀ x ∈ L, x < a) (hle : (ω : O) ^ (polyAt a L 0) ≤ muVal R a) :
    (ω : O) ^ (polyAt a L 0 + 1) ≤ muVal R a := by
  refine strict_step_to_succ_opow hR aA E ?_
  refine hle.lt_of_ne ?_
  intro hEq
  have hno := terminal_limit_no_successor_grid hR aA E
    (polyAt_zero_isSuccLimit_of_lastNonzero E hc) hEq
  exact hno ((succGrid_relativeWall_polyAt_zero E hc hL).2 hnlim)

/-! ### Section 3: Lexicographic Well-Founded Induction & General Finite-Arity Native Lower Bound -/

/-- Well-foundedness of `LexLt` on fixed-length ordinal lists. -/
theorem wf_lex_len : ∀ n : ℕ,
    WellFounded (fun (L₁ L₂ : { L : List O // L.length = n }) => LexLt L₁.1 L₂.1)
  | 0 => ⟨fun ⟨L, hL⟩ => Acc.intro _ fun ⟨M, hM⟩ h => by
      cases L <;> cases M <;> simp [LexLt] at h hL hM⟩
  | n + 1 => by
    let f : { L : List O // L.length = n + 1 } → O × { L : List O // L.length = n } :=
      fun ⟨L, hL⟩ =>
        match L, hL with
        | a :: t, h => (a, ⟨t, by simpa using h⟩)
    have hwf : WellFounded (Prod.Lex (· < ·) (fun (L₁ L₂ : { L : List O // L.length = n }) => LexLt L₁.1 L₂.1)) :=
      WellFounded.prod_lex (wellFounded_lt (α := O)) (wf_lex_len n)
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) _) f) ?_ (InvImage.wf f hwf)
    rintro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ h
    cases L₁ with
    | nil => simp at h₁
    | cons a₁ t₁ =>
      cases L₂ with
      | nil => simp at h₂
      | cons a₂ t₂ =>
        rcases h with hlt | ⟨rfl, htail⟩
        · exact Prod.Lex.left _ _ hlt
        · exact Prod.Lex.right _ htail

/-- Target exponent for `V (ω ^ ·) (L ++ [η]) i` matching `WilkenBridgeFiniteArityVeblenMu`. -/
def targetExp (a : O) (L : List O) (η : O) : O :=
  match lastNonzero L with
  | none => η
  | some c =>
    polyAt a L (limPart η) + (if η < ω ∧ ¬ IsSuccLimit c then (1 : O) else 0) + η % ω

private theorem polyAt_le_targetExp (a : O) {L : List O} {c : O} (hc : lastNonzero L = some c)
    (η : O) : polyAt a L η ≤ targetExp a L η := by
  unfold targetExp
  rw [hc]; dsimp only
  by_cases hcond : η < ω ∧ ¬ IsSuccLimit c
  · rw [if_pos hcond, limPart_eq_zero_of_lt_omega hcond.1, Ordinal.mod_eq_of_lt hcond.1]
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hcond.1
    rw [polyAt_add_tail, add_assoc, one_add_natCast]
    exact add_le_add_right (by exact_mod_cast Nat.le_succ n) _
  · rw [if_neg hcond, add_zero, polyAt_add_tail a L (limPart η), add_assoc, limPart_add_mod,
      ← polyAt_add_tail]

private theorem targetExp_eq_polyAt_of_ge_omega (a : O) {L : List O} {c : O}
    (hc : lastNonzero L = some c) {η : O} (hη : ω ≤ η) :
    targetExp a L η = polyAt a L η := by
  unfold targetExp
  rw [hc]; dsimp only
  rw [if_neg (fun h => h.1.not_ge hη), add_zero, polyAt_add_tail, add_assoc,
    limPart_add_mod, ← polyAt_add_tail]

private theorem targetExp_eq_polyAt_of_lt_omega_limit (a : O) {L : List O} {c : O}
    (hc : lastNonzero L = some c) (hlim : IsSuccLimit c) {η : O} (hη : η < ω) :
    targetExp a L η = polyAt a L η := by
  unfold targetExp
  rw [hc]; dsimp only
  rw [if_neg (fun h => h.2 hlim), add_zero, limPart_eq_zero_of_lt_omega hη,
    Ordinal.mod_eq_of_lt hη, ← polyAt_add_tail]

private theorem targetExp_eq_polyAt_succ_of_lt_omega_not_limit (a : O) {L : List O} {c : O}
    (hc : lastNonzero L = some c) (hnlim : ¬ IsSuccLimit c) {η : O} (hη : η < ω) :
    targetExp a L η = polyAt a L (η + 1) := by
  unfold targetExp
  rw [hc]; dsimp only
  rw [if_pos ⟨hη, hnlim⟩, limPart_eq_zero_of_lt_omega hη, Ordinal.mod_eq_of_lt hη]
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hη
  rw [add_assoc, one_add_natCast, Nat.cast_succ, ← polyAt_add_tail]

private theorem targetExp_add_one (a : O) {L : List O} {c : O} (hc : lastNonzero L = some c)
    (ζ : O) : targetExp a L (ζ + 1) = targetExp a L ζ + 1 := by
  rcases lt_or_ge ζ ω with hζ | hζ
  · have hζ1 : ζ + 1 < ω := by
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hζ
      exact_mod_cast natCast_lt_omega0 (n + 1)
    by_cases hlim : IsSuccLimit c
    · rw [targetExp_eq_polyAt_of_lt_omega_limit a hc hlim hζ1,
        targetExp_eq_polyAt_of_lt_omega_limit a hc hlim hζ,
        polyAt_add_tail a L (ζ + 1), polyAt_add_tail a L ζ, add_assoc]
    · rw [targetExp_eq_polyAt_succ_of_lt_omega_not_limit a hc hlim hζ1,
        targetExp_eq_polyAt_succ_of_lt_omega_not_limit a hc hlim hζ,
        polyAt_add_tail a L (ζ + 1 + 1), polyAt_add_tail a L (ζ + 1)]
      simp only [add_assoc]
  · have hζ1 : ω ≤ ζ + 1 := hζ.trans (le_of_lt (lt_add_one ζ))
    rw [targetExp_eq_polyAt_of_ge_omega a hc hζ1, targetExp_eq_polyAt_of_ge_omega a hc hζ,
      polyAt_add_tail a L (ζ + 1), polyAt_add_tail a L ζ, add_assoc]

private theorem V_eps_of_lastNonzero {L : List O} {c : O} (hc : lastNonzero L = some c)
    (η i : O) : (ω : O) ^ (V (ω ^ ·) (L ++ [η]) i) = V (ω ^ ·) (L ++ [η]) i := by
  induction L generalizing c with
  | nil => simp [lastNonzero] at hc
  | cons d l ih =>
    by_cases hd : d = 0
    · subst hd
      have hpad : V (ω ^ ·) ((0 :: l) ++ [η]) i = V (ω ^ ·) (l ++ [η]) i := by
        rw [List.cons_append]
        simpa only [List.replicate_one, List.singleton_append] using
          congrFun (V_pad wn wp 1 (l ++ [η])) i
      rw [hpad]
      simp only [lastNonzero] at hc
      cases hl : lastNonzero l with
      | none => simp [hl] at hc
      | some c' => exact ih hl
    · exact base_fixes wn wp (pos_iff_ne_zero.2 hd) (l ++ [η]) i

private theorem V_allzero_append_singleton {L : List O} (hL : lastNonzero L = none) (η i : O) :
    V (ω ^ ·) (L ++ [η]) i = veblen η i := by
  have hall : ∀ x ∈ L, x = 0 := by
    induction L with
    | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
    | cons d l ih =>
      simp only [lastNonzero] at hL
      cases hl : lastNonzero l with
      | some _ => simp [hl] at hL
      | none =>
        rw [hl] at hL
        by_cases hd : d = 0
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hd
          · exact ih hl x hx
        · simp [hd] at hL
  have hrep : L = List.replicate L.length 0 := List.eq_replicate_iff.2 ⟨rfl, hall⟩
  rw [hrep, V_pad wn wp L.length [η]]
  simp [V, FiniteArityVeblen.sec_zero_len, veblen]

private theorem maxList_lt {L : List O} {a : O} (ha : 0 < a) (hL : ∀ x ∈ L, x < a) :
    L.foldr max 0 < a := by
  induction L with
  | nil => exact ha
  | cons d l ih =>
    exact max_lt (hL d (by simp)) (ih (fun x hx => hL x (by simp [hx])))

private theorem le_maxList {L : List O} {x : O} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons d l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private theorem lexLt_append_left (L₁ : List O) {M₁ M₂ : List O} (h : LexLt M₁ M₂) :
    LexLt (L₁ ++ M₁) (L₁ ++ M₂) := by
  induction L₁ with
  | nil => exact h
  | cons d l ih => exact Or.inr ⟨rfl, ih⟩

private theorem dom_append_left (z : O) (L₁ : List O) {M₁ M₂ : List O} (h : Dom z M₁ M₂) :
    Dom z (L₁ ++ M₁) (L₁ ++ M₂) := by
  induction L₁ with
  | nil => exact h
  | cons d l ih => exact Or.inr ⟨rfl, ih⟩

/-- Main general finite-arity Veblen native lower bound:
for every `L : List O` with `lastNonzero L = some c`, every `η i : O`, if
`a = V (ω ^ ·) (L ++ [η]) i ≤ nativeChainIndex 1` with all entries `< a`, then
`(ω:O)^(polyAt a L (limPart η) + (if η < ω ∧ ¬ IsSuccLimit c then 1 else 0) + η % ω) ≤ muVal R a`. -/
theorem native_finite_arity_veblen_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    (L : List O) (η i : O) {c : O} (hc : lastNonzero L = some c)
    (hL : ∀ x ∈ L, x < V (ω ^ ·) (L ++ [η]) i)
    (hη : η < V (ω ^ ·) (L ++ [η]) i)
    (ah : V (ω ^ ·) (L ++ [η]) i ≤ nativeChainIndex 1) :
    let a := V (ω ^ ·) (L ++ [η]) i
    (ω : O) ^ (polyAt a L (limPart η)
      + (if η < ω ∧ ¬ IsSuccLimit c then (1 : O) else 0) + η % ω) ≤ muVal R a := by
  suffices hmain : ∀ (n : ℕ) (L : { L : List O // L.length = n }) (η i : O)
      {c : O} (_ : lastNonzero L.1 = some c),
      (∀ x ∈ L.1, x < V (ω ^ ·) (L.1 ++ [η]) i) →
      η < V (ω ^ ·) (L.1 ++ [η]) i →
      V (ω ^ ·) (L.1 ++ [η]) i ≤ nativeChainIndex 1 →
      (ω : O) ^ (targetExp (V (ω ^ ·) (L.1 ++ [η]) i) L.1 η) ≤ muVal R (V (ω ^ ·) (L.1 ++ [η]) i) by
    have h := hmain L.length ⟨L, rfl⟩ η i hc hL hη ah
    simpa only [targetExp, hc] using h
  intro n L
  induction L using (wf_lex_len n).induction with
  | h L ihL =>
    intro η
    induction η using Ordinal.limitRecOn with
    | zero =>
      intro i c hc hL h0 ah
      let a := V (ω ^ ·) (L.1 ++ [0]) i
      have E : (ω : O) ^ a = a := V_eps_of_lastNonzero hc 0 i
      have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
      have a1 : 1 < a := (admissible_epsilon E).1
      have a0 : 0 < a := a1.pos
      have aL : IsSuccLimit a := isSuccLimit_eps E
      have hω_le : (ω : O) ≤ muVal R a := omega0_le_muVal hR aA E
      have h1_le : (1 : O) ≤ muVal R a := one_lt_omega0.le.trans hω_le
      obtain ⟨L₁, p, hc0, hLeq⟩ := lastNonzero_split L.1 hc
      have hL₁_lt : ∀ x ∈ L₁, x < a := fun x hx =>
        hL x (by rw [hLeq]; simp [hx])
      have hca : c < a := hL c (by rw [hLeq]; simp)
      -- Helper: any `(L', γ)` with `L'.length = n`, `LexLt L' L.1`, `V (ω^·) (L' ++ [γ]) a = a`,
      -- all entries `< a`, gives `(ω:O)^(polyAt a L' γ) ≤ muVal R a`.
      have hstep : ∀ (L' : List O) (hlen : L'.length = n) (hlex : LexLt L' L.1) (γ : O),
          (∀ x ∈ L', x < a) → γ < a → V (ω ^ ·) (L' ++ [γ]) a = a →
          (ω : O) ^ (polyAt a L' γ) ≤ muVal R a := by
        intro L' hlen hlex γ hL' hγa hfix
        cases hl' : lastNonzero L' with
        | some c' =>
          have hIH := ihL ⟨L', hlen⟩ hlex γ a hl' (by rwa [hfix]) (by rwa [hfix]) (by rwa [hfix])
          rw [hfix] at hIH
          exact ((wn.monotone (polyAt_le_targetExp a hl' γ)).trans hIH)
        | none =>
          have hpoly : polyAt a L' γ = γ := by
            have hall : ∀ x ∈ L', x = 0 := by
              clear hlen hlex hL' hfix
              induction L' with
              | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
              | cons d l ih =>
                simp only [lastNonzero] at hl'
                cases hl : lastNonzero l with
                | some _ => simp [hl] at hl'
                | none =>
                  rw [hl] at hl'
                  by_cases hd : d = 0
                  · intro x hx
                    rcases List.mem_cons.1 hx with rfl | hx
                    · exact hd
                    · exact ih hl x hx
                  · simp [hd] at hl'
            rw [List.eq_replicate_iff.2 ⟨rfl, hall⟩, polyAt_replicate_zero]
          rw [hpoly]
          rcases eq_zero_or_pos γ with rfl | hγ0
          · simpa only [opow_zero] using h1_le
          · have hveb : veblen γ a = a := by
              rw [← V_allzero_append_singleton hl' γ a]; exact hfix
            have hv := native_mu_ge_veblen_below_A hR γ hγ0 a (hveb.symm ▸ aA)
            rwa [hveb] at hv
      by_cases hlimc : IsSuccLimit c
      · -- Subcase A: `c` is a limit ordinal
        have hbase : (ω : O) ^ (polyAt a L.1 0) ≤ muVal R a := by
          have hsup : (ω : O) ^ (polyAt a L.1 0) =
              ⨆ γ : Set.Iio c, (ω : O) ^ (polyAt a (L₁ ++ [γ.1] ++ List.replicate p 0) 0) := by
            have hn : IsNormal (fun γ => (ω : O) ^ (polyAt a (L₁ ++ List.replicate (p + 1) 0) 0 + a ^ ((p : O) + 1) * γ)) :=
              wn.comp ((Ordinal.isNormal_add_right _).comp (Ordinal.isNormal_mul_right (opow_pos _ a0)))
            have h1 := hn.apply_of_isSuccLimit hlimc
            rw [hLeq, polyAt_lastNonzero_split, h1]
            refine iSup_congr fun γ => ?_
            rw [polyAt_lastNonzero_split]
          rw [hsup]
          refine Ordinal.iSup_le fun γ => ?_
          let L' := L₁ ++ [γ.1] ++ List.replicate p 0
          have hlen : L'.length = n := by
            have h := L.2; rw [hLeq] at h; simpa [L'] using h
          have hlex : LexLt L' L.1 := by
            rw [hLeq]
            have h1' : L' = L₁ ++ (γ.1 :: List.replicate p 0) := by simp [L', List.append_assoc]
            have h2' : L₁ ++ [c] ++ List.replicate p 0 = L₁ ++ (c :: List.replicate p 0) := by
              simp [List.append_assoc]
            rw [h1', h2']
            exact lexLt_append_left L₁ (Or.inl γ.2)
          have hdom : Dom a (L' ++ [0]) (L.1 ++ [0]) := by
            rw [hLeq]
            have h1' : L' ++ [0] = L₁ ++ (γ.1 :: (List.replicate p 0 ++ [0])) := by
              simp [L', List.append_assoc]
            have h2' : L₁ ++ [c] ++ List.replicate p 0 ++ [0] =
                L₁ ++ (c :: (List.replicate p 0 ++ [0])) := by
              simp [List.append_assoc]
            rw [h1', h2']
            refine dom_append_left a L₁ (Or.inl ⟨γ.2, fun x hx => ?_⟩)
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with ⟨_, rfl⟩ | rfl <;> exact a0
          have hfix : V (ω ^ ·) (L' ++ [0]) a = a :=
            fixed_point (L' ++ [0]) wn wp (L.1 ++ [0]) (by simp [hlen, L.2]) a hdom ⟨i, rfl⟩
          have hL' : ∀ x ∈ L', x < a := fun x hx => by
            simp only [L', List.mem_append, List.mem_singleton, List.mem_replicate] at hx
            rcases hx with (hx | rfl) | ⟨_, rfl⟩
            · exact hL₁_lt x hx
            · exact γ.2.trans hca
            · exact a0
          exact hstep L' hlen hlex 0 hL' a0 hfix
        rw [targetExp_eq_polyAt_of_lt_omega_limit a hc hlimc omega0_pos]
        exact hbase
      · -- Subcases B & C: `c = c' + 1`
        obtain ⟨c', rfl⟩ := exists_add_one_of_pos_not_limit hc0 hlimc
        have hc'a : c' < a := (lt_add_one c').trans hca
        have hbase : (ω : O) ^ (polyAt a L.1 0) ≤ muVal R a := by
          cases p with
          | zero =>
            -- Subcase B: `L = L₁ ++ [c' + 1]`
            have hsup : (ω : O) ^ (polyAt a L.1 0) =
                ⨆ γ : Set.Iio a, (ω : O) ^ (polyAt a (L₁ ++ [c']) γ.1) := by
              have hn : IsNormal (fun γ => (ω : O) ^ (polyAt a (L₁ ++ [c']) 0 + γ)) :=
                wn.comp (Ordinal.isNormal_add_right _)
              have h1 := hn.apply_of_isSuccLimit aL
              have hpoly : polyAt a L.1 0 = polyAt a (L₁ ++ [c']) 0 + a := by
                have h0' : L.1 = L₁ ++ [c' + 1] ++ List.replicate 0 0 := hLeq
                have h1' : L₁ ++ [c'] = L₁ ++ [c'] ++ List.replicate 0 0 := by simp
                rw [h0', polyAt_lastNonzero_split, h1', polyAt_lastNonzero_split]
                simp only [Nat.cast_zero, zero_add, opow_one, mul_add_one, add_assoc]
              rw [hpoly, h1]
              refine iSup_congr fun γ => ?_
              rw [← polyAt_add_tail]
            rw [hsup]
            refine Ordinal.iSup_le fun γ => ?_
            let L' := L₁ ++ [c']
            have hlen : L'.length = n := by
              have h := L.2; rw [hLeq] at h; simpa [L'] using h
            have hlex : LexLt L' L.1 := by
              rw [hLeq]
              simpa [L'] using lexLt_append_left L₁ (show LexLt [c'] [c' + 1] from Or.inl (lt_add_one c'))
            have hdom : Dom a (L' ++ [γ.1]) (L.1 ++ [0]) := by
              rw [hLeq]
              simp only [L', List.replicate_zero, List.append_nil, List.append_assoc]
              exact dom_append_left a L₁ (Or.inl ⟨lt_add_one c', fun x hx => by
                simp at hx; subst hx; exact γ.2⟩)
            have hfix : V (ω ^ ·) (L' ++ [γ.1]) a = a :=
              fixed_point (L' ++ [γ.1]) wn wp (L.1 ++ [0]) (by simp [hlen, L.2]) a hdom ⟨i, rfl⟩
            have hL' : ∀ x ∈ L', x < a := fun x hx => by
              rcases List.mem_append.1 hx with hx | hx
              · exact hL₁_lt x hx
              · simp at hx; subst hx; exact hc'a
            exact hstep L' hlen hlex γ.1 hL' γ.2 hfix
          | succ q =>
            -- Subcase C: `L = L₁ ++ [c' + 1] ++ List.replicate (q + 1) 0`
            have hsup : (ω : O) ^ (polyAt a L.1 0) =
                ⨆ γ : Set.Iio a, (ω : O) ^ (polyAt a (L₁ ++ [c', γ.1] ++ List.replicate q 0) 0) := by
              have hn : IsNormal (fun γ => (ω : O) ^ (polyAt a (L₁ ++ [c'] ++ List.replicate (q + 1) 0) 0 + a ^ ((q : O) + 1) * γ)) :=
                wn.comp ((Ordinal.isNormal_add_right _).comp (Ordinal.isNormal_mul_right (opow_pos _ a0)))
              have h1 := hn.apply_of_isSuccLimit aL
              have hpoly : polyAt a L.1 0 =
                  polyAt a (L₁ ++ [c'] ++ List.replicate (q + 1) 0) 0 + a ^ ((q : O) + 1) * a := by
                rw [hLeq, polyAt_lastNonzero_split, polyAt_lastNonzero_split,
                  mul_add_one, Nat.cast_succ, opow_add_one, ← add_assoc]
              rw [hpoly, h1]
              refine iSup_congr fun γ => ?_
              have hstep_poly : polyAt a (L₁ ++ [c', γ.1] ++ List.replicate q 0) 0 =
                  polyAt a (L₁ ++ [c'] ++ List.replicate (q + 1) 0) 0 + a ^ ((q : O) + 1) * γ.1 := by
                have hsplit1 : L₁ ++ [c', γ.1] ++ List.replicate q 0 =
                    (L₁ ++ [c']) ++ [γ.1] ++ List.replicate q 0 := by simp [List.append_assoc]
                have hsplit2 : L₁ ++ [c'] ++ List.replicate (q + 1) 0 =
                    (L₁ ++ [c']) ++ List.replicate (q + 1) 0 := by simp [List.append_assoc]
                rw [hsplit1, polyAt_lastNonzero_split, hsplit2]
              rw [hstep_poly]
            rw [hsup]
            refine Ordinal.iSup_le fun γ => ?_
            let L' := L₁ ++ [c', γ.1] ++ List.replicate q 0
            have hlen : L'.length = n := by
              have h := L.2; rw [hLeq] at h; simpa [L', Nat.add_assoc] using h
            have hlex : LexLt L' L.1 := by
              rw [hLeq]
              have : L' = L₁ ++ (c' :: γ.1 :: List.replicate q 0) := by simp [L', List.append_assoc]
              have : L₁ ++ [c' + 1] ++ List.replicate (q + 1) 0 =
                  L₁ ++ ((c' + 1) :: 0 :: List.replicate q 0) := by
                simp [List.replicate_succ, List.append_assoc]
              rw [‹L' = _›, ‹L₁ ++ [c' + 1] ++ _ = _›]
              exact lexLt_append_left L₁ (Or.inl (lt_add_one c'))
            have hdom : Dom a (L' ++ [0]) (L.1 ++ [0]) := by
              rw [hLeq]
              have h1' : L' ++ [0] = L₁ ++ (c' :: γ.1 :: (List.replicate q 0 ++ [0])) := by
                simp [L', List.append_assoc]
              have h2' : L₁ ++ [c' + 1] ++ List.replicate (q + 1) 0 ++ [0] =
                  L₁ ++ ((c' + 1) :: 0 :: (List.replicate q 0 ++ [0])) := by
                simp [List.replicate_succ, List.append_assoc]
              rw [h1', h2']
              refine dom_append_left a L₁ (Or.inl ⟨lt_add_one c', fun x hx => ?_⟩)
              simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
                or_false] at hx
              rcases hx with rfl | ⟨_, rfl⟩ | rfl
              · exact γ.2
              · exact a0
              · exact a0
            have hfix : V (ω ^ ·) (L' ++ [0]) a = a :=
              fixed_point (L' ++ [0]) wn wp (L.1 ++ [0]) (by simp [hlen, L.2]) a hdom ⟨i, rfl⟩
            have hL' : ∀ x ∈ L', x < a := fun x hx => by
              simp only [L', List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_replicate] at hx
              rcases hx with (hx | rfl | rfl) | ⟨_, rfl⟩
              · exact hL₁_lt x hx
              · exact hc'a
              · exact γ.2
              · exact a0
            exact hstep L' hlen hlex 0 hL' a0 hfix
        have hjump := native_chi_one_jump hR aA E hc hlimc hL hbase
        rw [targetExp_eq_polyAt_succ_of_lt_omega_not_limit a hc hlimc omega0_pos,
          polyAt_add_tail a L.1 (0 + 1), zero_add]
        exact hjump
    | add_one ζ ihζ =>
      intro i c hc hL hζ1a ah
      let a := V (ω ^ ·) (L.1 ++ [ζ + 1]) i
      have E : (ω : O) ^ a = a := V_eps_of_lastNonzero hc (ζ + 1) i
      have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
      have a1 : 1 < a := (admissible_epsilon E).1
      have a0 : 0 < a := a1.pos
      have aL : IsSuccLimit a := isSuccLimit_eps E
      have hζa : ζ < a := (lt_add_one ζ).trans hζ1a
      -- Define `ζ'` so that `targetExp b L.1 ζ = polyAt b L.1 ζ'` for all `b`
      let ζ' : O := if ζ < ω ∧ ¬ IsSuccLimit c then ζ + 1 else ζ
      have hζ'a : ζ' < a := by
        dsimp only [ζ']
        split_ifs with h
        · exact hζ1a
        · exact hζa
      have htarget_eq (b : O) : targetExp b L.1 ζ = polyAt b L.1 ζ' := by
        dsimp only [ζ']
        split_ifs with h
        · exact targetExp_eq_polyAt_succ_of_lt_omega_not_limit b hc h.2 h.1
        · rcases lt_or_ge ζ ω with hζω | hζω
          · have hlimc : IsSuccLimit c := by
              by_contra hn; exact h ⟨hζω, hn⟩
            exact targetExp_eq_polyAt_of_lt_omega_limit b hc hlimc hζω
          · exact targetExp_eq_polyAt_of_ge_omega b hc hζω
      -- Choose `k` strictly above `1`, all entries of `L.1`, and `ζ'`, yet `< a`
      let m := max (L.1.foldr max 0) (max ζ' 1)
      have hma : m < a := max_lt (maxList_lt a0 hL) (max_lt hζ'a a1)
      let k := m + 1
      have k1 : 1 < k := (le_max_right ζ' 1 |>.trans (le_max_right _ _)).trans_lt (lt_add_one m)
      have k0 : 0 < k := zero_lt_one.trans k1
      have ka : k < a := aL.add_one_lt hma
      have hLk : ∀ x ∈ L.1, x < k := fun x hx =>
        ((le_maxList hx).trans (le_max_left _ _)).trans_lt (lt_add_one m)
      have hζ'k : ζ' < k :=
        ((le_max_left ζ' 1).trans (le_max_right _ _)).trans_lt (lt_add_one m)
      have hζk : ζ < k := by
        dsimp only [ζ'] at hζ'k
        split_ifs at hζ'k with h
        · exact (lt_add_one ζ).trans hζ'k
        · exact hζ'k
      -- Normal epsilon enumeration `F j = V (ω^·) (L.1 ++ [ζ]) (k + 1 + j)` fixing `a`
      let F : O → O := fun j => V (ω ^ ·) (L.1 ++ [ζ]) (k + 1 + j)
      have FN : IsNormal F := (V_normal wn wp (L.1 ++ [ζ])).comp (Ordinal.isNormal_add_right (k + 1))
      have FE : ∀ j, (ω : O) ^ (F j) = F j := fun j => V_eps_of_lastNonzero hc ζ (k + 1 + j)
      have kF : ∀ j, k < F j := fun j =>
        (lt_add_one k).trans_le (le_self_add.trans (arg_le wn wp (L.1 ++ [ζ]) (k + 1 + j)))
      have fix : F a = a := by
        have hadd : k + 1 + a = a := (eps_principal_add E).add_eq_right (aL.add_one_lt ka)
        change V (ω ^ ·) (L.1 ++ [ζ]) (k + 1 + a) = a
        rw [hadd]
        have hdom : Dom a (L.1 ++ [ζ]) (L.1 ++ [ζ + 1]) :=
          dom_append_left a L.1 (Or.inl ⟨lt_add_one ζ, fun _ hx => False.elim (List.not_mem_nil hx)⟩)
        exact fixed_point (L.1 ++ [ζ]) wn wp (L.1 ++ [ζ + 1]) (by simp) a hdom ⟨i, rfl⟩
      have FH : ∀ j, F j ≤ nativeChainIndex 1 → (ω : O) ^ (polyAt (F j) L.1 ζ') ≤ muVal R (F j) := by
        intro j hj
        rw [← htarget_eq (F j)]
        exact ihζ (k + 1 + j) hc (fun x hx => (hLk x hx).trans (kF j)) (hζk.trans (kF j)) hj
      -- Now apply `strict_at_limit_code_of_normal_fixed` or `strict_at_succ_code_of_normal_fixed`
      have hstrict : (ω : O) ^ (polyAt a L.1 ζ') < muVal R a := by
        rcases eq_zero_or_pos ζ' with hζ'0 | hζ'pos
        · -- `ζ' = 0`: then `ζ = 0` and `IsSuccLimit c`
          have hlimc : IsSuccLimit c := by
            by_contra hn
            have hζ0 : ζ = 0 := by
              by_contra hne
              dsimp only [ζ'] at hζ'0
              split_ifs at hζ'0 with h
              · exact ((zero_le : (0 : O) ≤ ζ).trans_lt (lt_add_one ζ)).ne' hζ'0
              · exact hne hζ'0
            have hcond : ζ < ω ∧ ¬ IsSuccLimit c := ⟨hζ0 ▸ omega0_pos, hn⟩
            dsimp only [ζ'] at hζ'0
            rw [if_pos hcond] at hζ'0
            exact ((zero_le : (0 : O) ≤ ζ).trans_lt (lt_add_one ζ)).ne' hζ'0
          rw [hζ'0] at FH ⊢
          have step := strict_at_limit_code_of_normal_fixed hR F FN FE k1 kF
            (polyCode L.1 0) (polyExpCode L.1 0)
            (fun j => polyCode_fits (FE j) (kF j).le L.1 0 hLk k0)
            (fun j => polyExpCode_fits (FE j) k0 (kF j).le hc 0 hLk k0)
            (fun b Eb _ => by rw [polyExpCode_eval Eb, polyCode_eval Eb])
            (fun b Eb _ => by rw [polyCode_eval Eb]; exact polyAt_zero_isSuccLimit_of_lastNonzero Eb hc)
            (fun b Eb kb => by
              rw [polyCode_eval Eb]
              rw [succGrid_relativeWall_polyAt_zero Eb hc (fun x hx => (hLk x hx).trans_le kb)]
              exact not_not.2 hlimc)
            (fun j hj => by rw [polyExpCode_eval (FE j)]; exact FH j hj)
            fix ah
          rwa [polyExpCode_eval E] at step
        · by_cases hlimζ' : IsSuccLimit ζ'
          · -- `ζ' > 0` is a limit ordinal
            have step := strict_at_limit_code_of_normal_fixed hR F FN FE k1 kF
              (polyCode L.1 ζ') (polyExpCode L.1 ζ')
              (fun j => polyCode_fits (FE j) (kF j).le L.1 ζ' hLk hζ'k)
              (fun j => polyExpCode_fits (FE j) k0 (kF j).le hc ζ' hLk hζ'k)
              (fun b Eb _ => by rw [polyExpCode_eval Eb, polyCode_eval Eb])
              (fun b Eb _ => by
                rw [polyCode_eval Eb, polyAt_add_tail]
                exact (isSuccLimit_add_iff_right hζ'pos).2 hlimζ')
              (fun b Eb kb => by
                rw [polyCode_eval Eb]
                exact not_succGrid_relativeWall_polyAt_limit Eb L.1
                  (fun x hx => (hLk x hx).trans_le kb) (hζ'k.trans_le kb) hlimζ')
              (fun j hj => by rw [polyExpCode_eval (FE j)]; exact FH j hj)
              fix ah
            rwa [polyExpCode_eval E] at step
          · -- `ζ' = ξ + 1` is a successor ordinal
            obtain ⟨ξ, hξ⟩ := exists_add_one_of_pos_not_limit hζ'pos hlimζ'
            have hξk : ξ < k := (lt_add_one ξ).trans (hξ ▸ hζ'k)
            have step := strict_at_succ_code_of_normal_fixed hR F FN FE k1 kF
              (polyCode L.1 ξ) (polyExpCode L.1 ζ')
              (fun j => polyCode_fits (FE j) (kF j).le L.1 ξ hLk hξk)
              (fun j => polyExpCode_fits (FE j) k0 (kF j).le hc ζ' hLk hζ'k)
              (fun b Eb _ => by
                rw [polyExpCode_eval Eb, polyCode_eval Eb, hξ, polyAt_add_tail b L.1 (ξ + 1),
                  polyAt_add_tail b L.1 ξ, add_assoc])
              (fun j hj => by rw [polyExpCode_eval (FE j)]; exact FH j hj)
              fix ah
            rwa [polyExpCode_eval E] at step
      rw [targetExp_add_one a hc ζ, htarget_eq a]
      exact strict_step_to_succ_opow hR aA E hstrict
    | limit η hlim ihη =>
      intro i c hc hL hηa ah
      let a := V (ω ^ ·) (L.1 ++ [η]) i
      have E : (ω : O) ^ a = a := V_eps_of_lastNonzero hc η i
      have hωη : ω ≤ η := omega0_le_of_isSuccLimit hlim
      rw [targetExp_eq_polyAt_of_ge_omega a hc hωη]
      have hsup : (ω : O) ^ (polyAt a L.1 η) =
          ⨆ ζ : Set.Iio η, (ω : O) ^ (polyAt a L.1 ζ.1) := by
        have hn : IsNormal (fun ζ => (ω : O) ^ (polyAt a L.1 0 + ζ)) :=
          wn.comp (Ordinal.isNormal_add_right _)
        have h1 := hn.apply_of_isSuccLimit hlim
        rw [polyAt_add_tail, h1]
        refine iSup_congr fun ζ => ?_
        rw [← polyAt_add_tail]
      rw [hsup]
      refine Ordinal.iSup_le fun ζ => ?_
      have hdom : Dom a (L.1 ++ [ζ.1]) (L.1 ++ [η]) :=
        dom_append_left a L.1 (Or.inl ⟨ζ.2, fun _ hx => False.elim (List.not_mem_nil hx)⟩)
      have hfix : V (ω ^ ·) (L.1 ++ [ζ.1]) a = a :=
        fixed_point (L.1 ++ [ζ.1]) wn wp (L.1 ++ [η]) (by simp) a hdom ⟨i, rfl⟩
      have hIH := ihη ζ.1 ζ.2 a hc (by rwa [hfix]) (by rw [hfix]; exact ζ.2.trans hηa) (by rwa [hfix])
      rw [hfix] at hIH
      exact (wn.monotone (polyAt_le_targetExp a hc ζ.1)).trans hIH

/-! ### Section 4: Exact Match with `muBase 1`, Ternary Veblen, `SVO`, and Unconditional Dichotomies -/

private theorem svo_lt_towerID_one : smallVeblenOrdinal < towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup

private theorem dichotomy_of_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (haB : a < towerID 1)
    (hlow : a ≤ nativeChainIndex 1 → muBase 1 a ≤ muVal R a) :
    muBase 1 a ≤ muVal R a ∨
      (nativeChainIndex 1 < a ∧ muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) := by
  by_cases H : a ≤ nativeChainIndex 1
  · exact Or.inl (hlow H)
  · have J : nativeChainIndex 1 < a := lt_of_not_ge H
    refine Or.inr ⟨J, ?_⟩
    have T := nativeChainIndex_one_data hR
    have E : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 :=
      (nativeChainIndex_one_isLeast_mu hR).1.2.1
    rw [T.2.1]
    exact HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E (J.trans haB)

/-- Exact match `muBase 1 a ≤ muVal R a` for every finite-arity Veblen ordinal
`a = V (ω ^ ·) ((d :: rest) ++ [η]) 0 ≤ nativeChainIndex 1` below `oneInf stdΩ`. -/
theorem finite_arity_veblen_native_ge_muBase {R : Rows} (hR : presents (· ≤ 2) false R)
    {d : O} (hd0 : 0 < d) (rest : List O) (η : O)
    (hlt : V (ω ^ ·) ((d :: rest) ++ [η]) 0 < oneInf stdΩ)
    (hcoeff : ∀ x ∈ d :: rest, x < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hη : η < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (ah : V (ω ^ ·) ((d :: rest) ++ [η]) 0 ≤ nativeChainIndex 1) :
    let a := V (ω ^ ·) ((d :: rest) ++ [η]) 0
    muBase 1 a ≤ muVal R a := by
  intro a
  obtain ⟨c, hc, _, hmu⟩ := finite_arity_veblen_wilken_mu hd0 rest η hlt hcoeff hη
  rw [hmu]
  have hlow := native_finite_arity_veblen_lower hR (d :: rest) η 0 hc hcoeff hη ah
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hlow

/-- Unconditional dichotomy for every finite-arity Veblen ordinal
`a = V (ω ^ ·) ((d :: rest) ++ [η]) 0 < smallVeblenOrdinal` with all entries `< a`. -/
theorem finite_arity_veblen_native_lower_or_earlier_mismatch {R : Rows} (hR : presents (· ≤ 2) false R)
    {d : O} (hd0 : 0 < d) (rest : List O) (η : O)
    (hsvo : V (ω ^ ·) ((d :: rest) ++ [η]) 0 < smallVeblenOrdinal)
    (hcoeff : ∀ x ∈ d :: rest, x < V (ω ^ ·) ((d :: rest) ++ [η]) 0)
    (hη : η < V (ω ^ ·) ((d :: rest) ++ [η]) 0) :
    let a := V (ω ^ ·) ((d :: rest) ++ [η]) 0
    muBase 1 a ≤ muVal R a ∨
      (nativeChainIndex 1 < a ∧ muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) :=
  dichotomy_of_lower hR (hsvo.trans svo_lt_towerID_one) fun ah =>
    finite_arity_veblen_native_ge_muBase hR hd0 rest η (hsvo.trans svo_lt_oneInf) hcoeff hη ah

/-- Full ternary Veblen native lower bound for every `a = V (ω ^ ·) [δ, η] 0 ≤ nativeChainIndex 1`
with `0 < δ < a` and `η < a`:
- if `η < ω` and `¬ IsSuccLimit δ`, then `a^δ * ω^(η + 1) ≤ muVal R a`;
- otherwise, `a^δ * ω^η ≤ muVal R a`. -/
theorem ternary_veblen_native_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ η : O} (hδ0 : 0 < δ)
    (hδa : δ < V (ω ^ ·) [δ, η] 0) (hηa : η < V (ω ^ ·) [δ, η] 0)
    (ah : V (ω ^ ·) [δ, η] 0 ≤ nativeChainIndex 1) :
    let a := V (ω ^ ·) [δ, η] 0
    (if η < ω ∧ ¬ IsSuccLimit δ
      then a ^ δ * (ω : O) ^ (η + 1)
      else a ^ δ * (ω : O) ^ η) ≤ muVal R a := by
  intro a
  have E : (ω : O) ^ a = a := base_fixes wn wp hδ0 [η] 0
  have hc : lastNonzero [δ] = some δ := by simp [lastNonzero, hδ0.ne']
  have hL : ∀ x ∈ ([δ] : List O), x < a := fun x hx => by simp at hx; subst hx; exact hδa
  have hlow := native_finite_arity_veblen_lower hR [δ] η 0 hc hL hηa ah
  have hpoly (y : O) : polyAt a [δ] y = a * δ + y := by simp [polyAt, opow_one]
  change (ω : O) ^ (polyAt a [δ] (limPart η) + (if η < ω ∧ ¬ IsSuccLimit δ then (1 : O) else 0) + η % ω) ≤ muVal R a at hlow
  rw [hpoly] at hlow
  by_cases hcond : η < ω ∧ ¬ IsSuccLimit δ
  · rw [if_pos hcond] at hlow ⊢
    rw [limPart_eq_zero_of_lt_omega hcond.1, add_zero, Ordinal.mod_eq_of_lt hcond.1] at hlow
    have hcomm : (1 : O) + η = η + 1 := by
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hcond.1
      rw [one_add_natCast, Nat.cast_succ]
    rw [add_assoc, hcomm, opow_add, opow_mul, E] at hlow
    exact hlow
  · rw [if_neg hcond] at hlow ⊢
    rw [add_zero, add_assoc, limPart_add_mod, opow_add, opow_mul, E] at hlow
    exact hlow

/-- Unconditional dichotomy for every ternary Veblen ordinal `a = V (ω ^ ·) [δ, η] 0 < smallVeblenOrdinal`
with `0 < δ < a` and `η < a`. -/
theorem ternary_veblen_native_lower_or_earlier_mismatch {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ η : O} (hδ0 : 0 < δ)
    (hsvo : V (ω ^ ·) [δ, η] 0 < smallVeblenOrdinal)
    (hδa : δ < V (ω ^ ·) [δ, η] 0) (hηa : η < V (ω ^ ·) [δ, η] 0) :
    let a := V (ω ^ ·) [δ, η] 0
    muBase 1 a ≤ muVal R a ∨
      (nativeChainIndex 1 < a ∧ muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) :=
  finite_arity_veblen_native_lower_or_earlier_mismatch hR hδ0 [] η hsvo
    (fun x hx => by simp at hx; subst hx; exact hδa) hηa

/-- Native lower bound at every `svoStep (k + 1) ≤ nativeChainIndex 1`, including the exact `χ = 1`
factor `* ω`: `svoStep (k + 1) ^ (svoStep (k + 1) ^ k) * ω ≤ muVal R (svoStep (k + 1))`. -/
theorem svoStep_succ_native_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    (k : ℕ) (ah : svoStep (k + 1) ≤ nativeChainIndex 1) :
    let a := svoStep (k + 1)
    a ^ (a ^ (k : O)) * (ω : O) ≤ muVal R a := by
  intro a
  have hsvo : a < smallVeblenOrdinal := by
    change V (ω ^ ·) (1 :: List.replicate (k + 1) 0) 0 < smallVeblenOrdinal
    have h1 : (1 : O) < smallVeblenOrdinal :=
      one_lt_omega0.trans (omega_lt_eps svo_isEps)
    refine V_lt_svo (1 :: List.replicate (k + 1) 0) 0 (fun c hc => ?_) (zero_lt_one.trans h1)
    simp only [List.mem_cons, List.mem_replicate] at hc
    rcases hc with rfl | ⟨_, rfl⟩
    · exact h1
    · exact zero_lt_one.trans h1
  have hmu := (svoStep_succ_wilken_mu k).2.2
  rw [← hmu]
  have hrep : (1 : O) :: List.replicate (k + 1) 0 = (1 :: List.replicate k 0) ++ [0] := by
    simp [List.replicate_succ']
  have E : (ω : O) ^ a = a := base_fixes wn wp one_pos (List.replicate (k + 1) 0) 0
  have a1 : 1 < a := (admissible_epsilon E).1
  have hcoeff : ∀ x ∈ (1 :: List.replicate k 0 : List O), x < a := fun x hx => by
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact a1
    · exact a1.pos
  have ha_eq : a = V (ω ^ ·) ((1 :: List.replicate k 0) ++ [0]) 0 := by
    change V (ω ^ ·) (1 :: List.replicate (k + 1) 0) 0 = _
    rw [hrep]
  change a ≤ nativeChainIndex 1 at ah
  change muBase 1 a ≤ muVal R a
  rw [ha_eq] at ah ⊢
  exact finite_arity_veblen_native_ge_muBase hR one_pos (List.replicate k 0) 0
    (ha_eq ▸ hsvo.trans svo_lt_oneInf) (ha_eq ▸ hcoeff) (ha_eq ▸ a1.pos) ah

/-- Exact native lower bound at Ackermann's ordinal `a = svoStep 2 = φ(1, 0, 0, 0) ≤ nativeChainIndex 1`:
`a ^ a * ω ≤ muVal R a`. -/
theorem ackermann_native_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    (ah : svoStep 2 ≤ nativeChainIndex 1) :
    let a := svoStep 2
    a ^ a * (ω : O) ≤ muVal R a := by
  simpa only [Nat.cast_one, opow_one] using svoStep_succ_native_lower hR 1 ah

/-- `smallVeblenOrdinal` is a fixed point of every finite-arity `V (ω ^ ·) (1 :: List.replicate n 0)`. -/
private theorem V_svoStep_fixes_svo (n : ℕ) :
    V (ω ^ ·) (1 :: List.replicate n 0) smallVeblenOrdinal = smallVeblenOrdinal := by
  have hF : IsNormal (V (ω ^ ·) (1 :: List.replicate n 0)) :=
    V_normal wn wp (1 :: List.replicate n 0)
  have hsvo_lim : IsSuccLimit smallVeblenOrdinal := isSuccLimit_eps svo_isEps
  have hle : smallVeblenOrdinal ≤ V (ω ^ ·) (1 :: List.replicate n 0) smallVeblenOrdinal :=
    arg_le wn wp (1 :: List.replicate n 0) smallVeblenOrdinal
  refine le_antisymm ?_ hle
  rw [hF.apply_of_isSuccLimit hsvo_lim]
  refine Ordinal.iSup_le fun x => ?_
  have hx : x.1 < ⨆ m : ℕ, svoStep m := svo_eq_iSup ▸ x.2
  obtain ⟨m, hxm⟩ := Ordinal.lt_iSup_iff.1 hx
  let k := max m (n + 1)
  have hmk : m ≤ k := le_max_left _ _
  have hnk : n < k := Nat.lt_of_succ_le (le_max_right _ _)
  have hmono : ∀ a b : ℕ, a ≤ b → svoStep a ≤ svoStep b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step j hj ih =>
      refine ih.trans ?_
      change V (ω ^ ·) (1 :: List.replicate j 0) 0 ≤ V (ω ^ ·) (1 :: List.replicate (j + 1) 0) 0
      have hpad : V (ω ^ ·) (1 :: List.replicate j 0) 0 =
          V (ω ^ ·) (0 :: 1 :: List.replicate j 0) 0 := by
        simpa only [List.replicate_one, List.singleton_append] using
          (congrFun (V_pad wn wp 1 (1 :: List.replicate j 0)) 0).symm
      rw [hpad]
      have E' : (ω : O) ^ svoStep (j + 1) = svoStep (j + 1) :=
        base_fixes wn wp one_pos (List.replicate (j + 1) 0) 0
      have h1lt : (1 : O) < svoStep (j + 1) := (admissible_epsilon E').1
      have hdom : Dom (svoStep (j + 1)) (0 :: 1 :: List.replicate j 0) (1 :: List.replicate (j + 1) 0) := by
        refine Or.inl ⟨one_pos, fun c hc => ?_⟩
        simp only [List.mem_cons, List.mem_replicate] at hc
        rcases hc with rfl | ⟨_, rfl⟩
        · exact h1lt
        · exact h1lt.pos
      have hfix : V (ω ^ ·) (0 :: 1 :: List.replicate j 0) (svoStep (j + 1)) = svoStep (j + 1) :=
        fixed_point (0 :: 1 :: List.replicate j 0) wn wp (1 :: List.replicate (j + 1) 0)
          (by simp) (svoStep (j + 1)) hdom ⟨0, rfl⟩
      exact ((V_normal wn wp (0 :: 1 :: List.replicate j 0)).monotone zero_le).trans_eq hfix
  have hxk : x.1 < svoStep k := hxm.trans_le (hmono m k hmk)
  have hEk : (ω : O) ^ svoStep k = svoStep k :=
    base_fixes wn wp one_pos (List.replicate k 0) 0
  have h1k : (1 : O) < svoStep k := (admissible_epsilon hEk).1
  have hpad : V (ω ^ ·) (1 :: List.replicate n 0) (svoStep k) =
      V (ω ^ ·) (List.replicate (k - n) 0 ++ (1 :: List.replicate n 0)) (svoStep k) :=
    (congrFun (V_pad wn wp (k - n) (1 :: List.replicate n 0)) (svoStep k)).symm
  have hkn_pos : 0 < k - n := Nat.sub_pos_of_lt hnk
  have hdom : Dom (svoStep k) (List.replicate (k - n) 0 ++ (1 :: List.replicate n 0))
      (1 :: List.replicate k 0) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hkn_pos.ne'
    rw [hd, List.replicate_succ, List.cons_append]
    refine Or.inl ⟨one_pos, fun c hc => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hc
    rcases hc with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    · exact h1k.pos
    · exact h1k
    · exact h1k.pos
  have hlen : (List.replicate (k - n) (0 : O) ++ ((1 : O) :: List.replicate n (0 : O))).length =
      ((1 : O) :: List.replicate k (0 : O)).length := by
    simp; omega
  have hfix : V (ω ^ ·) (1 :: List.replicate n 0) (svoStep k) = svoStep k := by
    rw [hpad]
    exact fixed_point _ wn wp (1 :: List.replicate k 0) hlen (svoStep k) hdom ⟨0, rfl⟩
  calc
    V (ω ^ ·) (1 :: List.replicate n 0) x.1 ≤ V (ω ^ ·) (1 :: List.replicate n 0) (svoStep k) :=
      hF.monotone hxk.le
    _ = svoStep k := hfix
    _ ≤ smallVeblenOrdinal := by rw [svo_eq_iSup]; exact Ordinal.le_iSup svoStep k

/-- Native lower bound at the small Veblen ordinal `SVO`:
whenever `smallVeblenOrdinal ≤ nativeChainIndex 1`,
`SVO ^ (SVO ^ ω) ≤ muVal R SVO` (matching `muBase 1 SVO`). -/
theorem svo_native_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    (ah : smallVeblenOrdinal ≤ nativeChainIndex 1) :
    smallVeblenOrdinal ^ (smallVeblenOrdinal ^ (ω : O)) ≤ muVal R smallVeblenOrdinal ∧
      muBase 1 smallVeblenOrdinal ≤ muVal R smallVeblenOrdinal := by
  let a := smallVeblenOrdinal
  have E : (ω : O) ^ a = a := svo_isEps
  have a1 : 1 < a := (admissible_epsilon E).1
  have hlow_pow : (ω : O) ^ (a ^ (ω : O)) ≤ muVal R a := by
    have hsup : (ω : O) ^ (a ^ (ω : O)) = ⨆ n : ℕ, (ω : O) ^ (a ^ ((n + 1 : ℕ) : O)) := by
      have hn : IsNormal (fun x : O => (ω : O) ^ (a ^ x)) := wn.comp (isNormal_opow a1)
      rw [hn.apply_of_isSuccLimit isSuccLimit_omega0]
      refine le_antisymm ?_ ?_
      · refine Ordinal.iSup_le fun x => ?_
        obtain ⟨n, hn'⟩ := Ordinal.lt_omega0.1 x.2
        have hle : (x.1 : O) ≤ ((n + 1 : ℕ) : O) := by
          rw [hn']; exact_mod_cast Nat.le_succ n
        exact (hn.monotone hle).trans (Ordinal.le_iSup (fun n : ℕ => (ω : O) ^ (a ^ ((n + 1 : ℕ) : O))) n)
      · refine Ordinal.iSup_le fun n => ?_
        exact Ordinal.le_iSup (fun x : Set.Iio (ω : O) => (ω : O) ^ (a ^ x.1))
          ⟨((n + 1 : ℕ) : O), natCast_lt_omega0 (n + 1)⟩
    rw [hsup]
    refine Ordinal.iSup_le fun n => ?_
    have hfix : V (ω ^ ·) ((1 :: List.replicate n 0) ++ [0]) a = a := by
      have hrep : ((1 : O) :: List.replicate n 0) ++ [0] = (1 : O) :: List.replicate (n + 1) 0 := by
        simp [List.replicate_succ']
      rw [hrep]
      exact V_svoStep_fixes_svo (n + 1)
    have hc : lastNonzero (1 :: List.replicate n 0) = some 1 := by
      have hrep0 : ∀ m : ℕ, lastNonzero (List.replicate m 0) = none := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, lastNonzero, ih]
      simp [lastNonzero, hrep0 n]
    have hL : ∀ x ∈ (1 :: List.replicate n 0 : List O), x < V (ω ^ ·) ((1 :: List.replicate n 0) ++ [0]) a := by
      rw [hfix]
      intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩
      · exact a1
      · exact a1.pos
    have hlow := native_finite_arity_veblen_lower hR (1 :: List.replicate n 0) 0 a hc
      hL (by rw [hfix]; exact a1.pos) (by rwa [hfix])
    dsimp only at hlow
    rw [hfix] at hlow
    have hpoly : polyAt a (1 :: List.replicate n 0) 0 = a ^ ((n + 1 : ℕ) : O) := by
      rw [polyAt_cons, polyAt_replicate_zero, List.length_replicate, mul_one, add_zero, Nat.cast_succ]
    have hexp : a ^ ((n + 1 : ℕ) : O) ≤
        polyAt a (1 :: List.replicate n 0) (limPart 0) +
          (if (0 : O) < ω ∧ ¬ IsSuccLimit (1 : O) then (1 : O) else 0) + 0 % ω := by
      rw [limPart_eq_zero_of_lt_omega omega0_pos, hpoly]
      exact le_self_add.trans le_self_add
    exact (wn.monotone hexp).trans hlow
  obtain ⟨_, hmu1, hmu2⟩ := svo_wilken_mu
  have hmu_eq : muBase 1 a = (ω : O) ^ (a ^ (ω : O)) := hmu1
  have hmu_eq2 : muBase 1 a = a ^ (a ^ (ω : O)) := hmu2
  exact ⟨hmu_eq2 ▸ hmu_eq.symm ▸ hlow_pow, hmu_eq.symm ▸ hlow_pow⟩

/-- Unconditional dichotomy at the small Veblen ordinal `SVO`:
either `muBase 1 SVO ≤ muVal R SVO` (so `SVO ^ (SVO ^ ω) ≤ muVal R SVO`),
or `nativeChainIndex 1 < SVO` and `muVal R` already strictly exceeds `muBase 1` at `nativeChainIndex 1`. -/
theorem svo_native_lower_or_earlier_mismatch {R : Rows} (hR : presents (· ≤ 2) false R) :
    muBase 1 smallVeblenOrdinal ≤ muVal R smallVeblenOrdinal ∨
      (nativeChainIndex 1 < smallVeblenOrdinal ∧
        muBase 1 (nativeChainIndex 1) < muVal R (nativeChainIndex 1)) :=
  dichotomy_of_lower hR svo_lt_towerID_one fun ah => (svo_native_lower hR ah).2

end
end LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower

#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.polyCode_eval
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.polyCode_fits
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.polyExpCode_eval
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.polyExpCode_fits
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.succGrid_relativeWall_polyAt_zero
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.not_succGrid_relativeWall_polyAt_limit
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.native_chi_one_jump
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.native_finite_arity_veblen_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.finite_arity_veblen_native_ge_muBase
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.finite_arity_veblen_native_lower_or_earlier_mismatch
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.ternary_veblen_native_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.ternary_veblen_native_lower_or_earlier_mismatch
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.svoStep_succ_native_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.ackermann_native_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.svo_native_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower.svo_native_lower_or_earlier_mismatch
