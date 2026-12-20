import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Unconditional All-Limit Room-Climbing, Full Transfinite Ternary Veblen Climb, and Ackermann Fixed-Point Landmark

Eliminates the `¬SuccGrid` side condition from
`WilkenBridgeGeneralRoomClimbing.strict_at_limit_code_of_normal_fixed` by combining
`DotWilkenBridgeNoAlignedTerminalLimit.terminal_limit_no_successor_grid` (which unconditionally
rules out terminal limit powers whose relative wall lies on `SuccGrid`) with
`DotWilkenBridgeEpsilonHullOrdinalOps.linked_successor_grid` (which transfers `¬SuccGrid`
across all epsilon bases `b ≥ k` for any `Code`-defined exponent).

Consequences proved unconditionally from `presents (· ≤ 2) false R` (for ordinals
`≤ nativeChainIndex 1`, zero `sorry`, zero `native_decide`, standard axioms only):
1. `strict_of_le_of_succGrid` / `step_of_le_of_succGrid`: for any epsilon `a < A` and limit `e`
   with `SuccGrid a (relativeWallIndex a (a * e))` and `ω^e ≤ muVal R a`, immediately
   `ω^e < muVal R a` and `ω^(e + 1) ≤ muVal R a`.
2. `strict_at_any_limit_code_of_normal_fixed`: strict exceedance `atBase a t_ξ < muVal R a` at
   any fixed point `F a = a ≤ nativeChainIndex 1` for EVERY `Code`-defined limit exponent,
   with zero `SuccGrid` hypothesis.
3. `mulMarkAddCode` / `ternaryTowerCode`: `EpsilonHull.Code` encodings of `b * δ + η` and
   `ω^(b * δ + η) = b^δ * ω^η` for arbitrary ordinals `δ, η < k`.
4. `veblen_sec_delta_eta_climb`: for ALL ordinals `δ > 0`, `η`, `i` with
   `δ, η < a := veblenWith (Sec 1 RnTernaryVeblen.F δ) η i ≤ nativeChainIndex 1`,
   `a^δ * ω^η ≤ muVal R a`.
5. `sec_delta_climb` and `sec_succ_mul_omega_climb`: at `a = Sec 1 F δ i ≤ nativeChainIndex 1`,
   `a^δ ≤ muVal R a`, and at successor sections `δ + 1`, `a^(δ + 1) * ω ≤ muVal R a`.
6. `ackermann_fixed_point_a_pow_a` and `ackermann_fixed_point_a_pow_a_mul_omega`: at every
   Ackermann fixed point `a = Sec 1 RnTernaryVeblen.F a 0 ≤ nativeChainIndex 1` (in particular
   `ackermannSeq i := deriv (fun δ => Sec 1 RnTernaryVeblen.F δ 0) i`),
   `a^a ≤ muVal R a`, `a^a < muVal R a`, and `a^a * ω ≤ muVal R a`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeAllLimitRoomClimbing
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnChainVeblenCube DotWilkenHeight
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullWalls
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeRelativeChi
open DotWilkenBridgeNoAlignedTerminalLimit
open DotWilkenBridgePolyDerivative DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeGammaRooms (gamma_admits_first_omega_phase)
open WilkenBridgeGeneralRoomClimbing
open RnTernaryVeblen FiniteArityVeblen
noncomputable section
set_option maxHeartbeats 1600000

/-! ### Section 1: Unconditional All-Limit Strict Exceedance -/

/-- Any epsilon `a < A` admitting a limit power `ω^e ≤ muVal R a` whose relative wall lies on
`SuccGrid a` automatically admits `ω^e < muVal R a` (no fixed-point or room-climbing needed). -/
theorem strict_of_le_of_succGrid {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (SG : SuccGrid a (relativeWallIndex a (a*e)))
    (H : (ω:O)^e ≤ muVal R a) :
    (ω:O)^e < muVal R a := by
  rcases H.lt_or_eq with lt|eq
  · exact lt
  · exact (terminal_limit_no_successor_grid hR aA E L eq SG).elim

/-- Companion step: under the same `SuccGrid` hypothesis, `ω^(e + 1) ≤ muVal R a`. -/
theorem step_of_le_of_succGrid {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (SG : SuccGrid a (relativeWallIndex a (a*e)))
    (H : (ω:O)^e ≤ muVal R a) :
    (ω:O)^(e+1) ≤ muVal R a :=
  strict_step_to_succ_opow hR aA E (strict_of_le_of_succGrid hR aA E L SG H)

private theorem fits_weaken {a k k' : O} (kk : k ≤ k') {t : Code} (T : Fits a k t) :
    Fits a k' t := by
  induction T with
  | low h => exact .low (h.trans_le kk)
  | mark => exact .mark
  | cons _ _ h ord ihL ihR => exact .cons ihL ihR h ord

private theorem fits_lt_nextEps {a k : O} (ka : k ≤ a) {t : Code}
    (T : Fits a k t) : atBase a t < nextEps a := by
  have cE := nextEps_isEps a
  have ac := lt_nextEps a
  induction T with
  | low h => exact (h.trans_le ka).trans ac
  | mark => exact ac
  | cons _ _ _ _ ihL ihR =>
    exact (principal_of_eps cE)
      (((isNormal_opow one_lt_omega0).strictMono ihL).trans_eq cE) ihR

/-- Unconditional all-limit strict exceedance at a fixed point of a normal epsilon enumeration
for ANY `Code`-defined limit exponent `ω^(atBase a t_e)` (zero `SuccGrid` hypothesis). -/
theorem strict_at_any_limit_code_of_normal_fixed {R : Rows} (hR : presents (·≤2) false R)
    (F : O→O) (FN : IsNormal F) (FE : ∀ i, (ω:O)^F i=F i)
    {k : O} (k1 : 1<k) (kF : ∀ i, k<F i)
    (t_e t_ξ : Code)
    (teF : ∀ i, Fits (F i) k t_e)
    (tξF : ∀ i, Fits (F i) k t_ξ)
    (tξ_eq : ∀ b, (ω:O)^b=b → k≤b → atBase b t_ξ=(ω:O)^(atBase b t_e))
    (te_lim : ∀ b, (ω:O)^b=b → k≤b → IsSuccLimit (atBase b t_e))
    (FH : ∀ i, F i≤nativeChainIndex 1 → atBase (F i) t_ξ≤muVal R (F i))
    {a : O} (fix : F a=a) (ah : a≤nativeChainIndex 1) :
    atBase a t_ξ < muVal R a := by
  have k0 : 0<k := zero_lt_one.trans k1
  have E : (ω:O)^a=a := by simpa only [fix] using FE a
  have ka : k<a := by simpa only [fix] using kF a
  have aA : a<A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have a0 : 0<a := (admissible_epsilon E).1.pos
  have teA : Fits a k t_e := by simpa only [fix] using teF a
  by_cases hSG : SuccGrid a (relativeWallIndex a (a*atBase a t_e))
  · have H : (ω:O)^(atBase a t_e) ≤ muVal R a := by
      have H0 : atBase a t_ξ ≤ muVal R a := by simpa only [fix] using FH a (fix.trans_le ah)
      rwa [tξ_eq a E ka.le] at H0
    rw [tξ_eq a E ka.le]
    exact strict_of_le_of_succGrid hR aA E (te_lim a E ka.le) hSG H
  · refine strict_at_limit_code_of_normal_fixed hR F FN FE k1 kF t_e t_ξ teF tξF tξ_eq te_lim
      ?_ FH fix ah
    intro b Eb kb
    have b0 : 0<b := (admissible_epsilon Eb).1.pos
    rcases le_total b a with ba|ab
    · let S : Setup a b b := ⟨E,Eb,Eb,ba,le_rfl⟩
      have Le : Linked a b b (atBase a t_e) (atBase b t_e) :=
        ⟨t_e,fits_weaken kb teA,rfl,rfl⟩
      have Lw : Linked a b b (relativeWallIndex a (a*atBase a t_e))
          (relativeWallIndex b (b*atBase b t_e)) :=
        linked_wall S (linked_mul_mark S Le)
      have ha_lt : a*atBase a t_e < nextEps a :=
        (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (fits_lt_nextEps ka.le teA)
      have hpos : 0 < relativeWallIndex a (a*atBase a t_e) :=
        (mul_pos a0 (te_lim a E ka.le).bot_lt).trans_le (native_relative_wall_ge_index E ha_lt)
      exact fun hB => hSG ((linked_successor_grid S Lw hpos).2 hB)
    · let S : Setup b a a := ⟨Eb,E,E,ab,le_rfl⟩
      have teB : Fits b a t_e :=
        fits_weaken ka.le (moves E Eb k0 ka.le (ka.le.trans ab) teA)
      have Le : Linked b a a (atBase b t_e) (atBase a t_e) :=
        ⟨t_e,teB,rfl,rfl⟩
      have Lw : Linked b a a (relativeWallIndex b (b*atBase b t_e))
          (relativeWallIndex a (a*atBase a t_e)) :=
        linked_wall S (linked_mul_mark S Le)
      have hb_lt : b*atBase b t_e < nextEps b :=
        (epsMult₁₉ (nextEps_isEps b)).1 (lt_nextEps b) (fits_lt_nextEps ab teB)
      have hpos : 0 < relativeWallIndex b (b*atBase b t_e) :=
        (mul_pos b0 (te_lim b Eb kb).bot_lt).trans_le (native_relative_wall_ge_index Eb hb_lt)
      exact fun hB => hSG ((linked_successor_grid S Lw hpos).1 hB)

/-! ### Section 2: General `EpsilonHull.Code` for `b * δ + η` and `ω^(b * δ + η)` -/

theorem sub_opow_log_lt {δ : O} (hδ : δ ≠ 0) : δ - (ω:O)^(log ω δ) < δ := by
  let α := log ω δ
  let p : O := (ω:O)^α
  have hp : 0 < p := opow_pos α omega0_pos
  have hle : p ≤ δ := opow_log_le_self ω hδ
  have hlt : δ < p * ω := by
    simpa only [p,Order.succ_eq_add_one,opow_add_one] using lt_opow_succ_log_self one_lt_omega0 δ
  let q := δ / p
  let r := δ % p
  have hdiv : p * q + r = δ := div_add_mod δ p
  have hr : r < p := mod_lt δ hp.ne'
  have hq_lt : q < ω := (mul_lt_mul_iff_right₀ hp).1 ((le_self_add.trans_eq hdiv).trans_lt hlt)
  have hq_pos : 0 < q := by
    by_contra! hq0
    have hqz : q = 0 := le_antisymm hq0 bot_le
    rw [hqz,mul_zero,zero_add] at hdiv
    exact (hdiv ▸ hr).not_ge hle
  obtain ⟨n,hn⟩ := lt_omega0.1 hq_lt
  cases n with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact (hq_pos.ne' hn).elim
  | succ m =>
    have hsplit : δ = p + (p * (m:O) + r) := by
      rw [←hdiv,hn,Nat.cast_succ,show (m:O)+1 = 1+(m:O) by
        norm_cast; exact Nat.add_comm m 1,mul_add,mul_one,add_assoc]
    have hsub : δ - p = p * (m:O) + r := by
      rw [hsplit,Ordinal.add_sub_cancel]
    rw [hsub]
    calc
      p * (m:O) + r < p * (m:O) + p := (add_lt_add_iff_left _).2 hr
      _ = p * ((m:O) + 1) := (mul_add_one p _).symm
      _ ≤ p * q + r := by
        rw [hn,Nat.cast_succ]
        exact le_self_add
      _ = δ := hdiv

/-- `EpsilonHull.Code` evaluating to `b * δ + η` at any epsilon `b` (`ω^b = b`). -/
def mulMarkAddCode (δ η : O) : Code :=
  if δ = 0 then .low η
  else .cons (.cons .mark (.low (log ω δ))) (mulMarkAddCode (δ - (ω:O)^(log ω δ)) η)
termination_by δ
decreasing_by exact sub_opow_log_lt ‹δ ≠ 0›

theorem mulMarkAddCode_zero (η : O) : mulMarkAddCode 0 η = .low η := by
  rw [mulMarkAddCode,if_pos rfl]

theorem mulMarkAddCode_ne_zero {δ : O} (hδ : δ ≠ 0) (η : O) :
    mulMarkAddCode δ η =
      .cons (.cons .mark (.low (log ω δ))) (mulMarkAddCode (δ - (ω:O)^(log ω δ)) η) := by
  rw [mulMarkAddCode,if_neg hδ]

theorem mulMarkAddCode_high {δ : O} (hδ : 0 < δ) (η : O) :
    high (mulMarkAddCode δ η) := by
  rw [mulMarkAddCode_ne_zero hδ.ne']
  trivial

theorem mulMarkAddCode_head_eval {b δ : O} (E : (ω:O)^b = b) (hδ : 0 < δ) (η : O) :
    atBase b (head (mulMarkAddCode δ η)) = b + log ω δ := by
  rw [mulMarkAddCode_ne_zero hδ.ne']
  simp only [head,atBase,E]

theorem mulMarkAddCode_eval {b : O} (E : (ω:O)^b = b) (δ η : O) :
    atBase b (mulMarkAddCode δ η) = b * δ + η := by
  induction δ using WellFoundedLT.induction with
  | ind δ IH =>
    rcases eq_zero_or_pos δ with rfl|hδ
    · rw [mulMarkAddCode_zero,atBase,mul_zero,zero_add]
    · rw [mulMarkAddCode_ne_zero hδ.ne']
      simp only [atBase]
      rw [IH _ (sub_opow_log_lt hδ.ne'),E,opow_add,E,←add_assoc,←mul_add,
        Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hδ.ne')]

theorem mulMarkAddCode_fits {b k : O} (E : (ω:O)^b = b) (δ η : O)
    (δk : δ < k) (ηk : η < k) :
    Fits b k (mulMarkAddCode δ η) := by
  induction δ using WellFoundedLT.induction with
  | ind δ IH =>
    rcases eq_zero_or_pos δ with rfl|hδ
    · rw [mulMarkAddCode_zero]; exact .low ηk
    · rw [mulMarkAddCode_ne_zero hδ.ne']
      have hα : log ω δ < k :=
        ((Ordinal.right_le_opow (log ω δ) one_lt_omega0).trans
          (opow_log_le_self ω hδ.ne')).trans_lt δk
      have hδ' : δ - (ω:O)^(log ω δ) < δ := sub_opow_log_lt hδ.ne'
      refine .cons (.cons .mark (.low hα) trivial (by simp [high]))
        (IH _ hδ' (hδ'.trans δk)) trivial ?_
      intro hr
      have hpos : 0 < δ - (ω:O)^(log ω δ) := by
        by_contra! h0
        have hz : δ - (ω:O)^(log ω δ) = 0 := le_antisymm h0 bot_le
        rw [hz,mulMarkAddCode_zero] at hr
        exact hr
      rw [mulMarkAddCode_head_eval E hpos η]
      simp only [atBase,E]
      exact (add_le_add_iff_left b).2 (Ordinal.log_mono_right ω (Ordinal.sub_le_self _ _))

/-- `EpsilonHull.Code` evaluating to `ω^(b * δ + η) = b^δ * ω^η` at any epsilon `b`. -/
def ternaryTowerCode (δ η : O) : Code :=
  .cons (mulMarkAddCode δ η) (.low 0)

theorem ternaryTowerCode_eval {b : O} (E : (ω:O)^b = b) (δ η : O) :
    atBase b (ternaryTowerCode δ η) = (ω:O)^(b * δ + η) := by
  simp only [ternaryTowerCode,atBase,add_zero,mulMarkAddCode_eval E]

theorem ternaryTower_power {b : O} (E : (ω:O)^b = b) (δ η : O) :
    (ω:O)^(b * δ + η) = b^δ * (ω:O)^η := by
  rw [opow_add,opow_mul,E]

theorem ternaryTowerCode_fits {b k : O} (E : (ω:O)^b = b) {δ : O} (hδ : 0 < δ) (η : O)
    (k0 : 0 < k) (δk : δ < k) (ηk : η < k) :
    Fits b k (ternaryTowerCode δ η) :=
  .cons (mulMarkAddCode_fits E δ η δk ηk) (.low k0) (mulMarkAddCode_high hδ η) (by simp [high])

/-! ### Section 3: Full Transfinite Ternary Veblen Climb (`φ(δ, η, i)`) -/

/-- General ternary Veblen section `Sec 1 F δ` (`φ(δ, 0, ·)`). -/
abbrev S (δ : O) : O → O := Sec 1 RnTernaryVeblen.F δ

/-- General ternary Veblen function `veblenWith (Sec 1 F δ) η i = V F [δ, η] i = φ(δ, η, i)`. -/
abbrev T (δ η i : O) : O := veblenWith (S δ) η i

theorem S_normal (δ : O) : IsNormal (S δ) :=
  (sec_props 1 RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos δ).1

theorem S_pos (δ : O) : 0 < S δ 0 :=
  (sec_props 1 RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos δ).2.1

theorem T_eps {δ : O} (hδ : 0 < δ) (η i : O) : (ω:O)^(T δ η i) = T δ η i :=
  base_fixes RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos hδ [η] i

theorem S_eps {δ : O} (hδ : 0 < δ) (i : O) : (ω:O)^(S δ i) = S δ i := by
  simpa only [T,veblenWith_zero] using T_eps hδ 0 i

theorem T_fixed_of_lt {δ' δ η i : O} (hδ : δ' < δ) (hη : η < S δ i) :
    T δ' η (S δ i) = S δ i := by
  have hmem : S δ i ∈ Set.range (V RnTernaryVeblen.F [δ, 0]) :=
    ⟨i, by simp [S,V,sec_zero_len,veblenWith_zero]⟩
  have hdom : FiniteArityVeblen.Dom (S δ i) [δ', η] [δ, 0] :=
    Or.inl ⟨hδ, fun c hc => by simp only [List.mem_singleton] at hc; rwa [hc]⟩
  exact FiniteArityVeblen.fixed_point [δ', η] RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos
    [δ, 0] rfl (S δ i) hdom hmem

/-- Complete transfinite ternary Veblen lower bound:
for ALL ordinals `δ > 0`, `η`, `i` with `δ, η < a := veblenWith (Sec 1 F δ) η i ≤ nativeChainIndex 1`,
`a^δ * ω^η ≤ muVal R a` (equivalently `ω^(a * δ + η) ≤ muVal R a`). -/
theorem veblen_sec_delta_eta_climb {R : Rows} (hR : presents (·≤2) false R) :
    ∀ δ : O, 0 < δ → ∀ η i : O,
      δ < T δ η i → η < T δ η i → T δ η i ≤ nativeChainIndex 1 →
      (T δ η i)^δ * (ω:O)^η ≤ muVal R (T δ η i) := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ IHδ =>
    intro hδ η
    induction η using WellFoundedLT.induction with
    | ind η IHη =>
      intro i δa ηa ah
      let a := T δ η i
      have E : (ω:O)^a = a := T_eps hδ η i
      have a1 := (admissible_epsilon E).1
      have a0 := a1.pos
      have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
      have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a0
      rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨ζ,rfl⟩|limη
      · -- Base η = 0: a = S δ i, need a^δ ≤ muVal R a
        change a^δ * (ω:O)^0 ≤ muVal R a
        rw [opow_zero,mul_one]
        have ha_eq : a = S δ i := by simp [a,T,veblenWith_zero]
        rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨δ₀,rfl⟩|limδ
        · exact (lt_irrefl 0 hδ).elim
        · rw [Order.succ_eq_add_one] at δa ah ha_eq ⊢
          rcases eq_zero_or_pos δ₀ with rfl|hδ₀
          · -- δ = 1: a = S 1 i = Ordinal.gamma i
            rw [zero_add] at ha_eq
            rw [zero_add,opow_one]
            have hγ : a = Ordinal.gamma i := by
              rw [ha_eq]
              simpa only [RnTernaryVeblen.sec,Nat.cast_one] using
                congrFun RnTernaryVeblen.sec_one_eq_gamma i
            have H := gamma_admits_first_omega_phase hR (i:=i) (hγ ▸ aA)
            rw [←hγ] at H
            exact (Ordinal.le_mul_left a omega0_pos).trans H
          · -- δ = δ₀ + 1 with δ₀ > 0: a^(δ₀ + 1) = ⨆ η' < a, a^δ₀ * ω^η'
            have eqSup : a^(δ₀+1) = ⨆ η' : Set.Iio a, a^δ₀ * (ω:O)^η'.1 := by
              have hSup := ((Ordinal.isNormal_mul_right (opow_pos δ₀ a0)).comp
                (isNormal_opow one_lt_omega0)).apply_of_isSuccLimit aL
              dsimp [Function.comp] at hSup
              rw [opow_add_one,←hSup,E]
            rw [eqSup]
            refine Ordinal.iSup_le fun η' => ?_
            have fix_η' : T δ₀ η'.1 a = a := by
              have h := T_fixed_of_lt (lt_add_one δ₀) (η'.2.trans_eq ha_eq)
              simpa only [←ha_eq] using h
            have hIH := IHδ δ₀ (lt_add_one δ₀) hδ₀ η'.1 a
              (by rw [fix_η']; exact (lt_add_one δ₀).trans δa)
              (by rw [fix_η']; exact η'.2)
              (by rwa [fix_η'])
            rwa [fix_η'] at hIH
        · -- Limit δ: a^δ = ⨆ δ₀ < δ, a^δ₀
          rw [(isNormal_opow a1).apply_of_isSuccLimit limδ]
          refine Ordinal.iSup_le fun δ₀ => ?_
          rcases eq_zero_or_pos δ₀.1 with h0|hδ₀
          · rw [h0,opow_zero]
            exact one_lt_omega0.le.trans (omega0_le_muVal hR aA E)
          · have fix_δ₀ : T δ₀.1 0 a = a := by
              rw [ha_eq]
              exact T_fixed_of_lt δ₀.2 (ha_eq ▸ a0)
            have hIH := IHδ δ₀.1 δ₀.2 hδ₀ 0 a
              (by rw [fix_δ₀]; exact δ₀.2.trans δa)
              (by rw [fix_δ₀]; exact a0)
              (by rwa [fix_δ₀])
            rw [fix_δ₀,opow_zero,mul_one] at hIH
            exact hIH
      · -- Successor η = ζ + 1: use strict_at_succ_code / strict_at_any_limit_code
        rw [Order.succ_eq_add_one] at δa ηa ah ⊢
        change a^δ * (ω:O)^(ζ+1) ≤ muVal R a
        rw [←ternaryTower_power E δ (ζ+1),←add_assoc]
        apply strict_step_to_succ_opow hR aA E
        have fix_ζ : T δ ζ a = a := by
          simpa only [a] using veblenWith_veblenWith_of_lt (S_normal δ) (Order.lt_succ ζ) i
        let m := max δ ζ
        let F' : O → O := fun j => T δ ζ ((m + 2) + j)
        have FN' : IsNormal F' :=
          (isNormal_veblenWith (S_normal δ) ζ).comp (Ordinal.isNormal_add_right (m + 2))
        have FE' : ∀ j, (ω:O)^F' j = F' j := fun j => T_eps hδ ζ ((m + 2) + j)
        have ma : m < a := max_lt δa ((lt_add_one ζ).trans ηa)
        have m2a : m + 2 < a := by
          rw [show m + 2 = (m + 1) + 1 by rw [add_assoc,one_add_one_eq_two]]
          exact aL.add_one_lt (aL.add_one_lt ma)
        have fix' : F' a = a := by
          change T δ ζ ((m + 2) + a) = a
          rw [(principal_of_eps E).add_eq_right m2a,fix_ζ]
        have m1_lt_m2 : m + 1 < m + 2 := by
          rw [show m + 2 = (m + 1) + 1 by rw [add_assoc,one_add_one_eq_two]]
          exact lt_add_one (m + 1)
        have m2_le_F' (j : O) : m + 2 ≤ F' j :=
          le_self_add.trans ((isNormal_veblenWith (S_normal δ) ζ).strictMono.id_le _)
        have δ_lt_F' (j : O) : δ < F' j :=
          ((le_max_left δ ζ).trans_lt (lt_add_one m)).trans (m1_lt_m2.trans_le (m2_le_F' j))
        have ζ_lt_F' (j : O) : ζ < F' j :=
          ((le_max_right δ ζ).trans_lt (lt_add_one m)).trans (m1_lt_m2.trans_le (m2_le_F' j))
        have FH' (j : O) (hj : F' j ≤ nativeChainIndex 1) :
            (ω:O)^(F' j * δ + ζ) ≤ muVal R (F' j) := by
          rw [ternaryTower_power (FE' j) δ ζ]
          exact IHη ζ (Order.lt_succ ζ) ((m + 2) + j) (δ_lt_F' j) (ζ_lt_F' j) hj
        let k : O := m + 1
        have k1 : 1 < k := by
          have h1 : (1:O) ≤ m := (Order.one_le_iff_pos.2 hδ).trans (le_max_left δ ζ)
          exact h1.trans_lt (lt_add_one m)
        have k0 : 0 < k := zero_lt_one.trans k1
        have δk : δ < k := (le_max_left δ ζ).trans_lt (lt_add_one m)
        have ζk : ζ < k := (le_max_right δ ζ).trans_lt (lt_add_one m)
        have kF (j : O) : k < F' j := m1_lt_m2.trans_le (m2_le_F' j)
        rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl|⟨ξ,rfl⟩|limζ
        · -- ζ = 0: b * δ + 0 = b * δ is a limit ordinal
          have step := strict_at_any_limit_code_of_normal_fixed hR F' FN' FE' k1 kF
            (mulMarkAddCode δ 0) (ternaryTowerCode δ 0)
            (fun j => mulMarkAddCode_fits (FE' j) δ 0 δk k0)
            (fun j => ternaryTowerCode_fits (FE' j) hδ 0 k0 δk k0)
            (fun b Eb _ => by rw [ternaryTowerCode_eval Eb,mulMarkAddCode_eval Eb])
            (fun b Eb _ => by
              rw [mulMarkAddCode_eval Eb,add_zero]
              exact isSuccLimit_mul_left (Eb ▸ isSuccLimit_omega0_opow (admissible_epsilon Eb).1.pos) hδ)
            (fun j hj => by rw [ternaryTowerCode_eval (FE' j)]; exact FH' j hj)
            fix' ah
          rwa [ternaryTowerCode_eval E] at step
        · -- ζ = ξ + 1: b * δ + (ξ + 1) = (b * δ + ξ) + 1 is a successor ordinal
          rw [Order.succ_eq_add_one] at FH' ζk ⊢
          have ξk : ξ < k := (lt_add_one ξ).trans ζk
          have step := strict_at_succ_code_of_normal_fixed hR F' FN' FE' k1 kF
            (mulMarkAddCode δ ξ) (ternaryTowerCode δ (ξ + 1))
            (fun j => mulMarkAddCode_fits (FE' j) δ ξ δk ξk)
            (fun j => ternaryTowerCode_fits (FE' j) hδ (ξ + 1) k0 δk ζk)
            (fun b Eb _ => by rw [ternaryTowerCode_eval Eb,mulMarkAddCode_eval Eb,add_assoc])
            (fun j hj => by rw [ternaryTowerCode_eval (FE' j)]; exact FH' j hj)
            fix' ah
          rwa [ternaryTowerCode_eval E] at step
        · -- Limit ζ: b * δ + ζ is a limit ordinal
          have step := strict_at_any_limit_code_of_normal_fixed hR F' FN' FE' k1 kF
            (mulMarkAddCode δ ζ) (ternaryTowerCode δ ζ)
            (fun j => mulMarkAddCode_fits (FE' j) δ ζ δk ζk)
            (fun j => ternaryTowerCode_fits (FE' j) hδ ζ k0 δk ζk)
            (fun b Eb _ => by rw [ternaryTowerCode_eval Eb,mulMarkAddCode_eval Eb])
            (fun b Eb _ => by
              rw [mulMarkAddCode_eval Eb]
              exact isSuccLimit_add (b * δ) limζ)
            (fun j hj => by rw [ternaryTowerCode_eval (FE' j)]; exact FH' j hj)
            fix' ah
          rwa [ternaryTowerCode_eval E] at step
      · -- Limit η: a^δ * ω^η = ⨆ ζ < η, a^δ * ω^ζ
        have eqSup : a^δ * (ω:O)^η = ⨆ ζ : Set.Iio η, a^δ * (ω:O)^ζ.1 :=
          ((Ordinal.isNormal_mul_right (opow_pos δ a0)).comp
            (isNormal_opow one_lt_omega0)).apply_of_isSuccLimit limη
        change a^δ * (ω:O)^η ≤ muVal R a
        rw [eqSup]
        refine Ordinal.iSup_le fun ζ => ?_
        have fix_ζ : T δ ζ.1 a = a := by
          simpa only [a] using veblenWith_veblenWith_of_lt (S_normal δ) ζ.2 i
        have hIH := IHη ζ.1 ζ.2 a (by rw [fix_ζ]; exact δa)
          (by rw [fix_ζ]; exact ζ.2.trans ηa) (by rwa [fix_ζ])
        rwa [fix_ζ] at hIH

/-- Every ternary Veblen section `a = Sec 1 F δ i ≤ nativeChainIndex 1` (with `0 < δ < a`)
satisfies `a^δ ≤ muVal R a`. -/
theorem sec_delta_climb {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (hδ : 0 < δ) (δa : δ < S δ i) (ah : S δ i ≤ nativeChainIndex 1) :
    (S δ i)^δ ≤ muVal R (S δ i) := by
  have h := veblen_sec_delta_eta_climb hR δ hδ 0 i
    (by simpa only [T,veblenWith_zero] using δa)
    (by simpa only [T,veblenWith_zero] using (admissible_epsilon (S_eps hδ i)).1.pos)
    (by simpa only [T,veblenWith_zero] using ah)
  simpa only [T,veblenWith_zero,opow_zero,mul_one] using h

/-- For ANY epsilon `a` and ANY `δ < a`, the relative wall at `a * (a * (δ + 1))` unconditionally
lies on `SuccGrid a`. -/
theorem succGrid_mul_succ {a δ : O} (E : (ω:O)^a = a) (δa : δ < a) :
    SuccGrid a (relativeWallIndex a (a * (a * (δ + 1)))) := by
  have cE := nextEps_isEps a
  have ac := lt_nextEps a
  have a0 := (admissible_epsilon E).1.pos
  have δ1c : δ + 1 < nextEps a :=
    (principal_of_eps cE) (δa.trans ac) (one_lt_omega0.trans ((omega0_le_of_opow_self E).trans_lt ac))
  have prod_c : a * (a * (δ + 1)) < nextEps a :=
    (epsMult₁₉ cE).1 ac ((epsMult₁₉ cE).1 ac δ1c)
  have split : a * (a * (δ + 1)) = a * (a * δ) + a * (ω:O)^a := by
    rw [mul_add_one,mul_add,E]
  have tail_c : a * (ω:O)^a < nextEps a := (le_add_self.trans_eq split.symm).trans_lt prod_c
  rw [split,relativeWall_add E (split ▸ prod_c),relativeWall_principal_grid E tail_c]
  have wa : relativeWallIndex a a = a := by
    have Z := relativeWall_add_base (x:=0) E (a0.trans ac)
    rwa [relativeWall_lt_base E a0,zero_add] at Z
  rw [wa]
  have hle : a ≤ a * (ω:O)^a + a := (Ordinal.le_mul_left a (opow_pos a omega0_pos)).trans le_self_add
  rw [succGrid_add_large E hle]
  exact ⟨(ω:O)^a, by rw [mul_add_one]⟩

/-- Every successor ternary Veblen section `a = Sec 1 F (δ + 1) i ≤ nativeChainIndex 1`
(with `δ + 1 < a`) satisfies `a^(δ + 1) * ω ≤ muVal R a` (in particular, `φ(ω + 1, 0, i)`
satisfies `a^(ω + 1) * ω ≤ muVal R a`). -/
theorem sec_succ_mul_omega_climb {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (δ1a : δ + 1 < S (δ + 1) i) (ah : S (δ + 1) i ≤ nativeChainIndex 1) :
    (S (δ + 1) i)^(δ + 1) * ω ≤ muVal R (S (δ + 1) i) := by
  let a := S (δ + 1) i
  have hδ1 : 0 < δ + 1 := (lt_add_one δ).pos
  have E : (ω:O)^a = a := S_eps hδ1 i
  have a0 := (admissible_epsilon E).1.pos
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have hle : (ω:O)^(a * (δ + 1)) ≤ muVal R a := by
    rw [opow_mul,E]
    exact sec_delta_climb hR hδ1 δ1a ah
  have hlim : IsSuccLimit (a * (δ + 1)) :=
    isSuccLimit_mul_left (E ▸ isSuccLimit_omega0_opow a0) hδ1
  have hSG : SuccGrid a (relativeWallIndex a (a * (a * (δ + 1)))) :=
    succGrid_mul_succ E ((lt_add_one δ).trans δ1a)
  have hstep := step_of_le_of_succGrid hR aA E hlim hSG hle
  rwa [opow_add_one,opow_mul,E] at hstep

/-! ### Section 4: Ackermann Fixed-Point Climb (`a = φ(a, 0, 0)`) -/

/-- The Ackermann fixed-point sequence `φ(1, 0, 0, i) = deriv (fun δ => Sec 1 F δ 0) i`. -/
def ackermannSeq (i : O) : O := deriv (fun δ => S δ 0) i

theorem isNormal_sec_zero : IsNormal (fun δ => S δ 0) := by
  have hEq : (fun δ => S δ 0) = fun δ =>
      LogicUnity.Lanes.AstraA6.rangeHierarchy (LogicUnity.Lanes.AstraA6.higherDerivative 0)
        RnTernaryVeblen.F δ 0 := by
    ext δ
    exact congrFun (sec_eq_rangeHierarchy δ) 0
  rw [hEq]
  exact LogicUnity.Lanes.AstraA6.rangeHierarchy_diag_normal
    (LogicUnity.Lanes.AstraA6.higherDerivative_step 0)
    RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos

theorem ackermannSeq_fixed (i : O) : S (ackermannSeq i) 0 = ackermannSeq i :=
  deriv_fp isNormal_sec_zero i

/-- For ANY epsilon `a`, the relative wall at `a * (a * a)` unconditionally lies on `SuccGrid a`. -/
theorem succGrid_a_mul_a_mul_a {a : O} (E : (ω:O)^a = a) :
    SuccGrid a (relativeWallIndex a (a * (a * a))) := by
  have cE := nextEps_isEps a
  have ac := lt_nextEps a
  have a0 := (admissible_epsilon E).1.pos
  have aa_eq : a * a = (ω:O)^(a + a) := by rw [opow_add,E]
  have prod_c : a * (ω:O)^(a + a) < nextEps a := by
    rw [←aa_eq]
    exact (epsMult₁₉ cE).1 ac ((epsMult₁₉ cE).1 ac ac)
  have aa_c : a + a < nextEps a := (principal_of_eps cE) ac ac
  have wa : relativeWallIndex a a = a := by
    have Z := relativeWall_add_base (x:=0) E (a0.trans ac)
    rwa [relativeWall_lt_base E a0,zero_add] at Z
  rw [aa_eq,relativeWall_principal_grid E prod_c,relativeWall_add E aa_c,wa]
  have hle : a ≤ a + a := le_self_add
  rw [succGrid_add_large E hle]
  exact ⟨1, by rw [mul_add_one,mul_one]⟩

/-- Every Ackermann fixed point `a = Sec 1 F a 0 ≤ nativeChainIndex 1` satisfies
`a^a ≤ muVal R a`. -/
theorem ackermann_fixed_point_a_pow_a {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (fix : S a 0 = a) (ah : a ≤ nativeChainIndex 1) :
    a^a ≤ muVal R a := by
  have a_pos : 0 < a := fix ▸ S_pos a
  have E : (ω:O)^a = a := by
    have := S_eps a_pos 0
    rwa [fix] at this
  have a1 := (admissible_epsilon E).1
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  rw [(isNormal_opow a1).apply_of_isSuccLimit aL]
  refine Ordinal.iSup_le fun δ => ?_
  rcases eq_zero_or_pos δ.1 with h0|hδ
  · rw [h0,opow_zero]
    exact one_lt_omega0.le.trans (omega0_le_muVal hR aA E)
  · have fix_δ : S δ.1 a = a := by
      have h := T_fixed_of_lt (η:=0) (i:=0) δ.2 (by rwa [fix])
      simpa only [T,veblenWith_zero,fix] using h
    have h := sec_delta_climb hR hδ (by rw [fix_δ]; exact δ.2) (by rwa [fix_δ])
    rwa [fix_δ] at h

/-- Every Ackermann fixed point `a = Sec 1 F a 0 ≤ nativeChainIndex 1` satisfies
`a^a < muVal R a` and `a^a * ω ≤ muVal R a` (matching Wilken's `ω^(a * a + 1)`). -/
theorem ackermann_fixed_point_a_pow_a_mul_omega {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (fix : S a 0 = a) (ah : a ≤ nativeChainIndex 1) :
    a^a < muVal R a ∧ a^a * ω ≤ muVal R a := by
  have a_pos : 0 < a := fix ▸ S_pos a
  have E : (ω:O)^a = a := by
    have := S_eps a_pos 0
    rwa [fix] at this
  have a0 := (admissible_epsilon E).1.pos
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have hle : (ω:O)^(a * a) ≤ muVal R a := by
    rw [opow_mul,E]
    exact ackermann_fixed_point_a_pow_a hR fix ah
  have hlim : IsSuccLimit (a * a) :=
    isSuccLimit_mul_left (E ▸ isSuccLimit_omega0_opow a0) a0
  have hSG : SuccGrid a (relativeWallIndex a (a * (a * a))) := succGrid_a_mul_a_mul_a E
  have hlt := strict_of_le_of_succGrid hR aA E hlim hSG hle
  have hstep := strict_step_to_succ_opow hR aA E hlt
  rw [opow_mul,E] at hlt
  rw [opow_add_one,opow_mul,E] at hstep
  exact ⟨hlt, hstep⟩

/-- Concrete specialization to `ackermannSeq i = φ(1, 0, 0, i)` (`i = 0` is the Ackermann
ordinal `φ(1, 0, 0, 0)`). -/
theorem ackermannSeq_a_pow_a_mul_omega {R : Rows} (hR : presents (·≤2) false R)
    (i : O) (ah : ackermannSeq i ≤ nativeChainIndex 1) :
    (ackermannSeq i)^(ackermannSeq i) < muVal R (ackermannSeq i) ∧
      (ackermannSeq i)^(ackermannSeq i) * ω ≤ muVal R (ackermannSeq i) :=
  ackermann_fixed_point_a_pow_a_mul_omega hR (ackermannSeq_fixed i) ah

#print axioms strict_of_le_of_succGrid
#print axioms step_of_le_of_succGrid
#print axioms strict_at_any_limit_code_of_normal_fixed
#print axioms mulMarkAddCode_eval
#print axioms mulMarkAddCode_fits
#print axioms veblen_sec_delta_eta_climb
#print axioms sec_delta_climb
#print axioms succGrid_mul_succ
#print axioms sec_succ_mul_omega_climb
#print axioms succGrid_a_mul_a_mul_a
#print axioms ackermann_fixed_point_a_pow_a
#print axioms ackermann_fixed_point_a_pow_a_mul_omega
#print axioms ackermannSeq_a_pow_a_mul_omega
end
end LogicUnity.CrossRepo.WilkenBridgeAllLimitRoomClimbing
