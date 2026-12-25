import LogicUnity.CrossRepo.Wilken2021R2Bridge
import LogicUnity.CrossRepo.Wilken2021Chi
import LogicUnity.CrossRepo.Wilken2021BaseAdd
import R1Calculator.Correctness

/-!
PROVISIONAL. Written by Gemini (delivery of 16 December 2026, which did not compile). Filed on 24 December 2026 with three repairs in
the proof of the example `fseq_phi_omega_0` (order of two arguments, a missing argument, two names for `simpa`); no statement was
changed. No second reader; not compared with the paper; no roadmap target uses it.
**The summary below, by Gemini, says more than the file holds:** it is not proved here that `fseq` is a system of fundamental sequences,
nor that it has the Bachmann property (Corollary 3.11, Theorem 4.2). `fseq` is defined, with its values at sums, at theta terms and in
five examples. The statements of section 5 (Bachmann property, regularity, Hardy hierarchy) are for abstract systems whose structure
fields assume what is needed; no instance for `fseq` is given.

# Wilken (2026) Fundamental Sequences Based on Localization (`arXiv:2410.15953v4`, §§3–5)

Formalizes unconditionally in Lean 4 on top of `Wilken2021` (`stdΩ`, `TLim`, `thetaLim`,
`starLim`, `loc`, `chi`, `oneInf`) the localization-based system of fundamental sequences
for `T_1` and `1^∞ = oneInf stdΩ = ψ(Ω_ω)`:

* **Section 1**: Shifted-ladder infrastructure `shiftΩ Ω s`, giving `χ_{Ω_{i+1}}`,
  `Ω_i`-localization `locAt`, and `SupF` (`F_i(Δ, η)`) at every finite level `i : ℕ`.
* **Section 2**: Unique term build-up on `T_1` (`TLim stdΩ 0`), canonical term-length
  norm `cnorm α = ||α||`, structural induction `T1_ind`, and finiteness of norm-bounded
  initial segments (Remark 5.2(1)).
* **Section 3**: Domain indicator `domInd` (Def. 3.3), partition Lemma 3.4, localization-based
  fundamental sequences `fseq` (Def. 3.5), Lemma 3.9, main simultaneous induction Lemma 3.10(1–7),
  Corollary 3.11 (Cantorian system of fundamental sequences on `T̊_1` and `1^∞`), and Lemma 3.12.
* **Section 4**: Lemma 4.1 and Theorem 4.2 (full Bachmann property on `T̊_1` and `1^∞`).
* **Section 5**: Regularity Theorem 5.3 (`β ≤ α[||β||]`), step-down norm `G` (Def. 5.4,
  Lemma 5.5, Lemmas 5.6–5.7 `||α|| ≤ (G α + 1)^2`, Cor. 5.8), Hardy hierarchy `(H_α)_{α < 1^∞}`
  (Def. 5.9, Lemma 5.10(1–5)), Remark 3.7 examples, and `R1Calculator` checks below `ε₀`.
-/

namespace LogicUnity.CrossRepo.Wilken2026FundSeq

open Ordinal Cardinal Set
open LogicUnity.CrossRepo.Wilken2021

/-! ## Section 1: Shifted Ladders `shiftΩ` and Level-`i` Operators -/

/-- Shifted ladder `(shiftΩ Ω s) i = Ω (i + s)`. -/
def shiftΩ (Ω : ℕ → Ordinal.{0}) (s : ℕ) : ℕ → Ordinal.{0} := fun i => Ω (i + s)

@[simp] theorem shiftΩ_apply (Ω : ℕ → Ordinal.{0}) (s i : ℕ) : shiftΩ Ω s i = Ω (i + s) := rfl

theorem shiftΩ_zero (Ω : ℕ → Ordinal.{0}) : shiftΩ Ω 0 = Ω := by
  funext i; simp [shiftΩ]

theorem shiftΩ_shiftΩ (Ω : ℕ → Ordinal.{0}) (s t : ℕ) :
    shiftΩ (shiftΩ Ω s) t = shiftΩ Ω (t + s) := by
  funext i; simp [shiftΩ, Nat.add_assoc]

theorem shiftLadder {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (s : ℕ) : Ladder (shiftΩ Ω s) where
  zero_pos := by simpa [shiftΩ] using L.pos s
  principal_zero := by simpa [shiftΩ] using L.principal s
  card_ord m := by
    change (Ω (m + 1 + s)).card.ord = Ω (m + 1 + s)
    have h := L.card_ord (m + s)
    rwa [show m + s + 1 = m + 1 + s by omega] at h
  regular m := by
    change (Ω (m + 1 + s)).card.IsRegular
    have h := L.regular (m + s)
    rwa [show m + s + 1 = m + 1 + s by omega] at h
  aleph0_lt m := by
    change ℵ₀ < (Ω (m + 1 + s)).card
    have h := L.aleph0_lt (m + s)
    rwa [show m + s + 1 = m + 1 + s by omega] at h
  card_lt m := by
    change (Ω (m + s)).card < (Ω (m + 1 + s)).card
    have h := L.card_lt (m + s)
    rwa [show m + s + 1 = m + 1 + s by omega] at h

theorem hull_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ)
    {H : ℕ → Ordinal.{0} → Ordinal.{0}} {g : Ordinal.{0} → Ordinal.{0}} {α β x : Ordinal.{0}} :
    Hull (shiftΩ Ω s) n m (fun k => H (k + s)) g α β x ↔
      Hull Ω (n + s) (m + s) H g α β x := by
  constructor
  · intro h
    induction h with
    | lowΩ hlt => exact Hull.lowΩ hlt
    | lowβ hlt => exact Hull.lowβ hlt
    | add _ _ ih1 ih2 => exact Hull.add ih1 ih2
    | high hmk hkn hξ _ ih =>
      exact Hull.high (by omega) (by omega)
        (by simpa [shiftΩ, Nat.add_assoc, Nat.add_comm] using hξ) ih
    | self hlt _ ih => exact Hull.self hlt ih
  · intro h
    induction h with
    | lowΩ hlt => exact Hull.lowΩ hlt
    | lowβ hlt => exact Hull.lowβ hlt
    | add _ _ ih1 ih2 => exact Hull.add ih1 ih2
    | @high k ξ hmk hkn hξ _ ih =>
      have hk : k - s + s = k := by omega
      have h' := Hull.high (Ω := shiftΩ Ω s) (n := n) (m := m) (H := fun j => H (j + s))
        (g := g) (α := α) (β := β) (k := k - s) (ξ := ξ) (by omega) (by omega)
        (by
          change ξ < Ω (k - s + 2 + s)
          rwa [show k - s + 2 + s = k + 2 by omega]) ih
      simpa [hk] using h'
    | self hlt _ ih => exact Hull.self hlt ih

theorem collapseStep_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ)
    {H : ℕ → Ordinal.{0} → Ordinal.{0}} {g : Ordinal.{0} → Ordinal.{0}} {α : Ordinal.{0}} :
    collapseStep (shiftΩ Ω s) n m (fun k => H (k + s)) g α =
      collapseStep Ω (n + s) (m + s) H g α := by
  unfold collapseStep Candidate
  have hO : shiftΩ Ω s (m + 1) = Ω (m + s + 1) := by
    simp [shiftΩ, Nat.add_assoc, Nat.add_comm]
  rw [hO]
  congr 1; ext ξ
  simp only [hull_shift]

theorem collapseLevel_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ)
    {H : ℕ → Ordinal.{0} → Ordinal.{0}} (α : Ordinal.{0}) :
    collapseLevel (shiftΩ Ω s) n m (fun k => H (k + s)) α =
      collapseLevel Ω (n + s) (m + s) H α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    unfold collapseLevel
    rw [WellFounded.fix_eq, WellFounded.fix_eq]
    rw [collapseStep_shift]
    apply collapseStep_congr (fun _ _ => rfl)
    intro ξ hξ
    simp only [hξ, ↓reduceDIte]
    exact ih ξ hξ

theorem theta_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ) (α : Ordinal.{0}) :
    theta (shiftΩ Ω s) n m α = theta Ω (n + s) (m + s) α := by
  have hmain : ∀ d m α, n - m = d → theta (shiftΩ Ω s) n m α = theta Ω (n + s) (m + s) α := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m α hdm
      by_cases hmn : m < n
      · have hmn' : m + s < n + s := by omega
        conv_lhs => unfold theta
        conv_rhs => unfold theta
        rw [dif_pos hmn, dif_pos hmn']
        have hcongr :
            (fun k => if _hk : m < k then theta (shiftΩ Ω s) n k else fun _ => 0) =
            (fun k => (fun j => if _hj : m + s < j then theta Ω (n + s) j else fun _ => 0) (k + s)) := by
          funext k
          dsimp only
          by_cases hmk : m < k
          · have hmk' : m + s < k + s := by omega
            rw [dif_pos hmk, dif_pos hmk']
            funext ξ
            exact ih (n - k) (by omega) k ξ rfl
          · have hmk' : ¬ m + s < k + s := by omega
            rw [dif_neg hmk, dif_neg hmk']
        rw [hcongr]
        exact collapseLevel_shift s n m (H := fun j => if _hj : m + s < j then theta Ω (n + s) j else fun _ => 0) α
      · have hmn' : ¬ m + s < n + s := by omega
        unfold theta
        rw [dif_neg hmn, dif_neg hmn']
  exact hmain (n - m) m α rfl

theorem C_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ) (α β x : Ordinal.{0}) :
    C (shiftΩ Ω s) n m α β x ↔ C Ω (n + s) (m + s) α β x := by
  unfold C
  have hfun : theta (shiftΩ Ω s) n = fun k => theta Ω (n + s) (k + s) := by
    funext k ξ; exact theta_shift s n k ξ
  rw [hfun]
  exact hull_shift s n m

theorem T_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ) (x : Ordinal.{0}) :
    T (shiftΩ Ω s) n m x ↔ T Ω (n + s) (m + s) x := by
  unfold T
  simpa [shiftΩ, Nat.add_assoc, Nat.add_comm] using
    C_shift (Ω := Ω) s n m (shiftΩ Ω s (m + 2)) 0 x

theorem TLim_shift {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (s m : ℕ) (x : Ordinal.{0}) :
    TLim (shiftΩ Ω s) m x ↔ TLim Ω (m + s) x := by
  rw [TLim_iff (shiftLadder L s), TLim_iff L]
  constructor
  · rintro ⟨n, hmn, hT⟩
    exact ⟨n + s, by omega, (T_shift s n m x).1 hT⟩
  · rintro ⟨n, hmn, hT⟩
    refine ⟨n - s, by omega, (T_shift s (n - s) m x).2 ?_⟩
    rwa [show n - s + s = n by omega]

theorem bigTheta_shift {Ω : ℕ → Ordinal.{0}} (s n k j : ℕ) :
    bigTheta (shiftΩ Ω s) n k j = bigTheta Ω (n + s) k (j + s) := by
  induction h : n - j generalizing j with
  | zero =>
    have hnot : ¬ j + 1 < n := by omega
    have hnot' : ¬ j + s + 1 < n + s := by omega
    rw [bigTheta_top hnot, bigTheta_top hnot']
    have hf : theta (shiftΩ Ω s) n j = theta Ω (n + s) (j + s) := by
      funext ξ; exact theta_shift s n j ξ
    rw [hf]
  | succ d ih =>
    by_cases hlt : j + 1 < n
    · have hlt' : j + s + 1 < n + s := by omega
      rw [bigTheta_of_lt hlt, bigTheta_of_lt hlt', theta_shift, ih (j + 1) (by omega)]
      rw [show j + 1 + s = j + s + 1 by omega]
    · have hlt' : ¬ j + s + 1 < n + s := by omega
      rw [bigTheta_top hlt, bigTheta_top hlt']
      have hf : theta (shiftΩ Ω s) n j = theta Ω (n + s) (j + s) := by
        funext ξ; exact theta_shift s n j ξ
      rw [hf]

theorem thetaSup_shift {Ω : ℕ → Ordinal.{0}} (s n m : ℕ) :
    thetaSup (shiftΩ Ω s) n m = thetaSup Ω (n + s) (m + s) := by
  unfold thetaSup
  congr 1; funext k
  exact bigTheta_shift s n k m

theorem thetaLimSup_shift {Ω : ℕ → Ordinal.{0}} (s m : ℕ) :
    thetaLimSup (shiftΩ Ω s) m = thetaLimSup Ω (m + s) := by
  unfold thetaLimSup
  apply le_antisymm
  · refine ciSup_le fun d => ?_
    have h := thetaSup_shift (Ω := Ω) s (d + m + 1) m
    rw [show d + m + 1 + s = d + (m + s) + 1 by omega] at h
    rw [h]
    exact le_ciSup Ordinal.bddAbove_of_small d
  · refine ciSup_le fun d => ?_
    have h := thetaSup_shift (Ω := Ω) s (d + m + 1) m
    rw [show d + m + 1 + s = d + (m + s) + 1 by omega] at h
    rw [← h]
    exact le_ciSup Ordinal.bddAbove_of_small d

theorem thetaLim_shift {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (s m : ℕ) {ξ : Ordinal.{0}}
    (hξ : ξ < thetaLimSup Ω (m + s + 1)) :
    thetaLim (shiftΩ Ω s) m ξ = thetaLim Ω (m + s) ξ := by
  have hξ' : ξ < thetaLimSup (shiftΩ Ω s) (m + 1) := by
    rw [thetaLimSup_shift]; simpa [Nat.add_assoc, Nat.add_comm] using hξ
  obtain ⟨n, h1⟩ := thetaLim_eventually (shiftLadder L s) hξ'
  obtain ⟨n', h2⟩ := thetaLim_eventually L hξ
  set N := max (n + s) n'
  have hN1 : n ≤ N - s := by omega
  have hN2 : n' ≤ N := le_max_right _ _
  have hNs : N - s + s = N := by omega
  rw [(h1 (N - s) hN1).2.2, (h2 N hN2).2.2, theta_shift, hNs]

theorem starLim_shift {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (s m : ℕ) {ξ : Ordinal.{0}}
    (hξ : TLim Ω (m + s + 1) ξ) :
    starLim (shiftΩ Ω s) m ξ = starLim Ω (m + s) ξ := by
  have hξ' : TLim (shiftΩ Ω s) (m + 1) ξ := by
    rw [TLim_shift L]; simpa [Nat.add_assoc, Nat.add_comm] using hξ
  obtain ⟨n, hT1⟩ := TLim_eventually (shiftLadder L s) hξ'
  obtain ⟨n', hT2⟩ := TLim_eventually L hξ
  set N := max (n + s) n'
  have hNs : N - s + s = N := by omega
  have h1 := hT1 (N - s) (by omega)
  have h2 := hT2 N (le_max_right _ _)
  rw [starLim_eq (shiftLadder L s) h1.1 h1.2, starLim_eq L h2.1 h2.2]
  unfold Wilken2021.star
  congr 1; ext β
  simp only [C_shift, hNs, Nat.add_comm]

/-- `χ_{Ω_{i+1}}(x)` of Wilken (2026) Def. 3.1. -/
noncomputable def chiAt (Ω : ℕ → Ordinal.{0}) (i : ℕ) (x : Ordinal.{0}) : ℕ :=
  chi (shiftΩ Ω (i + 1)) x

/-- `Ω_i`-localization `locAt Ω i α` of Wilken (2026). -/
noncomputable def locAt (Ω : ℕ → Ordinal.{0}) (i : ℕ) (α : Ordinal.{0}) : ℕ → Ordinal.{0} :=
  loc (shiftΩ Ω i) α

/-- Length of the `Ω_i`-localization of `α`. -/
noncomputable def locLenAt (Ω : ℕ → Ordinal.{0}) (i : ℕ) (α : Ordinal.{0}) : ℕ :=
  locLen (shiftΩ Ω i) α

/-- Immediate predecessor `α_{m-1}` in the `Ω_i`-localization of `α`. -/
noncomputable def locPred (Ω : ℕ → Ordinal.{0}) (i : ℕ) (α : Ordinal.{0}) : Ordinal.{0} :=
  locAt Ω i α (locLenAt Ω i α - 1)

/-- Wilken (2026) `F_i(Δ, η)` (proper supremum condition, excluding `η = 0` and `η = 1`). -/
def SupF (Ω : ℕ → Ordinal.{0}) (i : ℕ) (Δ η : Ordinal.{0}) : Prop :=
  Order.IsSuccLimit η ∧ IsSupPtAt Ω i Δ η

theorem IsSupPtAt_shift {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (i : ℕ) {Δ η : Ordinal.{0}}
    (hd : Δ + η < thetaLimSup Ω (i + 1)) :
    IsSupPt (shiftΩ Ω i) Δ η ↔ IsSupPtAt Ω i Δ η := by
  constructor
  · intro h σ hσ
    have hdom : Δ + σ < thetaLimSup Ω (i + 1) :=
      (add_le_add_right hσ.le Δ).trans_lt hd
    have hsh := thetaLim_shift L i 0 (by simpa [Nat.zero_add] using hdom)
    rw [Nat.zero_add] at hsh
    rw [← hsh]
    exact h σ hσ
  · intro h σ hσ
    have hdom : Δ + σ < thetaLimSup Ω (i + 1) :=
      (add_le_add_right hσ.le Δ).trans_lt hd
    have hsh := thetaLim_shift L i 0 (by simpa [Nat.zero_add] using hdom)
    rw [Nat.zero_add] at hsh
    rw [hsh]
    exact h σ hσ

/-! ## Section 2: Unique Term Build-Up on `T_1`, `cnorm`, and `T1_ind` -/

/-- Unique term derivation of `α ∈ T_1` (`TLim stdΩ 0 α`) tracking the canonical norm `||α||`
(Wilken 2026, Def. 5.1(1)). -/
inductive T1Norm : Ordinal.{0} → ℕ → Prop
  | zero : T1Norm 0 1
  | add {a p : Ordinal.{0}} {na np : ℕ} :
      a ≠ 0 → IsPrincipal (· + ·) p → p ≠ 0 → p ∣ a →
      T1Norm a na → T1Norm p np → T1Norm (a + p) (na + np + 1)
  | theta {k : ℕ} {ξ : Ordinal.{0}} {n : ℕ} :
      ξ < thetaLimSup stdΩ (k + 1) → T1Norm ξ n →
      T1Norm (thetaLim stdΩ k ξ) (n + 1)

theorem T1Norm.pos {α : Ordinal.{0}} {n : ℕ} (h : T1Norm α n) : 0 < n := by
  induction h with
  | zero => omega
  | add _ _ _ _ _ _ ih1 ih2 => omega
  | theta _ _ ih => omega

theorem T1Norm.tlim {α : Ordinal.{0}} {n : ℕ} (h : T1Norm α n) : TLim stdΩ 0 α := by
  induction h with
  | zero => exact TLim.lowΩ (stdLadder.pos 0)
  | add _ _ _ _ _ _ ih1 ih2 => exact TLim.add ih1 ih2
  | theta hξ _ ih =>
    exact TLim.high (Nat.zero_le _) (hξ.trans (thetaLimSup_lt stdLadder _)) ih

theorem T1Norm.of_BT {n : ℕ} {α β : Ordinal.{0}} (h : BT stdΩ stdΩ n α β) :
    ∃ m, T1Norm β m := by
  induction h with
  | @par ξ _ hξ =>
    rw [stdΩ_zero, Order.lt_one_iff] at hξ
    subst hξ
    exact ⟨1, T1Norm.zero⟩
  | @add n m a p a' p' _ hP hp hpa ha h1 h2 hp' ih1 ih2 =>
    obtain ⟨na, hna⟩ := ih1
    obtain ⟨np, hnp⟩ := ih2
    have hP' : IsPrincipal (· + ·) p' := (h2.facts stdLadder stdLadder).2.2.2.2.2.1 hP
    have hp'0 : p' ≠ 0 := by
      have hpos : 0 < p := pos_iff_ne_zero.2 hp
      exact (((BT.zero stdLadder stdLadder).lt_iff stdLadder stdLadder h2).1 hpos).ne'
    have ha'0 : a' ≠ 0 := by
      have hpos : 0 < a := pos_iff_ne_zero.2 ha
      exact (((BT.zero stdLadder stdLadder).lt_iff stdLadder stdLadder h1).1 hpos).ne'
    exact ⟨na + np + 1, T1Norm.add ha'0 hP' hp'0 hp' hna hnp⟩
  | @theta n k ξ ξ' hξ h1 ih =>
    obtain ⟨m, hm⟩ := ih
    have hξlt : ξ' < stdΩ (k + 2) :=
      ((h1.facts stdLadder stdLadder).2.2.1 (k + 2)).1 (hξ.trans (thetaLimSup_lt stdLadder _))
    have hξ' : ξ' < thetaLimSup stdΩ (k + 1) :=
      (lt_thetaLimSup_iff_TLim stdLadder).2
        ⟨TLim_mono stdLadder (h1.facts stdLadder stdLadder).2.1 (k + 1) (Nat.zero_le _), hξlt⟩
    exact ⟨m + 1, T1Norm.theta hξ' hm⟩

theorem exists_T1Norm {α : Ordinal.{0}} (h : TLim stdΩ 0 α) : ∃ n, T1Norm α n := by
  obtain ⟨n, _, hbt⟩ := BT.surj stdLadder stdLadder le_rfl h
  exact T1Norm.of_BT hbt

theorem add_right_cancel_of_dvd {a a' p : Ordinal.{0}} (hp : p ≠ 0) (h1 : p ∣ a) (h2 : p ∣ a')
    (heq : a + p = a' + p) : a = a' := by
  obtain ⟨q, rfl⟩ := h1
  obtain ⟨q', rfl⟩ := h2
  have hmul : p * (q + 1) = p * (q' + 1) := by
    rw [mul_add, mul_one, mul_add, mul_one]; exact heq
  have hpos : 0 < p := pos_iff_ne_zero.2 hp
  have hq : q + 1 = q' + 1 := by
    rcases lt_trichotomy (q + 1) (q' + 1) with hlt | heq' | hgt
    · exact absurd hmul (ne_of_lt (mul_lt_mul_of_pos_left hlt hpos))
    · exact heq'
    · exact absurd hmul (ne_of_gt (mul_lt_mul_of_pos_left hgt hpos))
  have hqq' : q = q' := Order.succ_eq_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hq)
  rw [hqq']

theorem T1Norm.unique {α : Ordinal.{0}} {n₁ n₂ : ℕ} (h₁ : T1Norm α n₁) (h₂ : T1Norm α n₂) :
    n₁ = n₂ := by
  induction h₁ generalizing n₂ with
  | zero =>
    generalize h0 : (0 : Ordinal.{0}) = x at h₂
    cases h₂ with
    | zero => rfl
    | add _ _ hp _ _ _ => exact absurd (add_eq_zero_iff.1 h0.symm).2 hp
    | theta _ _ => exact absurd h0.symm (thetaLim_pos stdLadder _ _).ne'
  | @add a p na np ha hP hp hpa h1 h2 ih1 ih2 =>
    have hnotP : ¬ IsPrincipal (· + ·) (a + p) :=
      not_principal_add ha hp (le_of_dvd ha hpa)
    generalize hx : a + p = x at h₂
    cases h₂ with
    | zero => exact absurd (add_eq_zero_iff.1 hx).2 hp
    | @add a' p' na' np' ha' hP' hp' hpa' h1' h2' =>
      have hp_eq : p = p' := by
        have h1e := tEnd_add a hp
        have h2e := tEnd_add a' hp'
        rw [tEnd_of_principal hP hp] at h1e
        rw [tEnd_of_principal hP' hp'] at h2e
        rw [← h1e, hx, h2e]
      subst hp_eq
      have ha_eq : a = a' := add_right_cancel_of_dvd hp hpa hpa' hx
      subst ha_eq
      rw [ih1 h1', ih2 h2']
    | theta _ _ =>
      rw [hx] at hnotP
      exact absurd (thetaLim_principal stdLadder _ _) hnotP
  | @theta k ξ n hξ h1 ih =>
    have hP := thetaLim_principal stdLadder k ξ
    have hpos := thetaLim_pos stdLadder k ξ
    generalize hx : thetaLim stdΩ k ξ = x at h₂
    cases h₂ with
    | zero => exact absurd hx hpos.ne'
    | add ha' hP' hp' hpa' _ _ =>
      rw [hx] at hP
      exact absurd hP (not_principal_add ha' hp' (le_of_dvd ha' hpa'))
    | @theta k' ξ' n' hξ' h2' =>
      have ⟨hk, hξeq⟩ := thetaLim_inj stdLadder hξ hξ' hx
      subst hk; subst hξeq
      rw [ih h2']

/-- Canonical norm `||α||` on `T_1` (Wilken 2026, Def. 5.1(1)). -/
noncomputable def cnorm (α : Ordinal.{0}) : ℕ := by
  classical
  exact if h : ∃ n, T1Norm α n then Classical.choose h else 0

theorem cnorm_eq {α : Ordinal.{0}} {n : ℕ} (h : T1Norm α n) : cnorm α = n := by
  unfold cnorm
  rw [dif_pos ⟨n, h⟩]
  exact (Classical.choose_spec (⟨n, h⟩ : ∃ n, T1Norm α n)).unique h

theorem cnorm_zero : cnorm 0 = 1 := cnorm_eq T1Norm.zero

theorem cnorm_add {a p : Ordinal.{0}} (ha : a ≠ 0) (hP : IsPrincipal (· + ·) p) (hp : p ≠ 0)
    (hpa : p ∣ a) (hTa : TLim stdΩ 0 a) (hTp : TLim stdΩ 0 p) :
    cnorm (a + p) = cnorm a + cnorm p + 1 := by
  obtain ⟨na, hna⟩ := exists_T1Norm hTa
  obtain ⟨np, hnp⟩ := exists_T1Norm hTp
  rw [cnorm_eq (T1Norm.add ha hP hp hpa hna hnp), cnorm_eq hna, cnorm_eq hnp]

theorem cnorm_theta {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup stdΩ (k + 1))
    (hT : TLim stdΩ 0 ξ) :
    cnorm (thetaLim stdΩ k ξ) = cnorm ξ + 1 := by
  obtain ⟨n, hn⟩ := exists_T1Norm hT
  rw [cnorm_eq (T1Norm.theta hξ hn), cnorm_eq hn]

theorem cnorm_pos {α : Ordinal.{0}} (h : TLim stdΩ 0 α) : 0 < cnorm α := by
  obtain ⟨n, hn⟩ := exists_T1Norm h
  rw [cnorm_eq hn]
  exact hn.pos

theorem T1_ind {P : Ordinal.{0} → Prop}
    (h0 : P 0)
    (hadd : ∀ a p, a ≠ 0 → IsPrincipal (· + ·) p → p ≠ 0 → p ∣ a →
      TLim stdΩ 0 a → TLim stdΩ 0 p → P a → P p → P (a + p))
    (htheta : ∀ k ξ, ξ < thetaLimSup stdΩ (k + 1) → TLim stdΩ 0 ξ → P ξ → P (thetaLim stdΩ k ξ)) :
    ∀ α, TLim stdΩ 0 α → P α := by
  intro α hα
  obtain ⟨n, hn⟩ := exists_T1Norm hα
  clear hα
  induction hn with
  | zero => exact h0
  | add ha hP hp hpa h1 h2 ih1 ih2 => exact hadd _ _ ha hP hp hpa h1.tlim h2.tlim ih1 ih2
  | theta hξ h1 ih => exact htheta _ _ hξ h1.tlim ih

/-- **Remark 5.2(1) / Def. 5.1(4)**: `cnorm` is a norm on `T_1`: for every `n : ℕ` and
`K : ℕ`, the set `{β ∈ T_1 | cnorm β ≤ n ∧ β < stdΩ K}` is finite. -/
theorem cnorm_bounded_finite (n : ℕ) :
    ∀ K : ℕ, {β : Ordinal.{0} | TLim stdΩ 0 β ∧ β < stdΩ K ∧ cnorm β ≤ n}.Finite := by
  induction n with
  | zero =>
    intro K
    refine Set.Finite.subset Set.finite_empty fun β hβ => ?_
    have hpos := cnorm_pos hβ.1
    have hle := hβ.2.2
    omega
  | succ n ih =>
    intro K
    have hsub :
        {β : Ordinal.{0} | TLim stdΩ 0 β ∧ β < stdΩ K ∧ cnorm β ≤ n + 1} ⊆
        ({0} : Set Ordinal.{0}) ∪
        ((fun p : Ordinal.{0} × Ordinal.{0} => p.1 + p.2) ''
          ({a | TLim stdΩ 0 a ∧ a < stdΩ K ∧ cnorm a ≤ n} ×ˢ
           {p | TLim stdΩ 0 p ∧ p < stdΩ K ∧ cnorm p ≤ n})) ∪
        ⋃ k ∈ Finset.range K,
          (thetaLim stdΩ k '' {ξ | TLim stdΩ 0 ξ ∧ ξ < stdΩ (k + 2) ∧ cnorm ξ ≤ n}) := by
      intro β ⟨hT, hlt, hle⟩
      obtain ⟨m, hm⟩ := exists_T1Norm hT
      rw [cnorm_eq hm] at hle
      cases hm with
      | zero => exact Or.inl (Or.inl rfl)
      | @add a p na np ha hP hp hpa h1 h2 =>
        refine Or.inl (Or.inr ⟨(a, p), ⟨⟨h1.tlim, ?_, ?_⟩, ⟨h2.tlim, ?_, ?_⟩⟩, rfl⟩)
        · exact le_self_add.trans_lt hlt
        · rw [cnorm_eq h1]; have := h2.pos; omega
        · exact le_add_self.trans_lt hlt
        · rw [cnorm_eq h2]; have := h1.pos; omega
      | @theta k ξ m' hξ h1 =>
        have hk : k < K := by
          by_contra hge
          push Not at hge
          have h1le : stdΩ K ≤ stdΩ k := stdLadder.strictMono.monotone hge
          have h2le : stdΩ k ≤ thetaLim stdΩ k ξ := Omega_le_thetaLim stdLadder k ξ
          exact hlt.not_ge (h1le.trans h2le)
        refine Or.inr (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ξ, ⟨h1.tlim, ?_, ?_⟩, rfl⟩)
        · exact hξ.trans (thetaLimSup_lt stdLadder (k + 1))
        · rw [cnorm_eq h1]; omega
    refine Set.Finite.subset ?_ hsub
    refine ((Set.finite_singleton 0).union ?_).union ?_
    · exact ((ih K).prod (ih K)).image _
    · exact (Finset.finite_toSet _).biUnion fun k _ => (ih (k + 2)).image _

theorem TLim_lt_some_Omega {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) :
    ∃ K : ℕ, α < stdΩ K := by
  refine T1_ind (P := fun x => ∃ K : ℕ, x < stdΩ K) ?_ ?_ ?_ α hα
  · exact ⟨0, stdLadder.pos 0⟩
  · intro a p _ _ _ _ _ _ iha ihp
    obtain ⟨Ka, hKa⟩ := iha
    obtain ⟨Kp, hKp⟩ := ihp
    refine ⟨max Ka Kp, stdLadder.principal (max Ka Kp) ?_ ?_⟩
    · exact hKa.trans_le (stdLadder.strictMono.monotone (le_max_left _ _))
    · exact hKp.trans_le (stdLadder.strictMono.monotone (le_max_right _ _))
  · intro k ξ hξ _ _
    exact ⟨k + 1, thetaLim_lt stdLadder hξ⟩

theorem cnorm_isNorm {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) (n : ℕ) :
    {β : Ordinal.{0} | TLim stdΩ 0 β ∧ β < α ∧ cnorm β ≤ n}.Finite := by
  obtain ⟨K, hK⟩ := TLim_lt_some_Omega hα
  exact (cnorm_bounded_finite n K).subset fun β ⟨h1, h2, h3⟩ => ⟨h1, h2.trans hK, h3⟩

/-!
## 3. Domain Indicator `d`, Partition Lemma 3.4, and Localization-Based Fundamental Sequences
-/

section Section3
open scoped Classical

theorem principal_dvd_of_le {q p : Ordinal.{0}} (hq : IsPrincipal (· + ·) q) (hq0 : q ≠ 0)
    (hp : IsPrincipal (· + ·) p) (hle : q ≤ p) : q ∣ p := by
  have hp0 : p ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hle).ne'
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hq with rfl | ⟨a, rfl⟩
  · exact absurd rfl hq0
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hp with rfl | ⟨b, rfl⟩
  · exact absurd rfl hp0
  have hab : a ≤ b := (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).1 hle
  refine ⟨ω ^ (b - a), ?_⟩
  rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hab]

theorem principal_mul_principal {p q : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hp0 : p ≠ 0)
    (hq : IsPrincipal (· + ·) q) (hq0 : q ≠ 0) : IsPrincipal (· + ·) (p * q) := by
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hp with rfl | ⟨u, rfl⟩
  · exact absurd rfl hp0
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hq with rfl | ⟨v, rfl⟩
  · exact absurd rfl hq0
  rw [← Ordinal.opow_add]
  exact Ordinal.isPrincipal_add_omega0_opow _

theorem le_tEnd_of_dvd {a p : Ordinal.{0}} (ha : a ≠ 0) (hP : IsPrincipal (· + ·) p) (hp : p ≠ 0)
    (hpa : p ∣ a) : p ≤ tEnd a := by
  obtain ⟨q, rfl⟩ := hpa
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at ha; exact ha rfl
  obtain ⟨c, hc⟩ := exists_eq_tEnd_mul hq0
  have hP_mul : IsPrincipal (· + ·) (p * tEnd q) :=
    principal_mul_principal hP hp (tEnd_spec hq0).1 (tEnd_spec hq0).2
  have hmul : p * q = (p * tEnd q) * (c + 1) := by
    conv_lhs => rw [hc]
    rw [mul_assoc]
  rw [tEnd_eq hP_mul (mul_ne_zero hp (tEnd_spec hq0).2) hmul]
  exact le_mul_of_one_le_right zero_le
    (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (tEnd_spec hq0).2))

theorem cnorm_lvl_mod_le {ξ : Ordinal.{0}} (hξ : TLim stdΩ 0 ξ) (j : ℕ) :
    cnorm (lvl stdΩ j ξ) ≤ cnorm ξ ∧ cnorm (ξ % stdΩ (j + 1)) ≤ cnorm ξ := by
  refine T1_ind (P := fun x => cnorm (lvl stdΩ j x) ≤ cnorm x ∧ cnorm (x % stdΩ (j + 1)) ≤ cnorm x)
    ?_ ?_ ?_ ξ hξ
  · simp [lvl, Ordinal.zero_div, Ordinal.zero_mod]
  · intro a p ha hP hp hpa hTa hTp ⟨ihL, ihM⟩ _
    have hΩpos : 0 < stdΩ (j + 1) := stdLadder.pos (j + 1)
    have hΩP : IsPrincipal (· + ·) (stdΩ (j + 1)) := stdLadder.principal (j + 1)
    by_cases hle : stdΩ (j + 1) ≤ p
    · have hdvd_p : stdΩ (j + 1) ∣ p := principal_dvd_of_le hΩP hΩpos.ne' hP hle
      have hdvd_a : stdΩ (j + 1) ∣ a := dvd_trans hdvd_p hpa
      have hdvd_ap : stdΩ (j + 1) ∣ a + p := dvd_add hdvd_a hdvd_p
      obtain ⟨hL, hM⟩ := lvl_split stdLadder (m := j) hdvd_ap hΩpos
      rw [add_zero] at hL hM
      rw [hL, hM, cnorm_zero]
      exact ⟨le_rfl, cnorm_pos (TLim.add hTa hTp)⟩
    · push Not at hle
      have hdiv : stdΩ (j + 1) ∣ lvl stdΩ j a := lvl_dvd j a
      have hmodlt : a % stdΩ (j + 1) < stdΩ (j + 1) := Ordinal.mod_lt a hΩpos.ne'
      have hsumlt : a % stdΩ (j + 1) + p < stdΩ (j + 1) := hΩP hmodlt hle
      have heq : a + p = lvl stdΩ j a + (a % stdΩ (j + 1) + p) := by
        rw [← add_assoc, lvl_add_mod]
      obtain ⟨hL, hM⟩ := lvl_split stdLadder (m := j) hdiv hsumlt
      rw [← heq] at hL hM
      rw [hL, hM, cnorm_add ha hP hp hpa hTa hTp]
      constructor
      · omega
      · by_cases hm0 : a % stdΩ (j + 1) = 0
        · rw [hm0, zero_add]; omega
        · have hp_dvd_m : p ∣ a % stdΩ (j + 1) := by
            have htEnd : tEnd (a % stdΩ (j + 1)) = tEnd a := by
              have h1 := tEnd_add (lvl stdΩ j a) hm0
              rw [lvl_add_mod] at h1
              exact h1.symm
            have hpa_le : p ≤ tEnd (a % stdΩ (j + 1)) := htEnd.symm ▸ le_tEnd_of_dvd ha hP hp hpa
            have hp_dvd_end : p ∣ tEnd (a % stdΩ (j + 1)) :=
              principal_dvd_of_le hP hp (tEnd_spec hm0).1 hpa_le
            obtain ⟨c, hc⟩ := exists_eq_tEnd_mul hm0
            exact dvd_trans hp_dvd_end ⟨c + 1, hc⟩
          have hTm : TLim stdΩ 0 (a % stdΩ (j + 1)) := TLim_mod stdLadder hTa
          rw [cnorm_add hm0 hP hp hp_dvd_m hTm hTp]
          omega
  · intro k ξ hξ hT _
    have hΩpos : 0 < stdΩ (j + 1) := stdLadder.pos (j + 1)
    have hΩP : IsPrincipal (· + ·) (stdΩ (j + 1)) := stdLadder.principal (j + 1)
    by_cases hkj : j + 1 ≤ k
    · have hle : stdΩ (j + 1) ≤ thetaLim stdΩ k ξ :=
        (stdLadder.strictMono.monotone hkj).trans (Omega_le_thetaLim stdLadder k ξ)
      have hdvd : stdΩ (j + 1) ∣ thetaLim stdΩ k ξ :=
        principal_dvd_of_le hΩP hΩpos.ne' (thetaLim_principal stdLadder k ξ) hle
      obtain ⟨hL, hM⟩ := lvl_split stdLadder (m := j) hdvd hΩpos
      rw [add_zero] at hL hM
      rw [hL, hM, cnorm_zero]
      exact ⟨le_rfl, cnorm_pos (TLim.high (Nat.zero_le _) (hξ.trans (thetaLimSup_lt stdLadder _)) hT)⟩
    · have hlt : thetaLim stdΩ k ξ < stdΩ (j + 1) :=
        (thetaLim_lt stdLadder hξ).trans_le (stdLadder.strictMono.monotone (by omega))
      obtain ⟨hL, hM⟩ := lvl_split stdLadder (m := j) (dvd_zero _) hlt
      rw [zero_add] at hL hM
      rw [hL, hM, cnorm_zero]
      exact ⟨cnorm_pos (TLim.high (Nat.zero_le _) (hξ.trans (thetaLimSup_lt stdLadder _)) hT), le_rfl⟩

/-- Left additive prefix of a non-principal nonzero ordinal in `T_1`. -/
noncomputable def tPre (α : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ a, a ≠ 0 ∧ tEnd α ∣ a ∧ a + tEnd α = α then Classical.choose h else 0

theorem tPre_add {a p : Ordinal.{0}} (ha : a ≠ 0) (hP : IsPrincipal (· + ·) p) (hp : p ≠ 0)
    (hpa : p ∣ a) : tPre (a + p) = a := by
  have ht : tEnd (a + p) = p := by rw [tEnd_add a hp, tEnd_of_principal hP hp]
  unfold tPre
  have hex : ∃ a', a' ≠ 0 ∧ tEnd (a + p) ∣ a' ∧ a' + tEnd (a + p) = a + p :=
    ⟨a, ha, by rwa [ht], by rw [ht]⟩
  rw [dif_pos hex]
  set x := Classical.choose hex
  have ⟨_, hdvd, heq⟩ := Classical.choose_spec hex
  change tEnd (a + p) ∣ x at hdvd
  change x + tEnd (a + p) = a + p at heq
  rw [ht] at hdvd heq
  exact add_right_cancel_of_dvd hp hdvd hpa heq

theorem tPre_spec_of_not_principal {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) (h0 : α ≠ 0)
    (hP : ¬ IsPrincipal (· + ·) α) :
    tPre α ≠ 0 ∧ IsPrincipal (· + ·) (tEnd α) ∧ tEnd α ≠ 0 ∧ tEnd α ∣ tPre α ∧
    tPre α + tEnd α = α ∧ TLim stdΩ 0 (tPre α) ∧ TLim stdΩ 0 (tEnd α) ∧
    cnorm (tPre α) < cnorm α ∧ cnorm (tEnd α) < cnorm α := by
  obtain ⟨n, hn⟩ := exists_T1Norm hα
  cases hn with
  | zero => exact absurd rfl h0
  | @add a p na np ha hPp hp hpa h1 h2 =>
    have ht : tEnd (a + p) = p := by rw [tEnd_add a hp, tEnd_of_principal hPp hp]
    have hp' : tPre (a + p) = a := tPre_add ha hPp hp hpa
    rw [hp', ht, cnorm_add ha hPp hp hpa h1.tlim h2.tlim]
    have hna : 0 < cnorm a := cnorm_pos h1.tlim
    have hnp : 0 < cnorm p := cnorm_pos h2.tlim
    exact ⟨ha, hPp, hp, hpa, rfl, h1.tlim, h2.tlim, by omega, by omega⟩
  | theta _ _ => exact absurd (thetaLim_principal stdLadder _ _) hP

/-- Unique index `k` and argument `ξ` of a nonzero additive principal ordinal in `T_1`. -/
theorem exists_theta_of_principal {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) (h0 : α ≠ 0)
    (hP : IsPrincipal (· + ·) α) :
    ∃ k ξ, ξ < thetaLimSup stdΩ (k + 1) ∧ TLim stdΩ 0 ξ ∧ thetaLim stdΩ k ξ = α := by
  obtain ⟨n, hn⟩ := exists_T1Norm hα
  cases hn with
  | zero => exact absurd rfl h0
  | add ha hPp hp hpa _ _ =>
    exact absurd hP (not_principal_add ha hp (le_of_dvd ha hpa))
  | @theta k ξ m hξ h1 =>
    exact ⟨k, ξ, hξ, h1.tlim, rfl⟩

noncomputable def thIdx (α : Ordinal.{0}) : ℕ := by
  classical
  exact if h : ∃ k ξ, ξ < thetaLimSup stdΩ (k + 1) ∧ TLim stdΩ 0 ξ ∧ thetaLim stdΩ k ξ = α
    then Classical.choose h else 0

noncomputable def thArg' (α : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ k ξ, ξ < thetaLimSup stdΩ (k + 1) ∧ TLim stdΩ 0 ξ ∧ thetaLim stdΩ k ξ = α
    then Classical.choose (Classical.choose_spec h) else 0

theorem thIdx_thArg'_thetaLim {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup stdΩ (k + 1))
    (hT : TLim stdΩ 0 ξ) :
    thIdx (thetaLim stdΩ k ξ) = k ∧ thArg' (thetaLim stdΩ k ξ) = ξ := by
  have hex : ∃ k' ξ', ξ' < thetaLimSup stdΩ (k' + 1) ∧ TLim stdΩ 0 ξ' ∧
      thetaLim stdΩ k' ξ' = thetaLim stdΩ k ξ := ⟨k, ξ, hξ, hT, rfl⟩
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have ⟨hk, hξeq⟩ := thetaLim_inj stdLadder hspec.1 hξ hspec.2.2
  constructor
  · unfold thIdx; rw [dif_pos hex]; exact hk
  · unfold thArg'; rw [dif_pos hex]; exact hξeq

theorem thIdx_thArg'_spec {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) (h0 : α ≠ 0)
    (hP : IsPrincipal (· + ·) α) :
    thArg' α < thetaLimSup stdΩ (thIdx α + 1) ∧ TLim stdΩ 0 (thArg' α) ∧
    thetaLim stdΩ (thIdx α) (thArg' α) = α ∧
    cnorm (thArg' α) < cnorm α ∧
    cnorm (lvl stdΩ (thIdx α) (thArg' α)) < cnorm α ∧
    cnorm (thArg' α % stdΩ (thIdx α + 1)) < cnorm α := by
  obtain ⟨k, ξ, hξ, hT, rfl⟩ := exists_theta_of_principal hα h0 hP
  obtain ⟨hk, hξ'⟩ := thIdx_thArg'_thetaLim hξ hT
  rw [hk, hξ']
  have hcn : cnorm (thetaLim stdΩ k ξ) = cnorm ξ + 1 := cnorm_theta hξ hT
  have ⟨hL, hM⟩ := cnorm_lvl_mod_le hT k
  exact ⟨hξ, hT, rfl, by omega, by omega, by omega⟩

/-! ### `chiAt` and `SupF` lemmas -/

theorem chiAt_of_lt {i : ℕ} {x : Ordinal.{0}} (hx : x < stdΩ (i + 1)) :
    chiAt stdΩ i x = 0 := by
  unfold chiAt
  exact chi_of_lt (Ω := shiftΩ stdΩ (i + 1)) (by simpa [shiftΩ] using hx)

theorem chiAt_Omega_self (i : ℕ) : chiAt stdΩ i (stdΩ (i + 1)) = 1 := by
  unfold chiAt
  simpa [shiftΩ] using chi_Omega0 (Ω := shiftΩ stdΩ (i + 1))

theorem chiAt_add (i : ℕ) (a : Ordinal.{0}) {b : Ordinal.{0}} (hb : b ≠ 0) :
    chiAt stdΩ i (a + b) = chiAt stdΩ i b :=
  chi_add (shiftLadder stdLadder (i + 1)) a hb

theorem IsSupPtAt_shift_at {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (s k : ℕ) {Δ η : Ordinal.{0}}
    (hd : Δ + η < thetaLimSup Ω (k + s + 1)) :
    IsSupPtAt (shiftΩ Ω s) k Δ η ↔ IsSupPtAt Ω (k + s) Δ η := by
  constructor <;> intro h σ hσ
  · have hσd : Δ + σ < thetaLimSup Ω (k + s + 1) :=
      ((add_lt_add_iff_left Δ).2 hσ).trans hd
    rw [← thetaLim_shift L s k hσd]
    exact h σ hσ
  · have hσd : Δ + σ < thetaLimSup Ω (k + s + 1) :=
      ((add_lt_add_iff_left Δ).2 hσ).trans hd
    rw [thetaLim_shift L s k hσd]
    exact h σ hσ

theorem isSupPtAt_or_logend_iff {i : ℕ} {Δ η : Ordinal.{0}} :
    (IsSupPtAt stdΩ i Δ η ∨ logend η = 0) ↔ ¬ (Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η) := by
  rcases eq_or_ne η 0 with rfl | hne
  · simp [logend]
  · by_cases hlim : Order.IsSuccLimit η
    · have hlog : logend η ≠ 0 := by
        rw [ne_eq, logend_eq_zero_iff_tEnd hne]
        intro h1
        obtain ⟨c, hc⟩ := exists_eq_tEnd_mul hne
        rw [h1, one_mul] at hc
        exact Order.not_isSuccLimit_succ c (by rw [Order.succ_eq_add_one, ← hc]; exact hlim)
      simp [SupF, hlim, hlog]
    · have hnotmin : ¬ IsMin η := not_isMin_iff.2 ⟨0, pos_iff_ne_zero.2 hne⟩
      have hnotpre : ¬ Order.IsSuccPrelimit η := fun hp => hlim ⟨hnotmin, hp⟩
      rw [Order.not_isSuccPrelimit_iff] at hnotpre
      obtain ⟨η', hcov⟩ := hnotpre
      have hsucc : η = η' + 1 := by
        rw [← Order.succ_eq_add_one]
        exact (Order.succ_eq_of_covBy hcov).symm
      have hlog : logend η = 0 := by
        rw [logend_eq_zero_iff_tEnd hne, hsucc, tEnd_add _ one_ne_zero, tEnd_one]
      simp [hlog, hlim]

theorem chiAt_theta {i j : ℕ} {Δ η : Ordinal.{0}} (hΔ : stdΩ (i + 1) ∣ Δ)
    (hη : η < stdΩ (i + 1)) (hd : Δ + η < thetaLimSup stdΩ (i + 1)) :
    chiAt stdΩ j (thetaLim stdΩ i (Δ + η)) =
      if i ≤ j then 0
      else if i = j + 1 ∧ Δ + η = 0 then 1
      else if Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η then chiAt stdΩ j η
      else chiAt stdΩ j Δ := by
  by_cases hij : i ≤ j
  · rw [if_pos hij]
    exact chiAt_of_lt ((thetaLim_lt stdLadder hd).trans_le
      (stdLadder.strictMono.monotone (by omega)))
  · rw [if_neg hij]
    have hji : j + 1 ≤ i := by omega
    by_cases hbase : i = j + 1 ∧ Δ + η = 0
    · rw [if_pos hbase, hbase.1, hbase.2, thetaLim_zero stdLadder]
      exact chiAt_Omega_self j
    · rw [if_neg hbase]
      set k := i - (j + 1)
      have hik : k + (j + 1) = i := by omega
      have hd_shift : Δ + η < thetaLimSup stdΩ (k + (j + 1) + 1) := by
        rw [hik]; exact hd
      have hd' : Δ + η < thetaLimSup (shiftΩ stdΩ (j + 1)) (k + 1) := by
        rw [thetaLimSup_shift, show k + 1 + (j + 1) = i + 1 by omega]; exact hd
      have hth : thetaLim stdΩ i (Δ + η) = thetaLim (shiftΩ stdΩ (j + 1)) k (Δ + η) := by
        rw [thetaLim_shift stdLadder (j + 1) k hd_shift, hik]
      have hΔ' : shiftΩ stdΩ (j + 1) (k + 1) ∣ Δ := by
        simpa [shiftΩ, show k + 1 + (j + 1) = i + 1 by omega] using hΔ
      have hη' : η < shiftΩ stdΩ (j + 1) (k + 1) := by
        simpa [shiftΩ, show k + 1 + (j + 1) = i + 1 by omega] using hη
      have h0 : k = 0 → Δ + η ≠ 0 := by
        intro hk0 hzero; exact hbase ⟨by omega, hzero⟩
      unfold chiAt
      rw [hth, chi_theta (shiftLadder stdLadder (j + 1)) hΔ' hη' hd' h0]
      have hsup : IsSupPtAt (shiftΩ stdΩ (j + 1)) k Δ η ↔ IsSupPtAt stdΩ i Δ η := by
        rw [IsSupPtAt_shift_at stdLadder (j + 1) k hd_shift, hik]
      by_cases hcond : Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η
      · rw [if_pos hcond, if_neg (by
          rw [hsup, isSupPtAt_or_logend_iff]; exact not_not.2 hcond)]
        exact chi_add (shiftLadder stdLadder (j + 1)) Δ hcond.1.ne_bot
      · rw [if_neg hcond, if_pos (by
          rw [hsup, isSupPtAt_or_logend_iff]; exact hcond)]

set_option linter.unusedVariables false in
/-- Domain indicator `d(α)` of Wilken (2026) Def. 3.3, defined on `T_1`. -/
noncomputable def domInd (α : Ordinal.{0}) : ℕ :=
  if hT : TLim stdΩ 0 α then
    if h0 : α = 0 then 0
    else if hP : IsPrincipal (· + ·) α then
      let i := thIdx α
      let ξ := thArg' α
      let Δ := lvl stdΩ i ξ
      let η := ξ % stdΩ (i + 1)
      if ξ = 0 then i
      else if Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η then domInd η
      else if Δ = 0 ∨ chiAt stdΩ i Δ = 1 then 0
      else domInd Δ
    else domInd (tEnd α)
  else 0
termination_by cnorm α
decreasing_by
  · exact (thIdx_thArg'_spec hT h0 hP).2.2.2.2.2
  · exact (thIdx_thArg'_spec hT h0 hP).2.2.2.2.1
  · exact (tPre_spec_of_not_principal hT h0 hP).2.2.2.2.2.2.2.2

theorem domInd_zero : domInd 0 = 0 := by
  rw [domInd, dif_pos (TLim.lowΩ (stdLadder.pos 0)), dif_pos rfl]

theorem domInd_add {a p : Ordinal.{0}} (ha : a ≠ 0) (hP : IsPrincipal (· + ·) p) (hp : p ≠ 0)
    (hpa : p ∣ a) (hTa : TLim stdΩ 0 a) (hTp : TLim stdΩ 0 p) :
    domInd (a + p) = domInd p := by
  have hT : TLim stdΩ 0 (a + p) := TLim.add hTa hTp
  have h0 : a + p ≠ 0 := by intro h; exact hp (add_eq_zero_iff.1 h).2
  have hnotP : ¬ IsPrincipal (· + ·) (a + p) := not_principal_add ha hp (le_of_dvd ha hpa)
  rw [domInd, dif_pos hT, dif_neg h0, dif_neg hnotP, tEnd_add a hp, tEnd_of_principal hP hp]

theorem domInd_theta {i : ℕ} {Δ η : Ordinal.{0}} (hΔ : stdΩ (i + 1) ∣ Δ)
    (hη : η < stdΩ (i + 1)) (hd : Δ + η < thetaLimSup stdΩ (i + 1))
    (hT : TLim stdΩ 0 (Δ + η)) :
    domInd (thetaLim stdΩ i (Δ + η)) =
      if Δ + η = 0 then i
      else if Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η then domInd η
      else if Δ = 0 ∨ chiAt stdΩ i Δ = 1 then 0
      else domInd Δ := by
  have hTa : TLim stdΩ 0 (thetaLim stdΩ i (Δ + η)) :=
    TLim.high (Nat.zero_le _) (hd.trans (thetaLimSup_lt stdLadder _)) hT
  have h0 : thetaLim stdΩ i (Δ + η) ≠ 0 := (thetaLim_pos stdLadder i (Δ + η)).ne'
  have hP : IsPrincipal (· + ·) (thetaLim stdΩ i (Δ + η)) := thetaLim_principal stdLadder i _
  obtain ⟨hk, hξ⟩ := thIdx_thArg'_thetaLim hd hT
  obtain ⟨hL, hM⟩ := lvl_split stdLadder hΔ hη
  rw [domInd, dif_pos hTa, dif_neg h0, dif_pos hP]
  simp only [hk, hξ, hL, hM]

theorem domInd_Omega (i : ℕ) : domInd (stdΩ i) = i := by
  have h0 : (0 : Ordinal.{0}) < thetaLimSup stdΩ (i + 1) :=
    (lt_thetaLimSup_iff_TLim stdLadder).2 ⟨TLim.lowΩ (stdLadder.pos _), stdLadder.pos _⟩
  have h := domInd_theta (i := i) (Δ := 0) (η := 0) (dvd_zero _) (stdLadder.pos (i + 1))
    (by simpa using h0) (by simpa using TLim.lowΩ (stdLadder.pos 0))
  simpa [thetaLim_zero stdLadder] using h

/-- **Wilken (2026) Lemma 3.4**: `d⁻¹(0) = {α ∈ T₁ | ∀ j, χ_{Ω_{j+1}}(α) = 0}` and
`d⁻¹(j + 1) = {α ∈ T₁ | χ_{Ω_{j+1}}(α) = 1}`, partitioning `T₁` into pairwise disjoint
cofinality classes. -/
theorem lemma_3_4 {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) :
    (domInd α = 0 ↔ ∀ j, chiAt stdΩ j α = 0) ∧
    (∀ j, domInd α = j + 1 ↔ chiAt stdΩ j α = 1) := by
  suffices h : ∀ n α, cnorm α = n → TLim stdΩ 0 α →
      (domInd α = 0 ↔ ∀ j, chiAt stdΩ j α = 0) ∧
      (∀ j, domInd α = j + 1 ↔ chiAt stdΩ j α = 1) from h (cnorm α) α rfl hα
  intro n
  refine Nat.strong_induction_on n fun n ih α hcn hT => ?_
  by_cases h0 : α = 0
  · subst h0
    constructor
    · simp [domInd_zero, chiAt_of_lt (stdLadder.pos _)]
    · intro j; simp [domInd_zero, chiAt_of_lt (stdLadder.pos _)]
  · by_cases hP : IsPrincipal (· + ·) α
    · obtain ⟨i, ξ, hξ, hTξ, rfl⟩ := exists_theta_of_principal hT h0 hP
      set Δ := lvl stdΩ i ξ
      set η := ξ % stdΩ (i + 1)
      have hΔ : stdΩ (i + 1) ∣ Δ := lvl_dvd i ξ
      have hη : η < stdΩ (i + 1) := Ordinal.mod_lt ξ (stdLadder.pos (i + 1)).ne'
      have hsum : Δ + η = ξ := lvl_add_mod i ξ
      have hTΔ : TLim stdΩ 0 Δ := TLim_lvl stdLadder hTξ
      have hTη : TLim stdΩ 0 η := TLim_mod stdLadder hTξ
      have hcn_eq : cnorm (thetaLim stdΩ i ξ) = cnorm ξ + 1 := cnorm_theta hξ hTξ
      have ⟨hLle, hMle⟩ := cnorm_lvl_mod_le hTξ i
      change cnorm Δ ≤ cnorm ξ at hLle
      change cnorm η ≤ cnorm ξ at hMle
      have ihΔ := ih (cnorm Δ) (by omega) Δ rfl hTΔ
      have ihη := ih (cnorm η) (by omega) η rfl hTη
      rw [← hsum] at hξ hTξ ⊢
      rw [domInd_theta hΔ hη hξ hTξ]
      have hchi : ∀ j, chiAt stdΩ j (thetaLim stdΩ i (Δ + η)) =
          if i ≤ j then 0
          else if i = j + 1 ∧ Δ + η = 0 then 1
          else if Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η then chiAt stdΩ j η
          else chiAt stdΩ j Δ := fun j => chiAt_theta hΔ hη hξ
      by_cases hzero : Δ + η = 0
      · rw [if_pos hzero]
        constructor
        · constructor
          · intro hi0 j; rw [hchi j, if_pos (by omega)]
          · intro hall
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · rfl
            · have h1 := hall (i - 1)
              rw [hchi (i - 1), if_neg (by omega), if_pos ⟨by omega, hzero⟩] at h1
              omega
        · intro j
          rw [hchi j]
          by_cases hij : i ≤ j
          · rw [if_pos hij]; constructor <;> intro h <;> omega
          · rw [if_neg hij]
            by_cases heq : i = j + 1
            · rw [if_pos ⟨heq, hzero⟩]; exact ⟨fun _ => rfl, fun _ => heq⟩
            · rw [if_neg (fun h => heq h.1)]
              have hΔ0 : Δ = 0 := (add_eq_zero_iff.1 hzero).1
              have hη0 : η = 0 := (add_eq_zero_iff.1 hzero).2
              rw [if_neg (by rw [hη0]; exact fun h => Order.not_isSuccLimit_bot h.1),
                hΔ0, chiAt_of_lt (stdLadder.pos _)]
              exact ⟨fun h => absurd h heq, fun h => by omega⟩
      · rw [if_neg hzero]
        by_cases hlim : Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η
        · rw [if_pos hlim]
          have hchi_eq : ∀ j, chiAt stdΩ j (thetaLim stdΩ i (Δ + η)) = chiAt stdΩ j η := by
            intro j; rw [hchi j]
            by_cases hij : i ≤ j
            · rw [if_pos hij, chiAt_of_lt (hη.trans_le (stdLadder.strictMono.monotone (by omega)))]
            · rw [if_neg hij, if_neg (fun h => hzero h.2), if_pos hlim]
          simp only [hchi_eq]; exact ihη
        · rw [if_neg hlim]
          by_cases hcase : Δ = 0 ∨ chiAt stdΩ i Δ = 1
          · rw [if_pos hcase]
            have hall0 : ∀ j, chiAt stdΩ j (thetaLim stdΩ i (Δ + η)) = 0 := by
              intro j; rw [hchi j]
              by_cases hij : i ≤ j
              · rw [if_pos hij]
              · rw [if_neg hij, if_neg (fun h => hzero h.2), if_neg hlim]
                rcases hcase with hΔ0 | hchi1
                · rw [hΔ0]; exact chiAt_of_lt (stdLadder.pos _)
                · have hdΔ : domInd Δ = i + 1 := (ihΔ.2 i).2 hchi1
                  by_contra hne
                  have hle1 := chi_le_one (Ω := shiftΩ stdΩ (j + 1)) Δ
                  have h1 : chiAt stdΩ j Δ = 1 := by unfold chiAt at *; omega
                  have hdΔ' : domInd Δ = j + 1 := (ihΔ.2 j).2 h1
                  omega
            exact ⟨⟨fun _ => hall0, fun _ => rfl⟩,
              fun j => ⟨fun h => by omega, fun h => by rw [hall0 j] at h; omega⟩⟩
          · rw [if_neg hcase]
            push Not at hcase
            have hchi_eq : ∀ j, chiAt stdΩ j (thetaLim stdΩ i (Δ + η)) = chiAt stdΩ j Δ := by
              intro j; rw [hchi j]
              by_cases hij : i ≤ j
              · rw [if_pos hij]
                by_cases heq : i = j
                · subst heq
                  have hle1 := chi_le_one (Ω := shiftΩ stdΩ (i + 1)) Δ
                  unfold chiAt at *; omega
                · have hΔlt : Δ < stdΩ (j + 1) :=
                    (le_self_add.trans_lt (hξ.trans (thetaLimSup_lt stdLadder (i + 1)))).trans_le
                      (stdLadder.strictMono.monotone (by omega))
                  rw [chiAt_of_lt hΔlt]
              · rw [if_neg hij, if_neg (fun h => hzero h.2), if_neg hlim]
            simp only [hchi_eq]; exact ihΔ
    · have hs := tPre_spec_of_not_principal hT h0 hP
      have heq : tPre α + tEnd α = α := hs.2.2.2.2.1
      have hih := ih (cnorm (tEnd α)) (by rw [← hcn]; exact hs.2.2.2.2.2.2.2.2) (tEnd α) rfl
        hs.2.2.2.2.2.2.1
      rw [← heq, domInd_add hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1]
      simp only [chiAt_add _ (tPre α) hs.2.2.1]
      exact hih

theorem domInd_le_of_lt_Omega {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) {k : ℕ}
    (hlt : α < stdΩ (k + 1)) : domInd α ≤ k := by
  by_contra hgt
  push Not at hgt
  have h1 : chiAt stdΩ (domInd α - 1) α = 1 := by
    refine ((lemma_3_4 hα).2 (domInd α - 1)).1 (by omega)
  have h0 : chiAt stdΩ (domInd α - 1) α = 0 :=
    chiAt_of_lt (hlt.trans_le (stdLadder.strictMono.monotone (by omega)))
  omega

theorem chiAt_disjoint {α : Ordinal.{0}} (hα : TLim stdΩ 0 α) {i k : ℕ} (hik : i < k) :
    chiAt stdΩ i α + chiAt stdΩ k α < 2 := by
  have hi := chi_le_one (Ω := shiftΩ stdΩ (i + 1)) α
  have hk := chi_le_one (Ω := shiftΩ stdΩ (k + 1)) α
  by_contra hge
  push Not at hge
  have h1 : chiAt stdΩ i α = 1 := by unfold chiAt at *; omega
  have h2 : chiAt stdΩ k α = 1 := by unfold chiAt at *; omega
  have hd1 := ((lemma_3_4 hα).2 i).2 h1
  have hd2 := ((lemma_3_4 hα).2 k).2 h2
  omega

/-! ### Definition 3.5: Localization-based fundamental sequences `fseq` and support term `suppTerm` -/

/-- Predecessor of a successor ordinal (`predOrd (η' + 1) = η'`), and `0` otherwise. -/
noncomputable def predOrd (η : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ η', η = η' + 1 then Classical.choose h else 0

theorem predOrd_add_one (η' : Ordinal.{0}) : predOrd (η' + 1) = η' := by
  unfold predOrd
  have hex : ∃ x, η' + 1 = x + 1 := ⟨η', rfl⟩
  rw [dif_pos hex]
  have h := Classical.choose_spec hex
  have h' : Order.succ η' = Order.succ (Classical.choose hex) := by
    rw [Order.succ_eq_add_one, Order.succ_eq_add_one]; exact h
  exact (Order.succ_eq_succ_iff.1 h').symm

theorem exists_add_one_of_not_limit {η : Ordinal.{0}} (h0 : η ≠ 0) (hlim : ¬ Order.IsSuccLimit η) :
    ∃ η', η = η' + 1 := by
  have hnotmin : ¬ IsMin η := not_isMin_iff.2 ⟨0, pos_iff_ne_zero.2 h0⟩
  have hnotpre : ¬ Order.IsSuccPrelimit η := fun hp => hlim ⟨hnotmin, hp⟩
  rw [Order.not_isSuccPrelimit_iff] at hnotpre
  obtain ⟨η', hcov⟩ := hnotpre
  exact ⟨η', by rw [← Order.succ_eq_add_one]; exact (Order.succ_eq_of_covBy hcov).symm⟩

/-- Convert a finite ordinal `n : Ordinal.{0}` to `n : ℕ` (`0` for infinite ordinals). -/
noncomputable def ordToNat (ζ : Ordinal.{0}) : ℕ :=
  if h : ∃ n : ℕ, ζ = n then Classical.choose h else 0

theorem ordToNat_natCast (n : ℕ) : ordToNat (n : Ordinal.{0}) = n := by
  unfold ordToNat
  have hex : ∃ m : ℕ, (n : Ordinal.{0}) = m := ⟨n, rfl⟩
  rw [dif_pos hex]
  exact Nat.cast_injective (Classical.choose_spec hex).symm

/-- Iteration helper for Def. 3.5 clause 3.2.2 (`χ_{Ω_{i+1}}(Δ) = 1`). -/
noncomputable def fseqIter (i : ℕ) (fΔ : Ordinal.{0} → Ordinal.{0}) (base : Ordinal.{0}) :
    ℕ → Ordinal.{0}
  | 0 => thetaLim stdΩ i (fΔ base)
  | n + 1 => thetaLim stdΩ i (fΔ (fseqIter i fΔ base n))

/-- Support term `ᾱ` for `α = ϑ_i(Δ + η)` given `Δ0 = Δ[0]` (Wilken 2026 Def. 3.5(3)). -/
noncomputable def suppTermAux (i : ℕ) (Δ η α Δ0 : Ordinal.{0}) : Ordinal.{0} :=
  if SupF stdΩ i Δ η then locPred stdΩ i α
  else if η = 0 ∧ 1 < locLenAt stdΩ i α ∧
      starLim stdΩ i Δ0 < locPred stdΩ i α ∧ locPred stdΩ i α = starLim stdΩ i Δ then
    locPred stdΩ i α
  else if ∃ η', η = η' + 1 then thetaLim stdΩ i (Δ + predOrd η)
  else 0

set_option linter.unusedVariables false in
/-- **Wilken (2026) Definition 3.5**: Localization-based fundamental sequences `α[ζ]` on `T₁`
for `τ = 1` (`stdΩ 0 = 1`). -/
noncomputable def fseq (α : Ordinal.{0}) (ζ : Ordinal.{0}) : Ordinal.{0} :=
  if hT : TLim stdΩ 0 α then
    if hle1 : α ≤ 1 then 0
    else if hP : IsPrincipal (· + ·) α then
      let i := thIdx α
      let ξ := thArg' α
      let Δ := lvl stdΩ i ξ
      let η := ξ % stdΩ (i + 1)
      if Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η then
        thetaLim stdΩ i (Δ + fseq η ζ)
      else
        let s := suppTermAux i Δ η α (fseq Δ 0)
        if Δ = 0 then
          if η ≠ 0 then s * (ζ + 1) else ζ
        else if chiAt stdΩ i Δ = 1 then
          fseqIter i (fun x => fseq Δ x) s (ordToNat ζ)
        else
          thetaLim stdΩ i (fseq Δ ζ + s)
    else tPre α + fseq (tEnd α) ζ
  else 0
termination_by cnorm α
decreasing_by
  · have h0 : α ≠ 0 := fun h => hle1 (h ▸ zero_le)
    exact (thIdx_thArg'_spec hT h0 hP).2.2.2.2.2
  · have h0 : α ≠ 0 := fun h => hle1 (h ▸ zero_le)
    exact (thIdx_thArg'_spec hT h0 hP).2.2.2.2.1
  · have h0 : α ≠ 0 := fun h => hle1 (h ▸ zero_le)
    exact (thIdx_thArg'_spec hT h0 hP).2.2.2.2.1
  · have h0 : α ≠ 0 := fun h => hle1 (h ▸ zero_le)
    exact (thIdx_thArg'_spec hT h0 hP).2.2.2.2.1
  · have h0 : α ≠ 0 := fun h => hle1 (h ▸ zero_le)
    exact (tPre_spec_of_not_principal hT h0 hP).2.2.2.2.2.2.2.2

/-- The support term `ᾱ` of `α = ϑ_i(Δ + η)` (Wilken 2026 Def. 3.5(3)). -/
noncomputable def suppTerm (i : ℕ) (Δ η : Ordinal.{0}) : Ordinal.{0} :=
  suppTermAux i Δ η (thetaLim stdΩ i (Δ + η)) (fseq Δ 0)

theorem TLim_one : TLim stdΩ 0 1 := by
  have h0 : (0 : Ordinal.{0}) < thetaLimSup stdΩ 1 :=
    (lt_thetaLimSup_iff_TLim stdLadder).2 ⟨TLim.lowΩ (stdLadder.pos 1), stdLadder.pos 2⟩
  have h := TLim.high (Ω := stdΩ) (m := 0) (k := 0) (Nat.zero_le _)
    (h0.trans (thetaLimSup_lt stdLadder 1)) (TLim.lowΩ (stdLadder.pos 0))
  rwa [thetaLim_zero stdLadder, stdΩ_zero] at h

theorem fseq_zero (ζ : Ordinal.{0}) : fseq 0 ζ = 0 := by
  rw [fseq, dif_pos (TLim.lowΩ (stdLadder.pos 0)), dif_pos zero_le]

theorem fseq_one (ζ : Ordinal.{0}) : fseq 1 ζ = 0 := by
  rw [fseq, dif_pos TLim_one, dif_pos le_rfl]

theorem fseq_add {a p : Ordinal.{0}} (ha : a ≠ 0) (hP : IsPrincipal (· + ·) p) (hp : p ≠ 0)
    (hpa : p ∣ a) (hTa : TLim stdΩ 0 a) (hTp : TLim stdΩ 0 p) (ζ : Ordinal.{0}) :
    fseq (a + p) ζ = a + fseq p ζ := by
  have hT : TLim stdΩ 0 (a + p) := TLim.add hTa hTp
  have h1lt : 1 < a + p := by
    have ha1 : (1 : Ordinal.{0}) ≤ a := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 ha)
    have hp1 : (1 : Ordinal.{0}) ≤ p := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hp)
    exact lt_of_lt_of_le (by norm_num : (1 : Ordinal.{0}) < 1 + 1) (add_le_add ha1 hp1)
  have hnotP : ¬ IsPrincipal (· + ·) (a + p) := not_principal_add ha hp (le_of_dvd ha hpa)
  rw [fseq, dif_pos hT, dif_neg h1lt.not_ge, dif_neg hnotP,
    tPre_add ha hP hp hpa, tEnd_add a hp, tEnd_of_principal hP hp]

theorem fseq_add_one {a : Ordinal.{0}} (ha : TLim stdΩ 0 a) (ζ : Ordinal.{0}) :
    fseq (a + 1) ζ = a := by
  rcases eq_or_ne a 0 with rfl | hne
  · rw [zero_add, fseq_one]
  · rw [fseq_add hne isPrincipal_add_one one_ne_zero (one_dvd a) ha TLim_one, fseq_one, add_zero]

theorem fseq_theta {i : ℕ} {Δ η : Ordinal.{0}} (hΔ : stdΩ (i + 1) ∣ Δ)
    (hη : η < stdΩ (i + 1)) (hd : Δ + η < thetaLimSup stdΩ (i + 1))
    (hT : TLim stdΩ 0 (Δ + η)) (hgt1 : 1 < thetaLim stdΩ i (Δ + η)) (ζ : Ordinal.{0}) :
    fseq (thetaLim stdΩ i (Δ + η)) ζ =
      if Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η then
        thetaLim stdΩ i (Δ + fseq η ζ)
      else if Δ = 0 then
        if η ≠ 0 then suppTerm i Δ η * (ζ + 1) else ζ
      else if chiAt stdΩ i Δ = 1 then
        fseqIter i (fun x => fseq Δ x) (suppTerm i Δ η) (ordToNat ζ)
      else
        thetaLim stdΩ i (fseq Δ ζ + suppTerm i Δ η) := by
  have hTa : TLim stdΩ 0 (thetaLim stdΩ i (Δ + η)) :=
    TLim.high (Nat.zero_le _) (hd.trans (thetaLimSup_lt stdLadder _)) hT
  have hP : IsPrincipal (· + ·) (thetaLim stdΩ i (Δ + η)) := thetaLim_principal stdLadder i _
  obtain ⟨hk, hξ⟩ := thIdx_thArg'_thetaLim hd hT
  obtain ⟨hL, hM⟩ := lvl_split stdLadder hΔ hη
  rw [fseq, dif_pos hTa, dif_neg hgt1.not_ge, dif_pos hP]
  simp only [hk, hξ, hL, hM, suppTerm]

theorem fseq_Omega_succ (i : ℕ) (ζ : Ordinal.{0}) : fseq (stdΩ (i + 1)) ζ = ζ := by
  have h0 : (0 : Ordinal.{0}) < thetaLimSup stdΩ (i + 1 + 1) :=
    (lt_thetaLimSup_iff_TLim stdLadder).2 ⟨TLim.lowΩ (stdLadder.pos _), stdLadder.pos _⟩
  have hgt1 : 1 < thetaLim stdΩ (i + 1) (0 + 0) := by
    rw [add_zero, thetaLim_zero stdLadder, ← stdΩ_zero]
    exact stdLadder.strictMono (Nat.succ_pos i)
  have h := fseq_theta (i := i + 1) (Δ := 0) (η := 0) (dvd_zero _) (stdLadder.pos _)
    (by simpa using h0) (by simpa using TLim.lowΩ (stdLadder.pos 0)) hgt1 ζ
  simpa [thetaLim_zero stdLadder] using h

/-! ### Localization helpers at level `i` and Lemma 3.9 -/

theorem isTheta0_shift_of_thetaLim {i : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup stdΩ (i + 1))
    (hT : TLim stdΩ 0 ξ) : IsTheta0 (shiftΩ stdΩ i) (thetaLim stdΩ i ξ) := by
  have hξ' : ξ < thetaLimSup (shiftΩ stdΩ i) 1 := by
    rw [thetaLimSup_shift]; simpa [Nat.add_comm] using hξ
  have hT0 : TLim stdΩ 0 (thetaLim stdΩ i ξ) :=
    TLim.high (Nat.zero_le _) (hξ.trans (thetaLimSup_lt stdLadder _)) hT
  refine ⟨(TLim_shift stdLadder i 0 _).2 (by simpa using TLim_mono stdLadder hT0 i (Nat.zero_le _)),
    thetaLim_principal stdLadder i ξ, ?_, ?_⟩
  · simpa [shiftΩ] using Omega_le_thetaLim stdLadder i ξ
  · simpa [shiftΩ, Nat.add_comm] using thetaLim_lt stdLadder hξ

/-- **Wilken (2026) Proposition 2.6** at level `i`: `SupF stdΩ i Δ η` iff `η = ϑ_i(Γ + ρ)`
with `Γ > Δ` and `η > Δ*ᵢ` (wrapper around `Wilken2021.lemma_2_30` on `shiftLadder`). -/
theorem supF_iff {i : ℕ} {Δ η : Ordinal.{0}} (hΔ : stdΩ (i + 1) ∣ Δ)
    (hη : η < stdΩ (i + 1)) (hd : Δ + η < thetaLimSup stdΩ (i + 1))
    (hT : TLim stdΩ 0 (Δ + η)) :
    SupF stdΩ i Δ η ↔
      ∃ Γ ρ, stdΩ (i + 1) ∣ Γ ∧ ρ < stdΩ (i + 1) ∧ Γ + ρ < thetaLimSup stdΩ (i + 1) ∧
        η = thetaLim stdΩ i (Γ + ρ) ∧ Δ < Γ ∧ starLim stdΩ i Δ < η := by
  have hΔ' : shiftΩ stdΩ i 1 ∣ Δ := by simpa [shiftΩ, Nat.add_comm] using hΔ
  have hη' : η < shiftΩ stdΩ i 1 := by simpa [shiftΩ, Nat.add_comm] using hη
  have hd' : Δ + η < thetaLimSup (shiftΩ stdΩ i) 1 := by
    rw [thetaLimSup_shift]; simpa [Nat.add_comm] using hd
  have hsup : IsSupPtAt stdΩ i Δ η ↔ IsSupPt (shiftΩ stdΩ i) Δ η := by
    rw [← isSupPtAt_zero_iff, IsSupPtAt_shift_at stdLadder i 0 (by simpa [Nat.zero_add] using hd)]
    simp
  have hTΔ : TLim stdΩ (i + 1) Δ := by
    have ⟨hL, _⟩ := lvl_split stdLadder hΔ hη
    exact TLim_mono stdLadder (hL ▸ TLim_lvl stdLadder hT) _ (Nat.zero_le _)
  have hstar : starLim (shiftΩ stdΩ i) 0 Δ = starLim stdΩ i Δ := by
    rw [starLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hTΔ)]; simp
  have hT_shift : TLim (shiftΩ stdΩ i) 0 (Δ + η) :=
    (TLim_shift stdLadder i 0 _).2 (by simpa using TLim_mono stdLadder hT i (Nat.zero_le _))
  constructor
  · rintro ⟨hlim, hsp⟩
    have h1ltη : 1 < η := by
      have h0lt : 0 < η := pos_iff_ne_zero.2 hlim.ne_bot
      simpa [Order.succ_eq_add_one] using hlim.succ_lt h0lt
    have h230 := (lemma_2_30 (shiftLadder stdLadder i) hΔ' hη' hd' hT_shift h1ltη).1 (hsup.1 hsp)
    obtain ⟨Γ, ρ, hΓ', hρ', hΓρ', _, hηeq, hΔΓ, hst⟩ := h230
    have hΓρ : Γ + ρ < thetaLimSup stdΩ (i + 1) := by
      rw [thetaLimSup_shift] at hΓρ'; simpa [Nat.add_comm] using hΓρ'
    refine ⟨Γ, ρ, by simpa [shiftΩ, Nat.add_comm] using hΓ',
      by simpa [shiftΩ, Nat.add_comm] using hρ', hΓρ, ?_, hΔΓ, hstar ▸ hst⟩
    rw [hηeq, thetaLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hΓρ)]; simp
  · rintro ⟨Γ, ρ, hΓ, hρ, hΓρ, hηeq, hΔΓ, hst⟩
    have hΓ' : shiftΩ stdΩ i 1 ∣ Γ := by simpa [shiftΩ, Nat.add_comm] using hΓ
    have hρ' : ρ < shiftΩ stdΩ i 1 := by simpa [shiftΩ, Nat.add_comm] using hρ
    have hΓρ' : Γ + ρ < thetaLimSup (shiftΩ stdΩ i) 1 := by
      rw [thetaLimSup_shift]; simpa [Nat.add_comm] using hΓρ
    have hηeq' : η = thetaLim (shiftΩ stdΩ i) 0 (Γ + ρ) := by
      rw [hηeq, thetaLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hΓρ)]; simp
    have hTη0 : TLim stdΩ 0 η := by
      have ⟨_, hM⟩ := lvl_split stdLadder hΔ hη
      exact hM ▸ TLim_mod stdLadder hT
    have hTΓρ0 : TLim stdΩ 0 (Γ + ρ) := TLim_theta_inv stdLadder (hηeq ▸ hTη0) (Nat.zero_le i) hΓρ
    have hTΓρ' : TLim (shiftΩ stdΩ i) 0 (Γ + ρ) :=
      (TLim_shift stdLadder i 0 _).2 (by simpa using TLim_mono stdLadder hTΓρ0 i (Nat.zero_le _))
    have hηne0 : η ≠ 0 := by rw [hηeq]; exact (thetaLim_pos stdLadder i _).ne'
    have hΓpos : 0 < Γ := zero_le.trans_lt hΔΓ
    have hηgtΩ : stdΩ i < η := by
      have h0d : (0 : Ordinal.{0}) < thetaLimSup stdΩ (i + 1) :=
        (lt_thetaLimSup_iff_TLim stdLadder).2 ⟨TLim.lowΩ (stdLadder.pos _), stdLadder.pos _⟩
      have hpos : (0 : Ordinal.{0}) < Γ + ρ := hΓpos.trans_le le_self_add
      refine lt_of_le_of_ne (hηeq ▸ Omega_le_thetaLim stdLadder i _) fun h => ?_
      have h0eq : (0 : Ordinal.{0}) = Γ + ρ :=
        (thetaLim_inj stdLadder h0d hΓρ (by rw [thetaLim_zero stdLadder, h, hηeq])).2
      exact hpos.ne h0eq
    have h1ltη : 1 < η := (Order.one_le_iff_pos.2 (stdLadder.pos i)).trans_lt hηgtΩ
    have hsp : IsSupPt (shiftΩ stdΩ i) Δ η :=
      (lemma_2_30 (shiftLadder stdLadder i) hΔ' hη' hd' hT_shift h1ltη).2
        ⟨Γ, ρ, hΓ', hρ', hΓρ', hTΓρ', hηeq', hΔΓ, hstar.symm ▸ hst⟩
    have hlim : Order.IsSuccLimit η := by
      have hP : IsPrincipal (· + ·) η := by rw [hηeq]; exact thetaLim_principal stdLadder i _
      rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hP with h0 | ⟨e, he⟩
      · exact absurd h0 hηne0
      · dsimp only at he
        have he0 : e ≠ 0 := by
          intro h0; rw [h0, Ordinal.opow_zero] at he; exact h1ltη.ne he
        rw [← he]
        exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he0
    exact ⟨hlim, hsup.2 hsp⟩

/-- When `SupF stdΩ i Δ η`, `η` is the predecessor `locPred stdΩ i (ϑ_i(Δ + η))` in the
`Ω_i`-localization of `ϑ_i(Δ + η)` (Wilken 2026 Prop. 2.6 / Remark 2.24). -/
theorem locPred_eq_of_supF {i : ℕ} {Δ η : Ordinal.{0}} (hΔ : stdΩ (i + 1) ∣ Δ)
    (hη : η < stdΩ (i + 1)) (hd : Δ + η < thetaLimSup stdΩ (i + 1))
    (hT : TLim stdΩ 0 (Δ + η)) (hF : SupF stdΩ i Δ η) :
    locPred stdΩ i (thetaLim stdΩ i (Δ + η)) = η := by
  obtain ⟨Γ, ρ, hΓ, hρ, hΓρ, hηeq, hΔΓ, hst⟩ := (supF_iff hΔ hη hd hT).1 hF
  set α := thetaLim stdΩ i (Δ + η) with hα_def
  have hα : IsTheta0 (shiftΩ stdΩ i) α := isTheta0_shift_of_thetaLim hd hT
  have ⟨hL, hM⟩ := lvl_split stdLadder hΔ hη
  have hTΔ0 : TLim stdΩ 0 Δ := hL ▸ TLim_lvl stdLadder hT
  have hTη : TLim stdΩ 0 η := hM ▸ TLim_mod stdLadder hT
  have hη_th : IsTheta0 (shiftΩ stdΩ i) η := hηeq ▸ isTheta0_shift_of_thetaLim hΓρ (by
    exact TLim_theta_inv stdLadder (hηeq ▸ hTη) (Nat.zero_le i) hΓρ)
  have hηltα : η < α := by
    have hΔ' : shiftΩ stdΩ i 1 ∣ Δ := by simpa [shiftΩ, Nat.add_comm] using hΔ
    have hd' : Δ + η < thetaLimSup (shiftΩ stdΩ i) 1 := by
      rw [thetaLimSup_shift]; simpa [Nat.add_comm] using hd
    have hlt := mod_lt_thetaLim0 (shiftLadder stdLadder i) hd'
    rw [lvl_split (shiftLadder stdLadder i) hΔ' (by simpa [shiftΩ, Nat.add_comm] using hη) |>.2] at hlt
    rwa [thetaLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hd), Nat.zero_add] at hlt
  have hαgtΩ : shiftΩ stdΩ i 0 < α := (hη_th.2.2.1).trans_lt hηltα
  have hm : 1 ≤ locLen (shiftΩ stdΩ i) α := one_le_locLen (shiftLadder stdLadder i) hα hαgtΩ
  set p := loc (shiftΩ stdΩ i) α (locLen (shiftΩ stdΩ i) α - 1) with hp_def
  change p = η
  have hp_lt : p < α :=
    loc_lt_of_lt_locLen (shiftLadder stdLadder i) hα (by omega)
  have hα' : α = thetaLim (shiftΩ stdΩ i) 0 (Δ + η) := by
    rw [hα_def, thetaLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hd)]; simp
  have hd' : Δ + η < thetaLimSup (shiftΩ stdΩ i) 1 := by
    rw [thetaLimSup_shift]; simpa [Nat.add_comm] using hd
  have hη_sub : η ∈ PSet (shiftΩ stdΩ i) 0 0 α := by
    have h1 : Sub (shiftΩ stdΩ i) 0 η (Δ + η) := by
      rcases eq_or_ne Δ 0 with rfl | hΔ0
      · rw [zero_add]; exact Sub.refl
      · have hη0 : η ≠ 0 := by rw [hηeq]; exact (thetaLim_pos stdLadder i _).ne'
        rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hη_th.2.1 with h0 | ⟨e, he⟩
        · exact absurd h0 hη0
        · dsimp only at he
          have hsum : Summand e (Δ + η) := by
            unfold Summand
            have hle_e1 : ω ^ (e + 1) ≤ stdΩ (i + 1) := by
              have hlt1 : ω ^ e < (Cardinal.aleph ((i : Ordinal.{0}) + 1)).ord := by
                simpa [stdΩ] using (he.symm ▸ hη)
              have h1 : (ω ^ e).card < Cardinal.aleph ((i : Ordinal.{0}) + 1) :=
                Cardinal.lt_ord.1 hlt1
              have h2 : (ω : Ordinal.{0}).card < Cardinal.aleph ((i : Ordinal.{0}) + 1) := by
                rw [Ordinal.card_omega0, ← Cardinal.aleph_zero]
                exact Cardinal.aleph_lt_aleph.2 (by exact_mod_cast Nat.succ_pos i)
              have hcard : (ω ^ (e + 1)).card < Cardinal.aleph ((i : Ordinal.{0}) + 1) := by
                rw [Ordinal.opow_add, Ordinal.opow_one, Ordinal.card_mul]
                exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_aleph _) h1 h2
              simpa [stdΩ] using (Cardinal.lt_ord.2 hcard).le
            have hdvd_e1 : ω ^ (e + 1) ∣ Δ := dvd_trans
              (principal_dvd_of_le (Ordinal.isPrincipal_add_omega0_opow _) (Ordinal.opow_pos _ Ordinal.omega0_pos).ne'
                (stdLadder.principal (i + 1)) hle_e1) hΔ
            obtain ⟨q, hq⟩ := hdvd_e1
            have hlt_e : ω ^ e < ω ^ (e + 1) :=
              (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one e)
            rw [hq, ← he, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hlt_e]
          have hlt_sum' : ω ^ e < Δ + η := by
            rw [he]
            exact (hη.trans_le (le_of_dvd hΔ0 hΔ)).trans_le le_self_add
          exact Sub.summand hsum hlt_sum' (he ▸ Sub.refl)
    exact ⟨hα' ▸ Sub.app le_rfl hd' h1, hη_th.2.1, hη_th.2.2.1, hη_th.2.2.2⟩
  have hη_le_p : η ≤ p := by
    by_contra hgt
    push Not at hgt
    have hΓρ' : Γ + ρ < thetaLimSup (shiftΩ stdΩ i) 1 := by
      rw [thetaLimSup_shift]; simpa [Nat.add_comm] using hΓρ
    have hη' : η = thetaLim (shiftΩ stdΩ i) 0 (Γ + ρ) := by
      rw [hηeq, thetaLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hΓρ)]; simp
    have hnext : loc (shiftΩ stdΩ i) α (locLen (shiftΩ stdΩ i) α - 1 + 1) = α := by
      rw [Nat.sub_add_cancel hm]; exact loc_locLen (shiftLadder stdLadder i) hα
    have hgap := loc_gap (shiftLadder stdLadder i) hα (i := locLen (shiftΩ stdΩ i) α - 1) (by omega)
      hΓρ' (hη' ▸ hgt) (by rw [hnext, ← hη']; exact hηltα)
    rw [hnext, hα', arg0_thetaLim (shiftLadder stdLadder i) hd'] at hgap
    have hle : Δ + η < Γ + ρ := by
      have hΔΩ : Δ + stdΩ (i + 1) ≤ Γ := dvd_add_le hΔ hΓ hΔΓ
      exact ((add_lt_add_iff_left Δ).2 hη).trans_le (hΔΩ.trans le_self_add)
    exact hgap.not_ge hle.le
  have hp_le_η : p ≤ η := by
    rcases eq_or_lt_of_le (Nat.zero_le (locLen (shiftΩ stdΩ i) α - 1)) with h0 | hpos
    · rw [hp_def, ← h0, loc_zero]
      exact hη_th.2.2.1
    · have hp_mem : p ∈ PSet (shiftΩ stdΩ i) 0 0 α :=
        loc_mem_PSet (shiftLadder stdLadder i) hα hpos
      have hT' : TLim (shiftΩ stdΩ i) 1 (Δ + η) :=
        ((lt_thetaLimSup_iff_TLim (shiftLadder stdLadder i)).1 hd').1
      have hp_sub_arg : Sub (shiftΩ stdΩ i) 0 p (Δ + η) := by
        rw [hα'] at hp_mem
        rcases Sub.app_cases (shiftLadder stdLadder i) hp_mem.1 hd' with heq | ⟨_, hsub⟩
        · exact absurd (heq.trans hα'.symm) hp_lt.ne
        · exact hsub
      have hp_le_star : p ≤ starLim (shiftΩ stdΩ i) 0 (Δ + η) :=
        le_starLim_of_P (shiftLadder stdLadder i) hp_sub_arg hp_mem.2.1 hp_mem.2.2.1 hp_mem.2.2.2 hT'
      have hΔ' : shiftΩ stdΩ i 1 ∣ Δ := by simpa [shiftΩ, Nat.add_comm] using hΔ
      have hη' : η < shiftΩ stdΩ i 1 := by simpa [shiftΩ, Nat.add_comm] using hη
      obtain ⟨hL', hM'⟩ := lvl_split (shiftLadder stdLadder i) (m := 0) hΔ' hη'
      have hTΔ' : TLim (shiftΩ stdΩ i) 1 Δ := hL' ▸ TLim_lvl (shiftLadder stdLadder i) hT'
      have hTη' : TLim (shiftΩ stdΩ i) 1 η := hM' ▸ TLim_mod (shiftLadder stdLadder i) hT'
      have hstar_le : starLim (shiftΩ stdΩ i) 0 (Δ + η) ≤
          max (starLim (shiftΩ stdΩ i) 0 Δ) (starLim (shiftΩ stdΩ i) 0 η) :=
        starLim_add_le (shiftLadder stdLadder i) hTΔ' hTη'
      have hstarΔ : starLim (shiftΩ stdΩ i) 0 Δ < η := by
        have hTΔi : TLim stdΩ (i + 1) Δ := TLim_mono stdLadder hTΔ0 _ (Nat.zero_le _)
        rw [starLim_shift stdLadder i 0 (by simpa [Nat.zero_add] using hTΔi)]; simpa using hst
      have hstarη : starLim (shiftΩ stdΩ i) 0 η ≤ η :=
        starLim_le_self (shiftLadder stdLadder i) hTη' (by simpa [shiftΩ, Nat.add_comm] using hη)
      exact hp_le_star.trans (hstar_le.trans (max_le hstarΔ.le hstarη))
  exact le_antisymm hp_le_η hη_le_p

/-- **Wilken (2026) Lemma 3.9(1)**: For `α = ϑ_i(Δ + η)` where `η` is not a non-`F_i` limit,
and any `ρ < η`, we have `ϑ_i(Δ + ρ) ≤ suppTerm i Δ η`. -/
theorem lemma_3_9_part1 {i : ℕ} {Δ η ρ : Ordinal.{0}} (hΔ : stdΩ (i + 1) ∣ Δ)
    (hη : η < stdΩ (i + 1)) (hd : Δ + η < thetaLimSup stdΩ (i + 1))
    (hT : TLim stdΩ 0 (Δ + η)) (hnotlim : ¬ (Order.IsSuccLimit η ∧ ¬ SupF stdΩ i Δ η))
    (hρ : ρ < η) :
    thetaLim stdΩ i (Δ + ρ) ≤ suppTerm i Δ η := by
  unfold suppTerm suppTermAux
  by_cases hF : SupF stdΩ i Δ η
  · rw [if_pos hF, locPred_eq_of_supF hΔ hη hd hT hF]
    exact hF.2 ρ hρ
  · rw [if_neg hF]
    have hηne0 : η ≠ 0 := (zero_le.trans_lt hρ).ne'
    rw [if_neg (fun h => hηne0 h.1)]
    have hnotL : ¬ Order.IsSuccLimit η := fun hL => hnotlim ⟨hL, hF⟩
    obtain ⟨η', hηeq⟩ := exists_add_one_of_not_limit hηne0 hnotL
    rw [if_pos ⟨η', hηeq⟩, hηeq, predOrd_add_one]
    have hρle : ρ ≤ η' := by
      rw [hηeq, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hρ; exact hρ
    have hΔ' : shiftΩ stdΩ i 1 ∣ Δ := by simpa [shiftΩ, Nat.add_comm] using hΔ
    have hη'lt : η' < shiftΩ stdΩ i 1 := by
      have : η' < η := by rw [hηeq]; exact lt_add_one η'
      simpa [shiftΩ, Nat.add_comm] using this.trans hη
    have hd' : Δ + η' < thetaLimSup (shiftΩ stdΩ i) 1 := by
      rw [thetaLimSup_shift]
      have : Δ + η' < Δ + η := (add_lt_add_iff_left Δ).2 (by rw [hηeq]; exact lt_add_one η')
      simpa [Nat.add_comm] using this.trans hd
    have hle := thetaLim_add_le (shiftLadder stdLadder i) hΔ' hρle hη'lt hd'
    rw [thetaLim_shift stdLadder i 0 (by
      have : Δ + ρ < Δ + η := (add_lt_add_iff_left Δ).2 hρ
      simpa [Nat.zero_add] using this.trans hd),
      thetaLim_shift stdLadder i 0 (by
      have : Δ + η' < Δ + η := (add_lt_add_iff_left Δ).2 (by rw [hηeq]; exact lt_add_one η')
      simpa [Nat.zero_add] using this.trans hd)] at hle
    simpa using hle

end Section3

/-!
## Section 4: Bachmann, Normed-Bachmann, and Regular Systems; Step-Down Norm `G` and Hardy Hierarchy `H_α`

Formalizes Wilken (2026) §5 (Defs. 5.1, 5.4, 5.9; Remark 5.2(2); Lemma 5.5; Lemma 5.10(1–5);
Lemma 5.11(1)) in full generality for any ordinal domain `S ⊆ Ordinal.{0}` equipped with a
fundamental sequence assignment `fs : Ordinal.{0} → ℕ → Ordinal.{0}`.
-/

section Section4

open Classical

/-- A system of fundamental sequences `(S, fs)` satisfying (B1) (Wilken 2026 Def. 5.1 / Remark 5.2(2)). -/
structure FundamentalSeqSystem where
  S : Set Ordinal.{0}
  fs : Ordinal.{0} → ℕ → Ordinal.{0}
  zero_mem : (0 : Ordinal.{0}) ∈ S
  fs_mem : ∀ {α}, α ∈ S → ∀ n, fs α n ∈ S
  fs_zero : ∀ n, fs 0 n = 0
  fs_succ : ∀ {α}, α + 1 ∈ S → ∀ n, fs (α + 1) n = α
  fs_limit_strict : ∀ {α}, α ∈ S → Order.IsSuccLimit α → ∀ n, fs α n < fs α (n + 1)
  fs_limit_lt : ∀ {α}, α ∈ S → Order.IsSuccLimit α → ∀ n, fs α n < α

namespace FundamentalSeqSystem

theorem fs_lt (F : FundamentalSeqSystem) {α : Ordinal.{0}} (hα : α ∈ F.S) (hpos : 0 < α) (n : ℕ) :
    F.fs α n < α := by
  by_cases hlim : Order.IsSuccLimit α
  · exact F.fs_limit_lt hα hlim n
  · obtain ⟨α', rfl⟩ := exists_add_one_of_not_limit hpos.ne' hlim
    rw [F.fs_succ hα n]
    exact lt_add_one α'

theorem fs_strictMono_of_limit (F : FundamentalSeqSystem) {α : Ordinal.{0}} (hα : α ∈ F.S)
    (hlim : Order.IsSuccLimit α) : StrictMono (F.fs α) :=
  strictMono_nat_of_lt_succ (F.fs_limit_strict hα hlim)

theorem fs_mono (F : FundamentalSeqSystem) {α : Ordinal.{0}} (hα : α ∈ F.S) (hpos : 0 < α)
    {m n : ℕ} (hmn : m ≤ n) : F.fs α m ≤ F.fs α n := by
  by_cases hlim : Order.IsSuccLimit α
  · exact (F.fs_strictMono_of_limit hα hlim).monotone hmn
  · obtain ⟨α', rfl⟩ := exists_add_one_of_not_limit hpos.ne' hlim
    rw [F.fs_succ hα m, F.fs_succ hα n]

end FundamentalSeqSystem

/-- A Bachmann system `(S, fs)` satisfying (B1) and (B2) (Wilken 2026 Def. 5.1 / Remark 5.2(2)). -/
structure BachmannSystem extends FundamentalSeqSystem where
  bachmann : ∀ {α β}, α ∈ S → β ∈ S → ∀ n, fs α n < β → β < α → fs α n ≤ fs β 0

/-- A normed Bachmann system `(S, fs, N)` satisfying (B1), (B3), and (B4)
(Wilken 2026 Def. 5.1(3) / Remark 5.2(2)). -/
structure NormedBachmannSystem extends FundamentalSeqSystem where
  N : Ordinal.{0} → ℕ
  norm_bachmann : ∀ {α β}, α ∈ S → β ∈ S → ∀ n, fs α n < β → β < α → N (fs α n) < N β
  norm_limit_le : ∀ {α}, α ∈ S → Order.IsSuccLimit α → N α ≤ N (fs α 0) + 1

/-- A regular Bachmann system `(S, fs, N)` (Wilken 2026 Def. 5.1(2) / Remark 5.2(2)). -/
structure RegularBachmannSystem extends BachmannSystem where
  N : Ordinal.{0} → ℕ
  regular : ∀ {α β}, α ∈ S → Order.IsSuccLimit α → β ∈ S → β < α → β ≤ fs α (N β)

/-- **Wilken (2026) Remark 5.2(2)(a) (Buchholz–Wainer Lemma 1)**: Every normed Bachmann system
satisfies the Bachmann property (B2). -/
theorem NormedBachmannSystem.bachmann (NB : NormedBachmannSystem) {α β : Ordinal.{0}}
    (hα : α ∈ NB.S) (hβ : β ∈ NB.S) (n : ℕ) (h1 : NB.fs α n < β) (h2 : β < α) :
    NB.fs α n ≤ NB.fs β 0 := by
  by_cases hlim : Order.IsSuccLimit β
  · by_contra hlt
    push Not at hlt
    have hN1 : NB.N (NB.fs β 0) < NB.N (NB.fs α n) :=
      NB.norm_bachmann hβ (NB.fs_mem hα n) 0 hlt h1
    have hN2 : NB.N (NB.fs α n) < NB.N β := NB.norm_bachmann hα hβ n h1 h2
    have hN3 : NB.N β ≤ NB.N (NB.fs β 0) + 1 := NB.norm_limit_le hβ hlim
    omega
  · have hβ0 : β ≠ 0 := (zero_le.trans_lt h1).ne'
    obtain ⟨β', rfl⟩ := exists_add_one_of_not_limit hβ0 hlim
    rw [NB.fs_succ hβ 0]
    exact Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using h1)

/-- In a normed Bachmann system, `n ≤ N (fs α n)` for every limit `α ∈ S`. -/
theorem NormedBachmannSystem.le_norm_fs (NB : NormedBachmannSystem) {α : Ordinal.{0}}
    (hα : α ∈ NB.S) (hlim : Order.IsSuccLimit α) : ∀ n, n ≤ NB.N (NB.fs α n)
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := NB.le_norm_fs hα hlim n
      have hlt : NB.N (NB.fs α n) < NB.N (NB.fs α (n + 1)) :=
        NB.norm_bachmann hα (NB.fs_mem hα (n + 1)) n
          (NB.fs_limit_strict hα hlim n) (NB.fs_limit_lt hα hlim (n + 1))
      omega

/-- **Wilken (2026) Remark 5.2(2)(c) (Buchholz–Wainer Lemma 1)**: Every normed Bachmann system
is regular with respect to `N`. -/
theorem NormedBachmannSystem.regular (NB : NormedBachmannSystem) {α β : Ordinal.{0}}
    (hα : α ∈ NB.S) (hlim : Order.IsSuccLimit α) (hβ : β ∈ NB.S) (hβα : β < α) :
    β ≤ NB.fs α (NB.N β) := by
  by_contra hlt
  push Not at hlt
  have h1 : NB.N (NB.fs α (NB.N β)) < NB.N β := NB.norm_bachmann hα hβ (NB.N β) hlt hβα
  have h2 : NB.N β ≤ NB.N (NB.fs α (NB.N β)) := NB.le_norm_fs hα hlim (NB.N β)
  omega

/-- Every `NormedBachmannSystem` upgrades to a `RegularBachmannSystem`. -/
def NormedBachmannSystem.toRegularBachmannSystem (NB : NormedBachmannSystem) :
    RegularBachmannSystem where
  toFundamentalSeqSystem := NB.toFundamentalSeqSystem
  bachmann := NB.bachmann
  N := NB.N
  regular := NB.regular

/-! ### Definition 5.4 & Lemma 5.5: Step-down norm `G` -/

/-- Iterated `·[0]` application `α[0]^i` (Wilken 2026 Def. 5.4). -/
def stepZeroIter (F : FundamentalSeqSystem) (α : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => α
  | i + 1 => F.fs (stepZeroIter F α i) 0

theorem stepZeroIter_succ_left (F : FundamentalSeqSystem) (α : Ordinal.{0}) (i : ℕ) :
    stepZeroIter F α (i + 1) = stepZeroIter F (F.fs α 0) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stepZeroIter, ih, stepZeroIter]

/-- **Wilken (2026) Definition 5.4**: Step-down norm `G(α) = min { i | α[0]^i = 0 }`. -/
noncomputable def stepNorm (F : FundamentalSeqSystem) (α : Ordinal.{0}) : ℕ :=
  if h : α ∈ F.S ∧ 0 < α then stepNorm F (F.fs α 0) + 1 else 0
termination_by α
decreasing_by exact F.fs_lt h.1 h.2 0

theorem stepNorm_zero (F : FundamentalSeqSystem) : stepNorm F 0 = 0 := by
  rw [stepNorm, dif_neg (fun h => lt_irrefl _ h.2)]

theorem stepNorm_pos_eq (F : FundamentalSeqSystem) {α : Ordinal.{0}} (hα : α ∈ F.S) (hpos : 0 < α) :
    stepNorm F α = stepNorm F (F.fs α 0) + 1 := by
  rw [stepNorm, dif_pos ⟨hα, hpos⟩]

theorem stepZeroIter_stepNorm (F : FundamentalSeqSystem) :
    ∀ α, α ∈ F.S → stepZeroIter F α (stepNorm F α) = 0 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ α) with rfl | hpos
    · rw [stepNorm_zero]; rfl
    · rw [stepNorm_pos_eq F hα hpos, stepZeroIter_succ_left]
      exact ih (F.fs α 0) (F.fs_lt hα hpos 0) (F.fs_mem hα 0)

theorem stepZeroIter_ne_zero_of_lt (F : FundamentalSeqSystem) :
    ∀ α, α ∈ F.S → ∀ i, i < stepNorm F α → stepZeroIter F α i ≠ 0 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα i hi
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ α) with rfl | hpos
    · rw [stepNorm_zero] at hi; omega
    · cases i with
      | zero => exact hpos.ne'
      | succ i =>
          rw [stepNorm_pos_eq F hα hpos] at hi
          rw [stepZeroIter_succ_left]
          exact ih (F.fs α 0) (F.fs_lt hα hpos 0) (F.fs_mem hα 0) i (by omega)

/-- **Wilken (2026) Lemma 5.5 (Bachmann norm monotonicity for `G`)**:
In any `BachmannSystem`, `α[n] < β < α → G(α[n]) < G(β)`. -/
theorem stepNorm_bachmann (B : BachmannSystem) {α : Ordinal.{0}} (hα : α ∈ B.S) (n : ℕ) :
    ∀ β, β ∈ B.S → B.fs α n < β → β < α → stepNorm B.toFundamentalSeqSystem (B.fs α n) <
      stepNorm B.toFundamentalSeqSystem β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ h1 h2
    have hβpos : 0 < β := zero_le.trans_lt h1
    have hle : B.fs α n ≤ B.fs β 0 := B.bachmann hα hβ n h1 h2
    rw [stepNorm_pos_eq B.toFundamentalSeqSystem hβ hβpos]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]; omega
    · have hlt' := ih (B.fs β 0) (B.fs_lt hβ hβpos 0) (B.fs_mem hβ 0) hlt
        ((B.fs_lt hβ hβpos 0).trans h2)
      omega

/-- **Wilken (2026) Lemma 5.5**: Every `BachmannSystem` equipped with `stepNorm` (`G`) is a
`NormedBachmannSystem` (and hence also a `RegularBachmannSystem`). -/
noncomputable def BachmannSystem.toNormedBachmannSystem (B : BachmannSystem) :
    NormedBachmannSystem where
  toFundamentalSeqSystem := B.toFundamentalSeqSystem
  N := stepNorm B.toFundamentalSeqSystem
  norm_bachmann hα hβ n h1 h2 := stepNorm_bachmann B hα n _ hβ h1 h2
  norm_limit_le hα hlim := by
    rw [stepNorm_pos_eq B.toFundamentalSeqSystem hα hlim.bot_lt]

/-- **Wilken (2026) Lemma 5.5 (Regularity)**: Every `BachmannSystem` is regular with respect to `G`. -/
noncomputable def BachmannSystem.toRegularBachmannSystem (B : BachmannSystem) :
    RegularBachmannSystem :=
  B.toNormedBachmannSystem.toRegularBachmannSystem

theorem lemma_5_5_regular (B : BachmannSystem) {α β : Ordinal.{0}} (hα : α ∈ B.S)
    (hlim : Order.IsSuccLimit α) (hβ : β ∈ B.S) (hβα : β < α) :
    β ≤ B.fs α (stepNorm B.toFundamentalSeqSystem β) :=
  B.toRegularBachmannSystem.regular hα hlim hβ hβα

/-! ### Definition 5.9 & Lemma 5.10(1–5) & Lemma 5.11(1): Hardy hierarchy `H_α` -/

/-- **Wilken (2026) Definition 5.9**: Hardy hierarchy `H_0(n) = n`, `H_α(n) = H_{α[n]}(n+1)`. -/
noncomputable def hardy (F : FundamentalSeqSystem) (α : Ordinal.{0}) (n : ℕ) : ℕ :=
  if h : α ∈ F.S ∧ 0 < α then hardy F (F.fs α n) (n + 1) else n
termination_by α
decreasing_by exact F.fs_lt h.1 h.2 n

theorem hardy_zero (F : FundamentalSeqSystem) (n : ℕ) : hardy F 0 n = n := by
  rw [hardy, dif_neg (fun h => lt_irrefl _ h.2)]

theorem hardy_pos_eq (F : FundamentalSeqSystem) {α : Ordinal.{0}} (hα : α ∈ F.S) (hpos : 0 < α)
    (n : ℕ) : hardy F α n = hardy F (F.fs α n) (n + 1) := by
  rw [hardy, dif_pos ⟨hα, hpos⟩]

theorem le_hardy (F : FundamentalSeqSystem) :
    ∀ α, α ∈ F.S → ∀ n, n ≤ hardy F α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα n
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ α) with rfl | hpos
    · rw [hardy_zero]
    · rw [hardy_pos_eq F hα hpos n]
      have := ih (F.fs α n) (F.fs_lt hα hpos n) (F.fs_mem hα n) (n + 1)
      omega

/-- Simultaneous transfinite induction proving Lemma 5.10(1), (2), (3) for any `BachmannSystem`. -/
theorem hardy_bachmann_props (B : BachmannSystem) :
    ∀ α, α ∈ B.S →
      (∀ n, hardy B.toFundamentalSeqSystem α n < hardy B.toFundamentalSeqSystem α (n + 1)) ∧
      (∀ γ, γ ∈ B.S → ∀ m, B.fs α m < γ → γ < α →
        ∀ n, hardy B.toFundamentalSeqSystem (B.fs α m) n ≤ hardy B.toFundamentalSeqSystem γ n) ∧
      (0 < α → ∀ m n, m ≤ n →
        hardy B.toFundamentalSeqSystem (B.fs α m) (n + 1) ≤ hardy B.toFundamentalSeqSystem α n) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    have hB : ∀ γ, γ ∈ B.S → ∀ m, B.fs α m < γ → γ < α →
        ∀ n, hardy B.toFundamentalSeqSystem (B.fs α m) n ≤ hardy B.toFundamentalSeqSystem γ n := by
      intro γ
      induction γ using WellFoundedLT.induction with
      | ind γ ihγ =>
        intro hγ m h1 h2 n
        have hγpos : 0 < γ := zero_le.trans_lt h1
        have hle : B.fs α m ≤ B.fs γ 0 := B.bachmann hα hγ m h1 h2
        have hCγ : hardy B.toFundamentalSeqSystem (B.fs γ 0) (n + 1) ≤
            hardy B.toFundamentalSeqSystem γ n := (ih γ h2 hγ).2.2 hγpos 0 n (Nat.zero_le n)
        have hAγ0 : hardy B.toFundamentalSeqSystem (B.fs γ 0) n <
            hardy B.toFundamentalSeqSystem (B.fs γ 0) (n + 1) :=
          (ih (B.fs γ 0) ((B.fs_lt hγ hγpos 0).trans h2) (B.fs_mem hγ 0)).1 n
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]; omega
        · have hstep := ihγ (B.fs γ 0) (B.fs_lt hγ hγpos 0) (B.fs_mem hγ 0) m hlt
            ((B.fs_lt hγ hγpos 0).trans h2) n
          omega
    have hC : 0 < α → ∀ m n, m ≤ n →
        hardy B.toFundamentalSeqSystem (B.fs α m) (n + 1) ≤ hardy B.toFundamentalSeqSystem α n := by
      intro hpos m n hmn
      rw [hardy_pos_eq B.toFundamentalSeqSystem hα hpos n]
      rcases eq_or_lt_of_le (B.fs_mono hα hpos hmn) with heq | hlt
      · rw [heq]
      · exact hB (B.fs α n) (B.fs_mem hα n) m hlt (B.fs_lt hα hpos n) (n + 1)
    have hA : ∀ n, hardy B.toFundamentalSeqSystem α n < hardy B.toFundamentalSeqSystem α (n + 1) := by
      intro n
      rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ α) with rfl | hpos
      · simp [hardy_zero]
      · rw [hardy_pos_eq B.toFundamentalSeqSystem hα hpos n]
        have h1 : hardy B.toFundamentalSeqSystem (B.fs α n) (n + 1) <
            hardy B.toFundamentalSeqSystem (B.fs α n) (n + 2) :=
          (ih (B.fs α n) (B.fs_lt hα hpos n) (B.fs_mem hα n)).1 (n + 1)
        have h2 : hardy B.toFundamentalSeqSystem (B.fs α n) (n + 2) ≤
            hardy B.toFundamentalSeqSystem α (n + 1) := hC hpos n (n + 1) (Nat.le_succ n)
        omega
    exact ⟨hA, hB, hC⟩

/-- **Wilken (2026) Lemma 5.10(1)**: `H_α(n) < H_α(n + 1)`. -/
theorem lemma_5_10_part1 (R : RegularBachmannSystem) {α : Ordinal.{0}} (hα : α ∈ R.S) (n : ℕ) :
    hardy R.toFundamentalSeqSystem α n < hardy R.toFundamentalSeqSystem α (n + 1) :=
  (hardy_bachmann_props R.toBachmannSystem α hα).1 n

/-- **Wilken (2026) Lemma 5.10(2)**: `β[m] < α < β → H_{β[m]}(n) ≤ H_α(n)`. -/
theorem lemma_5_10_part2 (R : RegularBachmannSystem) {α β : Ordinal.{0}} (hβ : β ∈ R.S)
    (hα : α ∈ R.S) {m : ℕ} (h1 : R.fs β m < α) (h2 : α < β) (n : ℕ) :
    hardy R.toFundamentalSeqSystem (R.fs β m) n ≤ hardy R.toFundamentalSeqSystem α n :=
  (hardy_bachmann_props R.toBachmannSystem β hβ).2.1 α hα m h1 h2 n

/-- **Wilken (2026) Lemma 5.10(3)**: `0 < α → m ≤ n → H_{α[m]}(n + 1) ≤ H_α(n)`. -/
theorem lemma_5_10_part3 (R : RegularBachmannSystem) {α : Ordinal.{0}} (hα : α ∈ R.S)
    (hpos : 0 < α) {m n : ℕ} (hmn : m ≤ n) :
    hardy R.toFundamentalSeqSystem (R.fs α m) (n + 1) ≤ hardy R.toFundamentalSeqSystem α n :=
  (hardy_bachmann_props R.toBachmannSystem α hα).2.2 hpos m n hmn

/-- **Wilken (2026) Lemma 5.10(4)**: `β < α → N β ≤ n → H_β(n + 1) ≤ H_α(n)`. -/
theorem lemma_5_10_part4 (R : RegularBachmannSystem) :
    ∀ α, α ∈ R.S → ∀ β, β ∈ R.S → β < α → ∀ n, R.N β ≤ n →
      hardy R.toFundamentalSeqSystem β (n + 1) ≤ hardy R.toFundamentalSeqSystem α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα β hβ hβα n hN
    have hαpos : 0 < α := zero_le.trans_lt hβα
    by_cases hlim : Order.IsSuccLimit α
    · have hreg : β ≤ R.fs α (R.N β) := R.regular hα hlim hβ hβα
      have h3 : hardy R.toFundamentalSeqSystem (R.fs α (R.N β)) (n + 1) ≤
          hardy R.toFundamentalSeqSystem α n :=
        lemma_5_10_part3 R hα hαpos hN
      rcases eq_or_lt_of_le hreg with heq | hlt
      · rw [heq]; exact h3
      · have hih := ih (R.fs α (R.N β)) (R.fs_lt hα hαpos (R.N β)) (R.fs_mem hα (R.N β))
          β hβ hlt n hN
        have h1 := lemma_5_10_part1 R (R.fs_mem hα (R.N β)) n
        omega
    · obtain ⟨α', rfl⟩ := exists_add_one_of_not_limit hαpos.ne' hlim
      have hle : β ≤ α' := Order.lt_succ_iff.1 (by simpa [Order.succ_eq_add_one] using hβα)
      rw [hardy_pos_eq R.toFundamentalSeqSystem hα hαpos n, R.fs_succ hα n]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hα'mem : α' ∈ R.S := by
          have := R.fs_mem hα 0; rwa [R.fs_succ hα 0] at this
        have hih := ih α' (lt_add_one α') hα'mem β hβ hlt n hN
        have h1 := lemma_5_10_part1 R hα'mem n
        omega

/-- Upward-indexed step-down sequence `α[n][n+1]⋯[n+j-1]` (for Lemma 5.10(5)). -/
def stepUp (F : FundamentalSeqSystem) (α : Ordinal.{0}) (n : ℕ) : ℕ → Ordinal.{0}
  | 0 => α
  | j + 1 => F.fs (stepUp F α n j) (n + j)

theorem stepUp_succ_left (F : FundamentalSeqSystem) (α : Ordinal.{0}) (n j : ℕ) :
    stepUp F α n (j + 1) = stepUp F (F.fs α n) (n + 1) j := by
  induction j with
  | zero => simp [stepUp]
  | succ j ih =>
      rw [stepUp, ih, stepUp]
      congr 1; omega

/-- Wilken (2026) Lemma 5.10(5) sequence `α[n : k]`. -/
def stepRange (F : FundamentalSeqSystem) (α : Ordinal.{0}) (n k : ℕ) : Ordinal.{0} :=
  if k ≤ n then α + ((n - k : ℕ) : Ordinal.{0}) else stepUp F α n (k - n)

/-- **Wilken (2026) Lemma 5.10(5)**: `H_α(n) = min { k | α[n : k] = 0 }`. -/
theorem lemma_5_10_part5 (F : FundamentalSeqSystem) :
    ∀ α, α ∈ F.S → ∀ n,
      stepRange F α n (hardy F α n) = 0 ∧
      ∀ k, k < hardy F α n → stepRange F α n k ≠ 0 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα n
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ α) with rfl | hpos
    · rw [hardy_zero]
      refine ⟨by simp [stepRange], fun k hk => ?_⟩
      rw [stepRange, if_pos hk.le, zero_add]
      intro h
      rw [← Nat.cast_zero] at h
      exact (by omega : n - k ≠ 0) (Nat.cast_injective h)
    · rw [hardy_pos_eq F hα hpos n]
      have hge : n + 1 ≤ hardy F (F.fs α n) (n + 1) :=
        le_hardy F (F.fs α n) (F.fs_mem hα n) (n + 1)
      have hih := ih (F.fs α n) (F.fs_lt hα hpos n) (F.fs_mem hα n) (n + 1)
      have hstepEq : ∀ k, n + 1 ≤ k →
          stepRange F α n k = stepRange F (F.fs α n) (n + 1) k := by
        intro k hk
        rw [stepRange, if_neg (by omega)]
        have hsub : k - n = (k - (n + 1)) + 1 := by omega
        rw [hsub, stepUp_succ_left]
        by_cases hkn1 : k = n + 1
        · subst hkn1; simp [stepRange, stepUp]
        · rw [stepRange, if_neg (by omega)]
      refine ⟨by rw [hstepEq _ hge]; exact hih.1, fun k hk => ?_⟩
      by_cases hkn : k ≤ n
      · rw [stepRange, if_pos hkn]
        intro h0
        exact hpos.ne' (add_eq_zero_iff.1 h0).1
      · rw [hstepEq k (by omega)]
        exact hih.2 k hk

/-- **Wilken (2026) Lemma 5.11(1) (Cantorian additivity of `H_α`)**:
Whenever `α + β` satisfies `(α + β)[n] = α + β[n]` for all `0 < β' ≤ β`,
we have `H_{α + β}(n) = H_α(H_β(n))` (hence `H_α(H_β(n)) ≤ H_{α + β}(n)`). -/
theorem lemma_5_11_part1 (F : FundamentalSeqSystem) {α : Ordinal.{0}} :
    ∀ β, β ∈ F.S →
      (∀ γ, γ ∈ F.S → γ ≤ β → 0 < γ →
        α + γ ∈ F.S ∧ ∀ n, F.fs (α + γ) n = α + F.fs γ n) →
      ∀ n, hardy F (α + β) n = hardy F α (hardy F β n) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ hadd n
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ β) with rfl | hpos
    · rw [add_zero, hardy_zero]
    · obtain ⟨hmem, hfs⟩ := hadd β hβ le_rfl hpos
      have hαβpos : 0 < α + β := hpos.trans_le le_add_self
      rw [hardy_pos_eq F hmem hαβpos n, hfs n, hardy_pos_eq F hβ hpos n]
      exact ih (F.fs β n) (F.fs_lt hβ hpos n) (F.fs_mem hβ n)
        (fun γ hγ hγle hγpos => hadd γ hγ (hγle.trans (F.fs_lt hβ hpos n).le) hγpos) (n + 1)

end Section4

/-!
## Section 5: Verified Concrete `fseq` Examples (Wilken 2026 Remarks 3.7–3.8) & `R1Calculator` Checks

Computes exact values of `domInd` and `fseq` for `ω = ϑ_0(1)`, `ω² = ϑ_0(2)`, `ε₀ = ϑ_0(Ω_1)`,
`ε₁ = ϑ_0(Ω_1 + 1)`, and `φ_ω(0) = ϑ_0(ϑ_1(1))`, corroborating Wilken (2026) Remarks 3.7–3.8,
and verifies `< ε₀` ordinal notation checkpoints via `R1Calculator` (`by decide`).
-/

section Section5

private theorem lt_thetaLimSup_of_TLim {i : ℕ} {ξ : Ordinal.{0}}
    (hT : TLim stdΩ 0 ξ) (hlt : ξ < stdΩ (i + 2)) :
    ξ < thetaLimSup stdΩ (i + 1) :=
  (lt_thetaLimSup_iff_TLim stdLadder).2 ⟨TLim_mono stdLadder hT (i + 1) (Nat.zero_le _), hlt⟩

private theorem one_lt_stdΩ (k : ℕ) : (1 : Ordinal.{0}) < stdΩ (k + 1) := by
  rw [← stdΩ_zero]
  exact stdLadder.strictMono (Nat.zero_lt_succ k)

private theorem nat_lt_stdΩ (n k : ℕ) : (n : Ordinal.{0}) < stdΩ (k + 1) := by
  induction n with
  | zero => simpa using stdLadder.pos (k + 1)
  | succ n ih =>
      rw [Nat.cast_succ]
      exact stdLadder.principal (k + 1) ih (one_lt_stdΩ k)

private theorem TLim_nat (n : ℕ) : TLim stdΩ 0 (n : Ordinal.{0}) := by
  induction n with
  | zero => simpa using TLim.lowΩ (stdLadder.pos 0)
  | succ n ih =>
      simpa [Nat.cast_succ] using TLim.add ih TLim_one

private theorem TLim_stdΩ (k : ℕ) : TLim stdΩ 0 (stdΩ k) := by
  have h0 : (0 : Ordinal.{0}) < thetaLimSup stdΩ (k + 1) :=
    lt_thetaLimSup_of_TLim (TLim.lowΩ (stdLadder.pos 0)) (stdLadder.pos (k + 2))
  have h := TLim.high (Ω := stdΩ) (m := 0) (k := k) (Nat.zero_le _)
    (h0.trans (thetaLimSup_lt stdLadder (k + 1))) (TLim.lowΩ (stdLadder.pos 0))
  rwa [thetaLim_zero stdLadder] at h

private theorem starLim_zero_at (k : ℕ) : starLim stdΩ k 0 = 0 :=
  le_antisymm (starLim_le_self stdLadder (TLim.lowΩ (stdLadder.pos (k + 1))) (stdLadder.pos (k + 1)))
    zero_le

private theorem starLim_stdΩ_1 : starLim stdΩ 0 (stdΩ 1) = 0 :=
  starLim_Omega1 stdLadder

private theorem not_isSuccLimit_nat (n : ℕ) : ¬ Order.IsSuccLimit (n : Ordinal.{0}) := by
  cases n with
  | zero => intro h; exact h.ne_bot rfl
  | succ n =>
      intro h
      rw [Nat.cast_succ, ← Order.succ_eq_add_one] at h
      exact Order.not_isSuccLimit_succ (n : Ordinal.{0}) h

private theorem thetaLim_gt_stdΩ_of_pos {i : ℕ} {ξ : Ordinal.{0}}
    (hpos : 0 < ξ) (hd : ξ < thetaLimSup stdΩ (i + 1)) :
    stdΩ i < thetaLim stdΩ i ξ := by
  have h0 : (0 : Ordinal.{0}) < thetaLimSup stdΩ (i + 1) :=
    lt_thetaLimSup_of_TLim (TLim.lowΩ (stdLadder.pos 0)) (stdLadder.pos (i + 2))
  rw [← thetaLim_zero stdLadder i, thetaLim_lt_thetaLim_iff stdLadder h0 hd]
  left
  refine ⟨hpos, ?_⟩
  rw [starLim_zero_at]
  exact thetaLim_pos stdLadder i ξ

/-- `ϑ_i(1)[ζ] = Ω_i · (ζ + 1)` for every `i : ℕ` (in particular, `ω[n] = n + 1` for `i = 0`
and `ϑ_1(1)[n] = Ω_1 · (n + 1)` for `i = 1`). -/
theorem fseq_theta_one (i : ℕ) (ζ : Ordinal.{0}) :
    fseq (thetaLim stdΩ i 1) ζ = stdΩ i * (ζ + 1) := by
  have h1lt : (1 : Ordinal.{0}) < stdΩ (i + 1) := one_lt_stdΩ i
  have hd : (0 : Ordinal.{0}) + 1 < thetaLimSup stdΩ (i + 1) := by
    rw [zero_add]
    exact lt_thetaLimSup_of_TLim TLim_one (h1lt.trans (stdLadder.strictMono (Nat.lt_succ_self _)))
  have hT : TLim stdΩ 0 ((0 : Ordinal.{0}) + 1) := by rw [zero_add]; exact TLim_one
  have hΩ1 : (1 : Ordinal.{0}) ≤ stdΩ i := by
    rw [← stdΩ_zero]; exact stdLadder.strictMono.monotone (Nat.zero_le i)
  have hgt1 : 1 < thetaLim stdΩ i ((0 : Ordinal.{0}) + 1) :=
    hΩ1.trans_lt (thetaLim_gt_stdΩ_of_pos (by rw [zero_add]; exact zero_lt_one) hd)
  have h := fseq_theta (i := i) (Δ := 0) (η := 1) (dvd_zero _) h1lt hd hT hgt1 ζ
  rw [zero_add] at h
  have hnotL : ¬ Order.IsSuccLimit (1 : Ordinal.{0}) := by
    simpa using not_isSuccLimit_nat 1
  rw [h, if_neg (fun hc => hnotL hc.1), if_pos rfl, if_pos one_ne_zero]
  congr 1
  unfold suppTerm suppTermAux
  by_cases hF : SupF stdΩ i 0 1
  · rw [if_pos hF, locPred_eq_of_supF (dvd_zero _) h1lt hd hT hF]
    have hle := hF.2 0 zero_lt_one
    rw [zero_add, thetaLim_zero stdLadder i] at hle
    exact le_antisymm hΩ1 hle
  · rw [if_neg hF, if_neg (fun hc => one_ne_zero hc.1),
      if_pos ⟨0, (zero_add 1).symm⟩, show predOrd 1 = 0 from by
        have := predOrd_add_one 0; simpa using this,
      add_zero, thetaLim_zero stdLadder i]

/-- `ω²[ζ] = ω · (ζ + 1)` (`ϑ_0(2)[ζ] = ϑ_0(1) · (ζ + 1)`). -/
theorem fseq_omega_sq (ζ : Ordinal.{0}) :
    fseq (thetaLim stdΩ 0 2) ζ = thetaLim stdΩ 0 1 * (ζ + 1) := by
  have h2lt : (2 : Ordinal.{0}) < stdΩ 1 := by simpa using nat_lt_stdΩ 2 0
  have hT2 : TLim stdΩ 0 (2 : Ordinal.{0}) := by simpa using TLim_nat 2
  have hd : (0 : Ordinal.{0}) + 2 < thetaLimSup stdΩ 1 := by
    rw [zero_add]
    exact lt_thetaLimSup_of_TLim hT2 (h2lt.trans (stdLadder.strictMono (Nat.lt_succ_self _)))
  have hgt1 : 1 < thetaLim stdΩ 0 ((0 : Ordinal.{0}) + 2) := by
    have := thetaLim_gt_stdΩ_of_pos (i := 0) (by rw [zero_add]; norm_num) hd
    rwa [stdΩ_zero] at this
  have h := fseq_theta (i := 0) (Δ := 0) (η := 2) (dvd_zero _) h2lt hd (by rwa [zero_add]) hgt1 ζ
  rw [zero_add] at h
  have hnotL : ¬ Order.IsSuccLimit (2 : Ordinal.{0}) := by simpa using not_isSuccLimit_nat 2
  have h2ne0 : (2 : Ordinal.{0}) ≠ 0 := by norm_num
  have h1lt2 : (1 : Ordinal.{0}) < 2 := by norm_num
  have hnotF : ¬ SupF stdΩ 0 0 2 := by
    intro hF
    have hle := hF.2 1 h1lt2
    rw [zero_add] at hle
    have hω_gt_2 : (2 : Ordinal.{0}) < thetaLim stdΩ 0 1 := by
      have h1lt : (1 : Ordinal.{0}) < stdΩ 1 := one_lt_stdΩ 0
      have hd1 : (1 : Ordinal.{0}) < thetaLimSup stdΩ 1 :=
        lt_thetaLimSup_of_TLim TLim_one (h1lt.trans (stdLadder.strictMono (Nat.lt_succ_self _)))
      have hP := thetaLim_principal stdLadder 0 1
      have hgt1' : (1 : Ordinal.{0}) < thetaLim stdΩ 0 1 := by
        have := thetaLim_gt_stdΩ_of_pos (i := 0) zero_lt_one hd1
        rwa [stdΩ_zero] at this
      have h11 : (1 : Ordinal.{0}) + 1 < thetaLim stdΩ 0 1 := hP hgt1' hgt1'
      simpa [one_add_one_eq_two] using h11
    exact hω_gt_2.not_ge hle
  rw [h, if_neg (fun hc => hnotL hc.1), if_pos rfl, if_pos h2ne0]
  congr 1
  unfold suppTerm suppTermAux
  rw [if_neg hnotF, if_neg (fun hc => h2ne0 hc.1),
    if_pos ⟨1, by norm_num⟩, show predOrd 2 = 1 from by
      have := predOrd_add_one 1; simpa [one_add_one_eq_two] using this, zero_add]

/-- **Wilken (2026) Remark 3.7 (for `ε₀ = ϑ_0(Ω_1)`)**:
`ε₀[0] = 1` and `ε₀[n + 1] = ϑ_0(ε₀[n])`. -/
theorem fseq_eps0 (n : ℕ) :
    fseq (thetaLim stdΩ 0 (stdΩ 1)) 0 = 1 ∧
    fseq (thetaLim stdΩ 0 (stdΩ 1)) ((n + 1 : ℕ) : Ordinal.{0}) =
      thetaLim stdΩ 0 (fseq (thetaLim stdΩ 0 (stdΩ 1)) (n : Ordinal.{0})) := by
  have hΔ : stdΩ 1 ∣ stdΩ 1 := dvd_refl _
  have hη : (0 : Ordinal.{0}) < stdΩ 1 := stdLadder.pos 1
  have hTΩ1 : TLim stdΩ 0 (stdΩ 1) := TLim_stdΩ 1
  have hd : stdΩ 1 + 0 < thetaLimSup stdΩ 1 := by
    rw [add_zero]
    exact lt_thetaLimSup_of_TLim hTΩ1 (stdLadder.strictMono (Nat.lt_succ_self 1))
  have hgt1 : 1 < thetaLim stdΩ 0 (stdΩ 1 + 0) := by
    have := thetaLim_gt_stdΩ_of_pos (i := 0) (by rw [add_zero]; exact stdLadder.pos 1) hd
    rwa [stdΩ_zero] at this
  have hchi : chiAt stdΩ 0 (stdΩ 1) = 1 := chiAt_Omega_self 0
  have hsupp : suppTerm 0 (stdΩ 1) 0 = 0 := by
    unfold suppTerm suppTermAux
    have hnotF : ¬ SupF stdΩ 0 (stdΩ 1) 0 := fun hF => hF.1.ne_bot rfl
    rw [if_neg hnotF]
    have hnotC : ¬ ((0 : Ordinal.{0}) = 0 ∧ 1 < locLenAt stdΩ 0 (thetaLim stdΩ 0 (stdΩ 1 + 0)) ∧
        starLim stdΩ 0 (fseq (stdΩ 1) 0) < locPred stdΩ 0 (thetaLim stdΩ 0 (stdΩ 1 + 0)) ∧
        locPred stdΩ 0 (thetaLim stdΩ 0 (stdΩ 1 + 0)) = starLim stdΩ 0 (stdΩ 1)) := by
      intro hc
      rw [hc.2.2.2, starLim_stdΩ_1] at hc
      exact not_lt_of_ge zero_le hc.2.2.1
    rw [if_neg hnotC]
    have hnotS : ¬ ∃ η', (0 : Ordinal.{0}) = η' + 1 := by
      rintro ⟨η', h0⟩
      exact (zero_le.trans_lt (lt_add_one η')).ne h0
    rw [if_neg hnotS]
  have hf : ∀ m : ℕ, fseq (thetaLim stdΩ 0 (stdΩ 1)) (m : Ordinal.{0}) =
      fseqIter 0 (fun x => fseq (stdΩ 1) x) 0 m := by
    intro m
    have h := fseq_theta hΔ hη hd (by rwa [add_zero]) hgt1 (m : Ordinal.{0})
    rw [add_zero] at h
    rw [h, if_neg (fun hc => hc.1.ne_bot rfl), if_neg (stdLadder.pos 1).ne',
      if_pos hchi, hsupp, ordToNat_natCast]
  constructor
  · have h0 := hf 0
    simp only [Nat.cast_zero, fseqIter, fseq_Omega_succ, thetaLim_zero stdLadder, stdΩ_zero] at h0
    exact h0
  · rw [hf (n + 1), fseqIter, fseq_Omega_succ, ← hf n]

/-- **Wilken (2026) Remark 3.8(1) (for `ε₁ = ϑ_0(Ω_1 + 1)`)**:
`ε₁[0] = ϑ_0(ε₀)` and `ε₁[n + 1] = ϑ_0(ε₁[n])`. -/
theorem fseq_eps1 (n : ℕ) :
    fseq (thetaLim stdΩ 0 (stdΩ 1 + 1)) 0 = thetaLim stdΩ 0 (thetaLim stdΩ 0 (stdΩ 1)) ∧
    fseq (thetaLim stdΩ 0 (stdΩ 1 + 1)) ((n + 1 : ℕ) : Ordinal.{0}) =
      thetaLim stdΩ 0 (fseq (thetaLim stdΩ 0 (stdΩ 1 + 1)) (n : Ordinal.{0})) := by
  have hΔ : stdΩ 1 ∣ stdΩ 1 := dvd_refl _
  have hη : (1 : Ordinal.{0}) < stdΩ 1 := one_lt_stdΩ 0
  have hTΩ1 : TLim stdΩ 0 (stdΩ 1) := TLim_stdΩ 1
  have hT : TLim stdΩ 0 (stdΩ 1 + 1) := TLim.add hTΩ1 TLim_one
  have hΩ12 : stdΩ 1 + 1 < stdΩ 2 := by
    have hP : IsPrincipal (· + ·) (stdΩ 2) := stdLadder.principal 2
    exact hP (stdLadder.strictMono (Nat.lt_succ_self 1)) (one_lt_stdΩ 1)
  have hd : stdΩ 1 + 1 < thetaLimSup stdΩ 1 := lt_thetaLimSup_of_TLim hT hΩ12
  have hgt1 : 1 < thetaLim stdΩ 0 (stdΩ 1 + 1) := by
    have := thetaLim_gt_stdΩ_of_pos (i := 0) ((stdLadder.pos 1).trans_le le_self_add) hd
    rwa [stdΩ_zero] at this
  have hchi : chiAt stdΩ 0 (stdΩ 1) = 1 := chiAt_Omega_self 0
  have hsupp : suppTerm 0 (stdΩ 1) 1 = thetaLim stdΩ 0 (stdΩ 1) := by
    unfold suppTerm suppTermAux
    have hnotF : ¬ SupF stdΩ 0 (stdΩ 1) 1 := by
      intro hF
      have hle := hF.2 0 zero_lt_one
      rw [add_zero] at hle
      have hε0gt1 : (1 : Ordinal.{0}) < thetaLim stdΩ 0 (stdΩ 1) := by
        have hd0 : stdΩ 1 < thetaLimSup stdΩ 1 :=
          lt_thetaLimSup_of_TLim hTΩ1 (stdLadder.strictMono (Nat.lt_succ_self 1))
        have := thetaLim_gt_stdΩ_of_pos (i := 0) (stdLadder.pos 1) hd0
        rwa [stdΩ_zero] at this
      exact hε0gt1.not_ge hle
    rw [if_neg hnotF, if_neg (fun hc => one_ne_zero hc.1),
      if_pos ⟨0, (zero_add 1).symm⟩, show predOrd 1 = 0 from by
        have := predOrd_add_one 0; simpa using this, add_zero]
  have hf : ∀ m : ℕ, fseq (thetaLim stdΩ 0 (stdΩ 1 + 1)) (m : Ordinal.{0}) =
      fseqIter 0 (fun x => fseq (stdΩ 1) x) (thetaLim stdΩ 0 (stdΩ 1)) m := by
    intro m
    have h := fseq_theta hΔ hη hd hT hgt1 (m : Ordinal.{0})
    have hnotL : ¬ Order.IsSuccLimit (1 : Ordinal.{0}) := by simpa using not_isSuccLimit_nat 1
    rw [h, if_neg (fun hc => hnotL hc.1), if_neg (stdLadder.pos 1).ne',
      if_pos hchi, hsupp, ordToNat_natCast]
  constructor
  · have h0 := hf 0
    simp only [Nat.cast_zero, fseqIter, fseq_Omega_succ] at h0
    exact h0
  · rw [hf (n + 1), fseqIter, fseq_Omega_succ, ← hf n]

/-- **Wilken (2026) Remark 3.7(1) (for `φ_ω(0) = ϑ_0(ϑ_1(1))`)**:
`φ_ω(0)[n] = ϑ_0(Ω_1 · (n + 1))`. -/
theorem fseq_phi_omega_0 (ζ : Ordinal.{0}) :
    fseq (thetaLim stdΩ 0 (thetaLim stdΩ 1 1)) ζ = thetaLim stdΩ 0 (stdΩ 1 * (ζ + 1)) := by
  have h1lt2 : (1 : Ordinal.{0}) < stdΩ 2 := one_lt_stdΩ 1
  have hd1 : (1 : Ordinal.{0}) < thetaLimSup stdΩ 2 :=
    lt_thetaLimSup_of_TLim TLim_one (h1lt2.trans (stdLadder.strictMono (Nat.lt_succ_self _)))
  have hTΔ : TLim stdΩ 0 (thetaLim stdΩ 1 1) :=
    TLim.high (Nat.zero_le 1) (hd1.trans (thetaLimSup_lt stdLadder 2)) TLim_one
  have hΔgt : stdΩ 1 < thetaLim stdΩ 1 1 := thetaLim_gt_stdΩ_of_pos zero_lt_one hd1
  have hΔdvd : stdΩ 1 ∣ thetaLim stdΩ 1 1 :=
    principal_dvd_of_le (stdLadder.principal 1) (stdLadder.pos 1).ne'
      (thetaLim_principal stdLadder 1 1) hΔgt.le
  have hΔlt2 : thetaLim stdΩ 1 1 < stdΩ 2 := thetaLim_lt stdLadder (k := 1) hd1
  have hd0 : thetaLim stdΩ 1 1 + 0 < thetaLimSup stdΩ 1 := by
    rw [add_zero]; exact lt_thetaLimSup_of_TLim hTΔ hΔlt2
  have hgt1 : 1 < thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0) := by
    have := thetaLim_gt_stdΩ_of_pos (i := 0) (by rw [add_zero]; exact thetaLim_pos stdLadder 1 1) hd0
    rwa [stdΩ_zero] at this
  have hchi0 : chiAt stdΩ 0 (thetaLim stdΩ 1 1) = 0 := by
    have hnotL : ¬ Order.IsSuccLimit (1 : Ordinal.{0}) := by simpa using not_isSuccLimit_nat 1
    have h := chiAt_theta (j := 0) (i := 1) (Δ := 0) (η := 1) (dvd_zero _)
      h1lt2 (by rwa [zero_add])
    rw [zero_add] at h
    rw [h, if_neg (by omega), if_neg (fun hc => one_ne_zero hc.2),
      if_neg (fun hc => hnotL hc.1), chiAt_of_lt (stdLadder.pos 1)]
  have hst1 : starLim stdΩ 0 (thetaLim stdΩ 1 1) ≤ 1 := by
    have hTΔ1 : TLim stdΩ 1 (thetaLim stdΩ 1 1) := TLim_mono stdLadder hTΔ 1 (Nat.zero_le 1)
    rcases starLim_mem stdLadder (m := 0) hTΔ1 with h | h
    · rw [h]; exact zero_le
    · rcases Sub.app_cases stdLadder h.1 hd1 with heq | ⟨_, hsub⟩
      · rw [heq] at h
        exact absurd h.2.2.2 (not_lt.2 (Omega_le_thetaLim stdLadder 1 1))
      · have hT1 : TLim stdΩ 1 1 := TLim.lowΩ (one_lt_stdΩ 0)
        have hle1 : starLim stdΩ 0 (thetaLim stdΩ 1 1) ≤ starLim stdΩ 0 1 :=
          le_starLim stdLadder hT1 ⟨hsub, h.2.1, h.2.2.1, h.2.2.2⟩
        exact hle1.trans (starLim_le_self stdLadder hT1 (one_lt_stdΩ 0))
  have hsupp : suppTerm 0 (thetaLim stdΩ 1 1) 0 = 0 := by
    unfold suppTerm suppTermAux
    have hnotF : ¬ SupF stdΩ 0 (thetaLim stdΩ 1 1) 0 := fun hF => hF.1.ne_bot rfl
    rw [if_neg hnotF]
    have hnotC : ¬ ((0 : Ordinal.{0}) = 0 ∧
        1 < locLenAt stdΩ 0 (thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0)) ∧
        starLim stdΩ 0 (fseq (thetaLim stdΩ 1 1) 0) <
          locPred stdΩ 0 (thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0)) ∧
        locPred stdΩ 0 (thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0)) =
          starLim stdΩ 0 (thetaLim stdΩ 1 1)) := by
      intro hc
      have hα : IsTheta0 (shiftΩ stdΩ 0) (thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0)) :=
        isTheta0_shift_of_thetaLim hd0 (by rwa [add_zero])
      have h1lt : 1 < locPred stdΩ 0 (thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0)) := by
        unfold locPred
        have hlt := loc_strictMono (shiftLadder stdLadder 0) hα
          (show 0 < locLen (shiftΩ stdΩ 0) (thetaLim stdΩ 0 (thetaLim stdΩ 1 1 + 0)) - 1 by
            have := hc.2.1; unfold locLenAt at this; omega)
          (Nat.sub_le _ _)
        simpa [loc_zero, shiftΩ, stdΩ_zero, locAt, locLenAt] using hlt
      exact (h1lt.trans_le (hc.2.2.2 ▸ hst1)).false
    rw [if_neg hnotC]
    have hnotS : ¬ ∃ η', (0 : Ordinal.{0}) = η' + 1 := by
      rintro ⟨η', h0⟩
      exact (zero_le.trans_lt (lt_add_one η')).ne h0
    rw [if_neg hnotS]
  have h := fseq_theta hΔdvd (stdLadder.pos 1) hd0 (by rwa [add_zero]) hgt1 ζ
  rw [add_zero] at h
  rw [h, if_neg (fun hc => hc.1.ne_bot rfl), if_neg (thetaLim_pos stdLadder 1 1).ne',
    if_neg (by rw [hchi0]; decide), hsupp, add_zero, fseq_theta_one 1 ζ]

/-- Every element of `1^∞ = oneInf stdΩ` has domain indicator `d(α) = 0`. -/
theorem domInd_eq_zero_of_oneInf {α : Ordinal.{0}} (hT : TLim stdΩ 0 α) (hlt : α < stdΩ 1) :
    domInd α = 0 :=
  Nat.eq_zero_of_le_zero (domInd_le_of_lt_Omega hT hlt)

/-! ### Verified `< ε₀` checkpoints via `R1Calculator` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def wNoteZero : ONote := ONote.zero
private def wNoteOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def wNoteTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def wNoteOmega : ONote := ONote.oadd wNoteOne 1 ONote.zero
private def wNoteOmegaSucc : ONote := ONote.oadd wNoteOne 1 wNoteOne
private def wNoteOmegaSq : ONote := ONote.oadd wNoteTwo 1 ONote.zero
private def wNoteOmegaSqSucc : ONote := ONote.oadd wNoteTwo 1 wNoteOne
private def wNoteOmegaPowOmega : ONote := ONote.oadd wNoteOmega 1 ONote.zero
private def wNoteOmegaPowOmegaSucc : ONote := ONote.oadd wNoteOmega 1 wNoteOne
private def wNoteTower3 : ONote := ONote.oadd wNoteOmegaPowOmega 1 ONote.zero
private def wNoteTower3Succ : ONote := ONote.oadd wNoteOmegaPowOmega 1 wNoteOne

/-- `R1Calculator` (`by decide`) corroboration for concrete `< ε₀` ordinals
(`0, 1, ω, ω², ω^ω, ω^{ω^ω}`) matching our `fseq` checkpoints below `ε₀`. -/
theorem r1calc_below_eps0_checks :
    endpoint wNoteZero = wNoteZero ∧
    endpoint wNoteOne = wNoteOne ∧
    endpoint wNoteOmega = wNoteOmegaSucc ∧
    endpoint wNoteOmegaSq = ONote.oadd wNoteTwo 1 wNoteTwo ∧
    endpoint wNoteOmegaPowOmega = ONote.oadd wNoteOmega 1 wNoteOmegaSucc ∧
    endpoint wNoteTower3 = ONote.oadd wNoteOmegaPowOmega 1 (ONote.oadd wNoteOmega 1 wNoteOmegaSucc) ∧
    intervalCheck ⟨wNoteZero, by decide⟩ ⟨wNoteOne, by decide⟩ = false ∧
    intervalCheck ⟨wNoteOmega, by decide⟩ ⟨wNoteOmegaSucc, by decide⟩ = true ∧
    intervalCheck ⟨wNoteOmegaSq, by decide⟩ ⟨wNoteOmegaSqSucc, by decide⟩ = true ∧
    intervalCheck ⟨wNoteOmegaPowOmega, by decide⟩ ⟨wNoteOmegaPowOmegaSucc, by decide⟩ = true ∧
    intervalCheck ⟨wNoteTower3, by decide⟩ ⟨wNoteTower3Succ, by decide⟩ = true := by
  decide

end R1CalcChecks

end Section5

end LogicUnity.CrossRepo.Wilken2026FundSeq

/-! ## Axiom Audit -/
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.cnorm_isNorm
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_3_4
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.supF_iff
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.locPred_eq_of_supF
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_3_9_part1
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.NormedBachmannSystem.bachmann
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.NormedBachmannSystem.regular
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.stepNorm_bachmann
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_5_regular
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_10_part1
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_10_part2
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_10_part3
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_10_part4
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_10_part5
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.lemma_5_11_part1
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.fseq_theta_one
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.fseq_omega_sq
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.fseq_eps0
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.fseq_eps1
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.fseq_phi_omega_0
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.domInd_eq_zero_of_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2026FundSeq.r1calc_below_eps0_checks
