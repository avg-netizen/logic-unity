import LogicUnity.CrossRepo.JointPinsCoreLocation
import LogicUnity.CrossRepo.HardyVisibilityValid
import LogicUnity.TrackA.RawRank3
import R1Calculator.Correctness

/-! # Clean-Pattern Rank Lower Bounds (`φ(2, 0) ≤ S_clean ≤ C_E`) and ZFC Calibration of `C_E`

Addresses Question (2) of active target `JOINTPINS` in `ROADMAP.md` (continuing from A-R1520
`JointPinsCoreLocation`, non-overlapping with `1850-jointpins-core-hardwalls`):
*"Is `C_E` the supremum of the ranks of valid clean patterns, or larger?"*

1. **Unconditional ZFC `ω^ω` lower bound and divisibility on every `Core` point (and `C_E`):**
   Using only positive `Reach` (`E 0`) downward closure and finite reflection, we prove by
   induction on `k : ℕ` that `Reach a (a + k)` implies `∀ x < a, x + ω ^ k ≤ a`. Consequently,
   every `Core a` in `Ordinal.{0}` satisfies `∀ x < a, x + ω ^ ω ≤ a`, hence `ω ^ ω ≤ a` and
   `a % (ω ^ ω) = 0` unconditionally in ZFC (`core_omega_pow_omega_le`, `core_mod_omega_pow_omega`,
   `least_core_omega_pow_omega_le`).
   (Note: the naive shortcut `Reach a c → PureR1.R1 a c` is NOT used here because
   `R1Calculator.PureR1.R1` reflects `R1` in both directions `↔`, whereas `JointPins.E` is
   purely positive and also preserves higher-width rows.)

2. **Transfer-free `U3` patterns are `Valid` and `Clean` (`φ(2, 0)` lower bound in ZFC):**
   Every `.tr`-free whole-pattern term `x : U3` (`Top x ∧ NoTr x`) encodes to a `Valid` and
   `Clean` Qi pattern `pat3 x` (`clean_pat3_of_noTr`), including `p_ep = pat3 (theta 0)` of
   exact raw rank `ε₀ = veblen 1 0` (`pEp_clean`). Moreover, `.tr`-free `Top` terms realize
   every ordinal `α < φ(2, 0) = veblen 2 0` (`noTr_top_surjective`, `phi20_realized_by_valid_clean`).

3. **Comparison between `S_clean` and `C_E` (`ROADMAP.md` `JOINTPINS` Question 2):**
   Defining `cleanRankSup` as the supremum of raw ranks of ranked valid clean patterns:
   - **Unconditionally in ZFC:** `φ(2, 0) ≤ cleanRankSup` (`phi20_le_cleanRankSup`),
     `ε₀ < cleanRankSup` (`eps0_lt_cleanRankSup`), and `cleanRankSup` is strictly greater than
     every valid clean pattern's rank (`hasRankRaw_lt_cleanRankSup`, hence `cleanRankSup` is a
     limit ordinal).
   - **Under `M : NormalMeasure Λ`:** `φ(2, 0) ≤ cleanRankSup ≤ C_E`
     (`cleanRankSup_le_least_core_of_normalMeasure`, `phi20_le_least_core_of_normalMeasure`),
     and in particular `ε₀ < C_E` (`eps0_lt_least_core_of_normalMeasure`).

4. **`R1Calculator` checks below `ε₀` (`by decide`):**
   Kernel-verified `endpoint` and `intervalCheck` checks at `ω`, `ω^2`, `ω^3`, and `ω^ω`.
-/

namespace LogicUnity.CrossRepo.JointPinsCleanRankCalibration

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.HardyVisibility
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.TrackA.U3
open LogicUnity.Lanes.AstraA8
open RawBLPWellFormed RawCallOrder

set_option linter.unusedSectionVars false

/-! ### 1. Unconditional ZFC `ω^ω` calibration of `Core` and `C_E` -/

section CoreOmegaPowOmega

private abbrev O := Ordinal.{0}

/-- Downward closure of `Reach` (`E 0`) on the right. -/
theorem reach_down_right {a b c : O} (h : Reach a c) (hab : a ≤ b) (hbc : b ≤ c) :
    Reach a b := by
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hab⟩, fun F low => ?_⟩
  obtain ⟨f, r⟩ := h.respond F (fun p hp => (low p hp).trans_le hbc)
  exact ⟨f, r.mono, r.fix, fun i hi hp => by
    have : i = 0 := by omega
    subst this
    exact absurd (low _ hp) (lt_irrefl _), r.bound, r.keep⟩

/-- If `Reach a (a + 1)` holds in `Ordinal.{0}`, then `a` is a limit ordinal (in particular
`∀ x < a, x + ω ≤ a`). -/
theorem reach_add_one_add_omega_le {a : O} (h : Reach a (a + 1)) :
    ∀ x < a, x + ω ≤ a := by
  have hsucc : ∀ y < a, y + 1 < a := by
    intro y hy
    let F : Finset O := {y, a}
    have low : ∀ p ∈ F, p < a + 1 := by
      intro p hp
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hy.trans (lt_add_one a)
      · exact lt_add_one _
    obtain ⟨f, r⟩ := h.respond F low
    have hfy : f y = y := r.fix y (by simp [F]) hy
    have hlt : y < f a := by
      rw [← hfy]
      exact r.mono y (by simp [F]) a (by simp [F]) hy
    have hfa : f a < a := r.bound a (by simp [F])
    exact (Order.add_one_le_of_lt hlt).trans_lt hfa
  intro x hx
  have hnat : ∀ n : ℕ, x + (n : O) < a := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hsucc _ ih
  have hsup : x + ω = ⨆ n : ℕ, x + (n : O) := by
    rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
  rw [hsup]
  exact Ordinal.iSup_le fun n => (hnat n).le

/-- **Inductive `Reach`-chain lower bound:** for every `k : ℕ`, `Reach a (a + (k + 1))`
implies `∀ x < a, x + ω ^ (k + 1) ≤ a`. -/
theorem reach_add_nat_add_omega_pow_le :
    ∀ (k : ℕ) {a : O}, Reach a (a + ((k + 1 : ℕ) : O)) →
      ∀ x < a, x + ω ^ ((k + 1 : ℕ) : O) ≤ a
  | 0, a, h => by
    simpa using reach_add_one_add_omega_le (by simpa using h)
  | k + 1, a, h => by
    have hstep : ∀ y < a, y + ω ^ ((k + 1 : ℕ) : O) < a := by
      intro y hy
      have hprev : Reach a (a + ((k + 1 : ℕ) : O)) :=
        reach_down_right h le_self_add (add_le_add_right (by norm_cast; omega) a)
      let F : Finset O := insert y ((Finset.range (k + 2)).image (fun m : ℕ => a + (m : O)))
      have mem_y : y ∈ F := Finset.mem_insert_self y _
      have mem_am (m : ℕ) (hm : m ≤ k + 1) : a + (m : O) ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      have mem_a : a ∈ F := by simpa using mem_am 0 (Nat.zero_le _)
      have low : ∀ p ∈ F, p < a + ((k + 2 : ℕ) : O) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hy.trans (lt_add_of_pos_right a (by exact_mod_cast Nat.succ_pos (k + 1)))
        · rcases Finset.mem_image.mp hp' with ⟨m, hm, rfl⟩
          have hm' : m < k + 2 := Finset.mem_range.mp hm
          exact add_lt_add_right (Nat.cast_lt.mpr hm') a
      obtain ⟨f, r⟩ := h.respond F low
      have hfy : f y = y := r.fix y mem_y hy
      have hya : y < f a := by
        rw [← hfy]
        exact r.mono y mem_y a mem_a hy
      have hfa_lt : f a < a := r.bound a mem_a
      have hreach_f : Reach (f a) (f (a + ((k + 1 : ℕ) : O))) := by
        have hkeep := r.keep 0 (fun _ => a) (fun _ => a + ((k + 1 : ℕ) : O)) hprev
          (fun _ _ => ⟨mem_a, mem_am (k + 1) le_rfl⟩)
        exact hkeep.congr (fun _ _ => rfl) (fun _ _ => rfl)
      have hmono_am : ∀ m ≤ k + 1, f a + (m : O) ≤ f (a + (m : O)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have h1 : f a + (m : O) ≤ f (a + (m : O)) := ih (by omega)
          have h2 : f (a + (m : O)) < f (a + ((m + 1 : ℕ) : O)) :=
            r.mono _ (mem_am m (by omega)) _ (mem_am (m + 1) hm)
              (add_lt_add_right (by norm_cast; omega) a)
          have h3 : f (a + (m : O)) + 1 ≤ f (a + ((m + 1 : ℕ) : O)) :=
            Order.add_one_le_of_lt h2
          calc f a + ((m + 1 : ℕ) : O) = f a + (m : O) + 1 := by rw [Nat.cast_succ, add_assoc]
            _ ≤ f (a + (m : O)) + 1 := add_le_add_left h1 1
            _ ≤ f (a + ((m + 1 : ℕ) : O)) := h3
      have hreach_fa : Reach (f a) (f a + ((k + 1 : ℕ) : O)) :=
        reach_down_right hreach_f le_self_add (hmono_am (k + 1) le_rfl)
      have hbound : y + ω ^ ((k + 1 : ℕ) : O) ≤ f a :=
        reach_add_nat_add_omega_pow_le k hreach_fa y hya
      exact hbound.trans_lt hfa_lt
    intro x hx
    have hnat : ∀ n : ℕ, x + ω ^ ((k + 1 : ℕ) : O) * (n : O) < a := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : O) = (n : O) + 1 by norm_cast, mul_add, mul_one, ← add_assoc]
        exact hstep _ ih
    have hpow : (ω : O) ^ ((k + 2 : ℕ) : O) = ω ^ ((k + 1 : ℕ) : O) * ω := by
      rw [show ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 by norm_cast, Ordinal.opow_add,
        Ordinal.opow_one]
    have hsup : x + ω ^ ((k + 2 : ℕ) : O) = ⨆ n : ℕ, x + ω ^ ((k + 1 : ℕ) : O) * (n : O) := by
      have hpos_pow : (0 : O) < ω ^ ((k + 1 : ℕ) : O) := Ordinal.opow_pos _ omega0_pos
      rw [hpow,
        show (ω : O) ^ ((k + 1 : ℕ) : O) * ω = ⨆ n : ℕ, ω ^ ((k + 1 : ℕ) : O) * (n : O) by
          calc (ω : O) ^ ((k + 1 : ℕ) : O) * ω
              = (ω : O) ^ ((k + 1 : ℕ) : O) * (⨆ n : ℕ, (n : O)) := by rw [Ordinal.iSup_natCast]
            _ = ⨆ n : ℕ, ω ^ ((k + 1 : ℕ) : O) * (n : O) :=
                (Ordinal.isNormal_mul_right hpos_pow).map_iSup Ordinal.bddAbove_of_small,
        (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
    rw [hsup]
    exact Ordinal.iSup_le fun n => (hnat n).le

/-- Every `Core` point `a` in `Ordinal.{0}` satisfies `∀ x < a, x + ω ^ ω ≤ a` unconditionally
in ZFC. -/
theorem core_add_omega_pow_omega_le {a : O} (core : Core a) :
    ∀ x < a, x + (ω : O) ^ (ω : O) ≤ a := by
  intro x hx
  have hsup : x + (ω : O) ^ (ω : O) = ⨆ k : ℕ, x + (ω : O) ^ ((k + 1 : ℕ) : O) := by
    have hω : (ω : O) ^ (ω : O) = ⨆ k : ℕ, (ω : O) ^ ((k + 1 : ℕ) : O) := by
      apply le_antisymm
      · calc (ω : O) ^ (ω : O)
            = (ω : O) ^ (⨆ n : ℕ, (n : O)) := by rw [Ordinal.iSup_natCast]
          _ = ⨆ n : ℕ, (ω : O) ^ (n : O) :=
              (Ordinal.isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small
          _ ≤ ⨆ k : ℕ, (ω : O) ^ ((k + 1 : ℕ) : O) := by
              refine Ordinal.iSup_le fun n => ?_
              exact ((Ordinal.isNormal_opow one_lt_omega0).monotone
                (show (n : O) ≤ ((n + 1 : ℕ) : O) by norm_cast; omega)).trans
                (Ordinal.le_iSup (fun k : ℕ => (ω : O) ^ ((k + 1 : ℕ) : O)) n)
      · exact Ordinal.iSup_le fun k =>
          (Ordinal.isNormal_opow one_lt_omega0).monotone (Ordinal.natCast_lt_omega0 (k + 1)).le
    rw [hω, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
  rw [hsup]
  refine Ordinal.iSup_le fun k => ?_
  have hlt : a < a + ((k + 1 : ℕ) : O) :=
    lt_add_of_pos_right a (by norm_cast; omega)
  exact reach_add_nat_add_omega_pow_le k (core _ hlt) x hx

/-- Every `Core` point `a` in `Ordinal.{0}` satisfies `ω ^ ω ≤ a` unconditionally in ZFC. -/
theorem core_omega_pow_omega_le {a : O} (core : Core a) : (ω : O) ^ (ω : O) ≤ a := by
  have h0 : (0 : O) < a := by
    obtain ⟨f, _, _, bound, _⟩ := core.reflect {0}
    exact (zero_le : (0 : O) ≤ f 0).trans_lt (bound 0 (by simp))
  simpa using core_add_omega_pow_omega_le core 0 h0

/-- Every `Core` point `a` in `Ordinal.{0}` is divisible by `ω ^ ω` unconditionally in ZFC. -/
theorem core_mod_omega_pow_omega {a : O} (core : Core a) : a % ((ω : O) ^ (ω : O)) = 0 := by
  have hpos : (0 : O) < (ω : O) ^ (ω : O) := Ordinal.opow_pos _ omega0_pos
  by_contra hne
  have hmod_pos : 0 < a % ((ω : O) ^ (ω : O)) := pos_iff_ne_zero.mpr hne
  have hdiv_lt : (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O))) < a := by
    have h := Ordinal.div_add_mod a ((ω : O) ^ (ω : O))
    calc (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O)))
        < (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O))) + a % ((ω : O) ^ (ω : O)) :=
          lt_add_of_pos_right _ hmod_pos
      _ = a := h
  have hle : (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O))) + (ω : O) ^ (ω : O) ≤ a :=
    core_add_omega_pow_omega_le core _ hdiv_lt
  have hlt_mod : a % ((ω : O) ^ (ω : O)) < (ω : O) ^ (ω : O) := Ordinal.mod_lt a hpos.ne'
  have hlt : a < (ω : O) ^ (ω : O) * (a / ((ω : O) ^ (ω : O))) + (ω : O) ^ (ω : O) := by
    conv_lhs => rw [← Ordinal.div_add_mod a ((ω : O) ^ (ω : O))]
    exact add_lt_add_right hlt_mod _
  exact (hlt.trans_le hle).false

/-- **Unconditional ZFC lower bound and divisibility on `C_E`:**
`ω ^ ω ≤ C_E` and `C_E % (ω ^ ω) = 0`. -/
theorem least_core_omega_pow_omega_le :
    (ω : O) ^ (ω : O) ≤ coreLimit ordinal_omegaRegular ∧
    coreLimit ordinal_omegaRegular % ((ω : O) ^ (ω : O)) = 0 :=
  ⟨core_omega_pow_omega_le (coreLimit_isCore ordinal_omegaRegular),
   core_mod_omega_pow_omega (coreLimit_isCore ordinal_omegaRegular)⟩

end CoreOmegaPowOmega

/-! ### 2. Transfer-free `U3` patterns are `Valid` and `Clean` (realizing `< φ(2, 0)` in ZFC) -/

section CleanTransferFree

/-- A `U3` term with no transfer rows (`.tr`). -/
inductive NoTr : U3 → Prop
  | nil : NoTr .nil
  | child {i k : U3} : NoTr i → NoTr k → NoTr (.child i k)
  | unit {i l : U3} : NoTr i → NoTr l → NoTr (.unit i l)

theorem nice_nodeRow_zero (j : ℕ) : Nice (nodeRow 0 j) :=
  .inl ⟨j, j + 1, rfl⟩

theorem nice_nodeRow_pos {a : ℕ} (ha : 3 ≤ a) (j : ℕ) : Nice (nodeRow a j) := by
  have ha0 : a ≠ 0 := by omega
  simp only [nodeRow, if_neg ha0]
  exact .inr (.inl ⟨a, j, j + 1, ha, rfl⟩)

theorem nice_unitRow {u a j : ℕ} (hu : 3 ≤ u) : Nice ([u, a, j, j + 1], 1) :=
  .inr (.inr ⟨by simpa [hd] using hu, by simp [suitable]⟩)

theorem clean_base : Clean base := by
  intro r hr big
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · simp [fromEnd] at big
  · simp [fromEnd] at big

/-- Every row emitted by `enc3 x a u v i` for a transfer-free `x` is `Nice` whenever
`3 ≤ a`, `3 ≤ u`, and `3 ≤ i`. -/
theorem nice_enc3_of_noTr {x : U3} (hx : NoTr x) :
    ∀ {a u v i : ℕ}, 3 ≤ a → 3 ≤ u → 3 ≤ i → ∀ r ∈ enc3 x a u v i, Nice r := by
  induction hx with
  | nil =>
    intro _ _ _ _ _ _ _ r hr
    simp [enc3] at hr
  | @child init k _ _ ihI ihK =>
    intro a u v i ha hu hi r hr
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with h1 | rfl | h2
    · exact ihI ha hu hi r h1
    · exact nice_nodeRow_pos ha _
    · exact ihK (by omega) ha (by omega) r h2
  | @unit init l _ _ ihI ihL =>
    intro a u v i ha hu hi r hr
    simp only [enc3, List.mem_append, List.mem_cons] at hr
    rcases hr with h1 | rfl | h2
    · exact ihI ha hu hi r h1
    · exact nice_unitRow hu
    · exact ihL (by omega) hu (by omega) r h2

/-- Every row emitted by `enc3 x a 0 0 i` for a transfer-free `Mid` term `x` is `Nice`
whenever `3 ≤ a` and `3 ≤ i`. -/
theorem nice_enc3_mid_of_noTr {x : U3} (hm : Mid x) (hx : NoTr x) :
    ∀ {a i : ℕ}, 3 ≤ a → 3 ≤ i → ∀ r ∈ enc3 x a 0 0 i, Nice r := by
  induction hm with
  | nil =>
    intro _ _ _ _ r hr
    simp [enc3] at hr
  | @child init k _ _ ihI =>
    cases hx with
    | child hI hK =>
      intro a i ha hi r hr
      simp only [enc3, List.mem_append, List.mem_cons] at hr
      rcases hr with h1 | rfl | h2
      · exact ihI hI ha hi r h1
      · exact nice_nodeRow_pos ha _
      · exact nice_enc3_of_noTr hK (by omega) ha (by omega) r h2

/-- Every row emitted by `enc3 x 0 0 0 i` for a transfer-free `Top` term `x` is `Nice`
whenever `3 ≤ i`. -/
theorem nice_enc3_top_of_noTr {x : U3} (ht : Top x) (hx : NoTr x) :
    ∀ {i : ℕ}, 3 ≤ i → ∀ r ∈ enc3 x 0 0 0 i, Nice r := by
  induction ht with
  | nil =>
    intro _ _ r hr
    simp [enc3] at hr
  | @child init k _ hk ihI =>
    cases hx with
    | child hI hK =>
      intro i hi r hr
      simp only [enc3, List.mem_append, List.mem_cons] at hr
      rcases hr with h1 | rfl | h2
      · exact ihI hI hi r h1
      · exact nice_nodeRow_zero _
      · exact nice_enc3_mid_of_noTr hk hK (by omega) (by omega) r h2

/-- **Every transfer-free whole-pattern term `x : U3` gives a `Clean` Qi pattern `pat3 x`.** -/
theorem clean_pat3_of_noTr {x : U3} (ht : Top x) (hx : NoTr x) : Clean (pat3 x) :=
  clean_app clean_base (nice_enc3_top_of_noTr ht hx le_rfl)

/-- Qi's `p_ep = pat3 (theta 0)` (exact rank `ε₀`) is `Valid` and `Clean`. -/
theorem pEp_valid_clean_rank :
    Valid (pat3 (theta 0)) ∧ Clean (pat3 (theta 0)) ∧
      HasRankRaw (pat3 (theta 0)) (veblen 1 0) := by
  have hno : NoTr (theta 0) :=
    NoTr.child NoTr.nil (NoTr.child NoTr.nil (NoTr.unit NoTr.nil (NoTr.child NoTr.nil NoTr.nil)))
  refine ⟨valid_pat3 (top_theta 0), clean_pat3_of_noTr (top_theta 0) hno, ?_⟩
  simpa using raw_rank_theta 0

/-- Over `0` transfer markers (`trs 0 = .nil`), every hierarchy index `0 < d < α` is realized
by a transfer-free limit forest `F` with `OkF F ∧ NoTr F`. -/
theorem noTr_forest_of_index {α : Ordinal.{0}}
    (ih : ∀ e, e < α → ∃ κ : U3, Ok κ ∧ NoTr κ ∧ t3 κ = e) :
    ∀ d : Ordinal.{0}, 0 < d → d < α → ∃ F : U3, OkF F ∧ NoTr F ∧ op3 F = Hier (D 0) d := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ihd =>
    intro hpos hd
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp d hpos
    have hc : c < α := by
      have h1 : ω ^ c ≤ d := by rw [e]; exact le_add_self
      exact lt_of_le_of_lt ((right_le_opow c one_lt_omega0).trans h1) hd
    obtain ⟨κ, hκ, hnoκ, tκ⟩ := ih c hc
    rcases eq_or_ne ζ 0 with h0 | h0
    · refine ⟨.child .nil κ, OkF.root (okF_trs 0) hκ, NoTr.child NoTr.nil hnoκ, ?_⟩
      change Hier (op3 (trs 0)) (ω ^ t3 κ) = Hier (D 0) d
      rw [op3_trs, tκ, e, h0, zero_add]
    · obtain ⟨F, hF, hnoF, oF⟩ := ihd ζ hζ (pos_iff_ne_zero.2 h0) (hζ.trans hd)
      refine ⟨.child F κ, OkF.root hF hκ, NoTr.child hnoF hnoκ, ?_⟩
      rw [op3_child, oF, tκ, e]
      funext x
      exact Hier_add (lt_D 0) ζ (ω ^ c) x

/-- Every ordinal `< φ(2, 0) = veblen 2 0` is the value of a transfer-free `Ok` term. -/
theorem noTr_t3_surjective :
    ∀ α : Ordinal.{0}, α < veblen 2 0 → ∃ x : U3, Ok x ∧ NoTr x ∧ t3 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨.nil, Ok.nil, NoTr.nil, h0.symm ▸ rfl⟩
    have hpos : 0 < α := pos_iff_ne_zero.2 h0
    by_cases hfix : ω ^ α = α
    · obtain ⟨o, γ, hv, hγ⟩ : ∃ o γ, veblen o γ = α ∧ γ < α :=
        ⟨invVeblen₁ α, invVeblen₂ α,
          by have := veblen_invVeblen₁_invVeblen₂ α; rwa [hfix] at this,
          by have := invVeblen₂_lt α; rwa [hfix] at this⟩
      have ho0 : o ≠ 0 := by
        rintro rfl
        rw [veblen_zero_apply] at hv
        have h2 := (opow_lt_opow_iff_right one_lt_omega0).2 hγ
        rw [hv, hfix] at h2
        exact lt_irrefl _ h2
      have ho2 : o < 2 := by
        by_contra hcon
        have hle : (2 : Ordinal.{0}) ≤ o := not_lt.1 hcon
        have h1 : veblen 2 0 ≤ veblen o γ :=
          (veblen_zero_le_veblen_zero.2 hle).trans (veblen_le_veblen_iff_right.2 zero_le)
        rw [hv] at h1
        exact absurd hα (not_lt.2 h1)
      have ho1 : o = 1 := by
        have h1le : (1 : Ordinal.{0}) ≤ o := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 ho0)
        have hle1 : o ≤ 1 := by
          have : o < Order.succ (1 : Ordinal.{0}) := by simpa using ho2
          exact Order.le_of_lt_succ this
        exact le_antisymm hle1 h1le
      subst ho1
      have hprin : IsPrincipal (· + ·) α := by
        rw [← hfix]; exact isPrincipal_add_omega0_opow α
      have h1α : (1 : Ordinal.{0}) < α := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 hpos
        rwa [opow_zero, hfix] at this
      rcases eq_or_ne γ 0 with g0 | g0
      · subst g0
        refine ⟨unitK 0, Ok.unit Ok.nil (OkF.root (okF_trs 0) Ok.nil),
          NoTr.unit NoTr.nil (NoTr.child NoTr.nil NoTr.nil), ?_⟩
        have ht : t3 (unitK 0) = veblen 1 0 := by simpa using t3_unitK 0
        exact ht.trans hv
      · obtain ⟨β, c, e, hβ⟩ := right_decomp γ (pos_iff_ne_zero.2 g0)
        have hx0 : veblen 1 β < α := by
          rw [← hv]; exact veblen_lt_veblen_iff_right.2 hβ
        obtain ⟨i, hi, hnoi, ti⟩ := ih _ hx0 (hx0.trans hα)
        have hc : c < α := by
          have h1 : ω ^ c ≤ γ := by rw [e]; exact le_add_self
          exact lt_of_le_of_lt ((right_le_opow c one_lt_omega0).trans h1) hγ
        have hd : 1 + c < α := hprin h1α hc
        obtain ⟨F, hF, hnoF, oF⟩ := noTr_forest_of_index
          (fun e' he' => ih e' he' (he'.trans hα))
          (1 + c) (lt_of_lt_of_le zero_lt_one le_self_add) hd
        refine ⟨.unit i F, Ok.unit hi hF, NoTr.unit hnoi hnoF, ?_⟩
        have e2 : Hier (D 0) (1 + c) (veblen 1 β) = Hier (S 0) c (veblen 1 β) :=
          (Hier_add (lt_D 0) 1 c _).symm
        rw [t3_unit, oF, ti, e2, ← hv, e]
        simpa using Hier_closed (S 0) (isNormal_veblen _) (S_veblen (S_isLeast 0)) c β
    · obtain ⟨ζ, c, e, hζ⟩ := right_decomp α hpos
      have hc : c < α := by
        have h1 : ω ^ c ≤ α := by rw [e]; exact le_add_self
        have h2 : c ≤ α := (right_le_opow c one_lt_omega0).trans h1
        rcases h2.lt_or_eq with h | h
        · exact h
        · rw [h] at h1
          exact absurd (le_antisymm h1 (right_le_opow α one_lt_omega0)) hfix
      obtain ⟨i, hi, hnoi, ti⟩ := ih ζ hζ (hζ.trans hα)
      obtain ⟨k, hk, hnok, tk⟩ := ih c hc (hc.trans hα)
      refine ⟨.child i k, Ok.child hi hk, NoTr.child hnoi hnok, ?_⟩
      rw [t3_child, ti, tk]; exact e.symm

/-- Every ordinal `< φ(2, 0)` is the value of a transfer-free `Mid` term. -/
theorem noTr_mid_surjective :
    ∀ α : Ordinal.{0}, α < veblen 2 0 → ∃ x : U3, Mid x ∧ NoTr x ∧ t3 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨.nil, Mid.nil, NoTr.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨i, hi, hnoi, ti⟩ := ih ζ hζ (hζ.trans hα)
    obtain ⟨k, hk, hnok, tk⟩ := noTr_t3_surjective c (exp_lt_of_decomp e hα)
    refine ⟨.child i k, Mid.child hi hk, NoTr.child hnoi hnok, ?_⟩
    rw [t3_child, ti, tk]; exact e.symm

/-- **Every ordinal `< φ(2, 0) = veblen 2 0` is the value of a transfer-free `Top` term.** -/
theorem noTr_top_surjective :
    ∀ α : Ordinal.{0}, α < veblen 2 0 → ∃ x : U3, Top x ∧ NoTr x ∧ t3 x = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨.nil, Top.nil, NoTr.nil, h0.symm ▸ rfl⟩
    obtain ⟨ζ, c, e, hζ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    obtain ⟨i, hi, hnoi, ti⟩ := ih ζ hζ (hζ.trans hα)
    obtain ⟨k, hk, hnok, tk⟩ := noTr_mid_surjective c (exp_lt_of_decomp e hα)
    refine ⟨.child i k, Top.child hi hk, NoTr.child hnoi hnok, ?_⟩
    rw [t3_child, ti, tk]; exact e.symm

/-- **Unconditional ZFC `φ(2, 0)` lower bound for valid clean Qi patterns:**
every ordinal `α < φ(2, 0) = veblen 2 0` is the exact raw rank of a `Valid`, `Clean` pattern
`pat3 x`. -/
theorem phi20_realized_by_valid_clean {α : Ordinal.{0}} (hα : α < veblen 2 0) :
    ∃ P : Pat, Valid P ∧ Clean P ∧ HasRankRaw P α := by
  obtain ⟨x, hx, hno, heq⟩ := noTr_top_surjective α hα
  exact ⟨pat3 x, valid_pat3 hx, clean_pat3_of_noTr hx hno, heq ▸ raw_theorem_J3 hx⟩

end CleanTransferFree

/-! ### 3. Comparing `S_clean` (supremum of valid clean pattern ranks) with `C_E` -/

section CleanRankSupComparison

/-- The supremum `S_clean` of raw ranks of all ranked valid clean Qi patterns in `Ordinal.{0}`. -/
noncomputable def cleanRankSup : Ordinal.{0} :=
  ⨆ (p : {P : Pat // Valid P ∧ Clean P ∧ ∃ α : Ordinal.{0}, HasRankRaw P α}),
    Classical.choose p.2.2.2

theorem hasRankRaw_le_cleanRankSup {P : Pat} (v : Valid P) (cl : Clean P)
    {α : Ordinal.{0}} (hr : HasRankRaw P α) : α ≤ cleanRankSup := by
  let p : {P : Pat // Valid P ∧ Clean P ∧ ∃ α : Ordinal.{0}, HasRankRaw P α} :=
    ⟨P, v, cl, ⟨α, hr⟩⟩
  have heq : Classical.choose p.2.2.2 = α :=
    hasRankRaw_unique (Classical.choose_spec p.2.2.2) hr
  rw [← heq]
  exact Ordinal.le_iSup
    (fun q : {P : Pat // Valid P ∧ Clean P ∧ ∃ α : Ordinal.{0}, HasRankRaw P α} =>
      Classical.choose q.2.2.2) p

/-- Appending a new root `([0, 1, 2, P.length + 1, P.length + 2], 2)` to any valid clean
pattern `P` of rank `α` yields a valid clean pattern of rank `α + 1`. -/
theorem valid_clean_append_root {P : Pat} (v : Valid P) (cl : Clean P)
    {α : Ordinal.{0}} (hr : HasRankRaw P α) :
    let Q := P ++ [([0, 1, 2, P.length + 1, P.length + 2], 2)]
    Valid Q ∧ Clean Q ∧ HasRankRaw Q (α + 1) := by
  intro Q
  have hlen : 2 ≤ P.length := v.base_len
  have hrow : RowAt (P.length + 1) ([0, 1, 2, P.length + 1, P.length + 2], 2) :=
    rowAt_root (by omega)
  have hvalid : Valid Q := by
    refine ⟨v.starts.trans (List.prefix_append P _), fun i hi => ?_⟩
    simp only [Q, List.length_append, List.length_singleton] at hi
    by_cases hlt : i < P.length
    · rw [List.getElem_append_left hlt]
      exact v.rows i hlt
    · have hi' : i = P.length := by omega
      subst hi'
      simp only [Q, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      exact hrow
  have hclean : Clean Q :=
    clean_app cl (fun r hr' => by
      simp only [List.mem_singleton] at hr'
      subst hr'
      exact .inl ⟨P.length + 1, P.length + 2, rfl⟩)
  have hcase : Raw.case Q = .successor := by
    obtain ⟨T, hT⟩ := v.starts
    have hQ : Q = base ++ T ++ [nodeRow 0 (P.length + 1)] := by
      simp [Q, hT, nodeRow]
    rw [hQ, case_node]
    rfl
  have hrank : HasRankRaw Q (α + 1) := by
    refine HasRankRaw.succ hcase ?_
    simpa [Q] using hr
  exact ⟨hvalid, hclean, hrank⟩

/-- Every valid clean pattern has raw rank strictly below `cleanRankSup` (so `cleanRankSup`
is a limit ordinal in ZFC). -/
theorem hasRankRaw_lt_cleanRankSup {P : Pat} (v : Valid P) (cl : Clean P)
    {α : Ordinal.{0}} (hr : HasRankRaw P α) : α < cleanRankSup := by
  obtain ⟨v', cl', hr'⟩ := valid_clean_append_root v cl hr
  exact (lt_add_one α).trans_le (hasRankRaw_le_cleanRankSup v' cl' hr')

/-- **Unconditional ZFC lower bound on `S_clean`:** `φ(2, 0) ≤ cleanRankSup`. -/
theorem phi20_le_cleanRankSup : veblen 2 0 ≤ cleanRankSup := by
  by_contra hlt
  have h : cleanRankSup < veblen 2 0 := not_le.1 hlt
  obtain ⟨P, v, cl, hr⟩ := phi20_realized_by_valid_clean h
  exact (hasRankRaw_lt_cleanRankSup v cl hr).false

/-- **Unconditional ZFC strict lower bound:** `ε₀ < cleanRankSup`. -/
theorem eps0_lt_cleanRankSup : veblen 1 0 < cleanRankSup :=
  (veblen_zero_lt_veblen_zero.2 (by norm_num : (1 : Ordinal.{0}) < 2)).trans_le phi20_le_cleanRankSup

/-- **Under a `NormalMeasure` anywhere, `S_clean ≤ C_E`.** -/
theorem cleanRankSup_le_least_core_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) :
    cleanRankSup ≤ coreLimit ordinal_omegaRegular := by
  refine Ordinal.iSup_le fun p => ?_
  obtain ⟨α, hα, hlt⟩ := clean_rank_lt_least_core_of_normalMeasure M p.2.1 p.2.2.1
  have heq : Classical.choose p.2.2.2 = α :=
    hasRankRaw_unique (Classical.choose_spec p.2.2.2) hα
  rw [heq]
  exact hlt.le

/-- **Under a `NormalMeasure` anywhere, `φ(2, 0) ≤ C_E`.** -/
theorem phi20_le_least_core_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) :
    veblen 2 0 ≤ coreLimit ordinal_omegaRegular :=
  phi20_le_cleanRankSup.trans (cleanRankSup_le_least_core_of_normalMeasure M)

/-- **Under a `NormalMeasure` anywhere, `ε₀ < C_E` (strict).** -/
theorem eps0_lt_least_core_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) :
    veblen 1 0 < coreLimit ordinal_omegaRegular :=
  eps0_lt_cleanRankSup.trans_le (cleanRankSup_le_least_core_of_normalMeasure M)

end CleanRankSupComparison

/-! ### 4. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks at `ω`, `ω^2`, `ω^3`, and `ω^ω` below `ε₀`. -/
theorem r1check_below_eps0 :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oThree := ONote.oadd 0 3 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    let oOmegaCu := ONote.oadd oThree 1 0
    let oOmegaOmega := ONote.oadd oOmega 1 0
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaCu = .oadd oThree 1 oThree ∧
    endpoint oOmegaOmega = .oadd oOmega 1 (.oadd oOne 1 oOne) ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oThree, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩ ⟨.oadd oOmega 1 (.oadd oOne 1 oOne), by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmega, by decide⟩ ⟨.oadd oOmega 1 (.oadd oOne 1 oTwo), by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsCleanRankCalibration

#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.reach_down_right
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.reach_add_one_add_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.reach_add_nat_add_omega_pow_le
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.core_add_omega_pow_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.core_omega_pow_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.core_mod_omega_pow_omega
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.least_core_omega_pow_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.clean_pat3_of_noTr
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.pEp_valid_clean_rank
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.noTr_top_surjective
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.phi20_realized_by_valid_clean
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.hasRankRaw_lt_cleanRankSup
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.phi20_le_cleanRankSup
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.eps0_lt_cleanRankSup
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.cleanRankSup_le_least_core_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.phi20_le_least_core_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.eps0_lt_least_core_of_normalMeasure
#print axioms LogicUnity.CrossRepo.JointPinsCleanRankCalibration.r1check_below_eps0
