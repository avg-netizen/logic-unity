import LogicUnity.TrackA.TowerE
import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.GeminiRankWidthThreshold
import LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
import LogicUnity.CrossRepo.RankWidthArrowBound

/-!
# RANK (W): Unconditional Forest Right-Action and `ε₀`-Divisibility on `allNarrowSup n` / `allRankSup`, and General Width-5 `KeepsFive`/`Scales` Closure Laws

Target: `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 (RANK `(W)`, components 4, 6, 8).

This module establishes two general closure and dichotomy results without any display, measure,
or large-cardinal assumption:

1. **Unconditional closure on all valid (possibly unstable) width-bounded tapes (`allNarrowSup n`)
   and `allRankSup`**:
   * Exact width-4 calibration: `allNarrowRanks 4 = {0}` and `∀ n ≤ 4, allNarrowSup n = 0`.
   * Width `n ≥ 5`: appending `nodeRow 0 (U.length + 1)` requires no `Stable U`, giving
     `α ∈ allNarrowRanks n → α + 1 ∈ allNarrowRanks n`, `α + ω ≤ allNarrowSup n`,
     `Order.IsSuccLimit (allNarrowSup n)`, and `allNarrowSup n % ω = 0` (`n ≥ 5`), plus
     `Order.IsSuccLimit allRankSup` and `allRankSup % ω = 0`.
   * Width `n ≥ 6`: because forest patterns `enc x 0 (U.length + 1)` use only `.successor` and
     `.limit` transitions (never invoking `M` / `fullcomp`), appending `enc x 0 (U.length + 1)`
     to *any* valid (possibly unstable) tape `U` of rank `α` preserves `Valid`, keeps row width
     `≤ max (maxWidth U) 6`, and yields exact rank `α + x.o`. Via `iSup_PhiW`, this gives
     unconditionally for all `n ≥ 6`:
     - `∀ α < allNarrowSup n, α + ε₀ ≤ allNarrowSup n`, hence `allNarrowSup n % ε₀ = 0`;
     - `∀ α < allRankSup, α + ε₀ ≤ allRankSup`, hence `allRankSup % ε₀ = 0`;
     - if `narrowSup n < allNarrowSup n`, then `narrowSup n + ε₀ ≤ allNarrowSup n`;
     - if `allNarrowSup n < allRankSup`, then `allNarrowSup n + ε₀ ≤ allRankSup`.

2. **General width-5 `KeepsFive`/`Scales` right-action and dichotomies past `coreBound`**:
   * Defining `stemNarrowRanks 5` and `stemNarrowSup 5` for `stem`-prefixed valid stable width-5
     tapes, we have unconditionally `coreBound ≤ nativeStartSup ≤ stemNarrowSup 5 ≤ narrowSup 5`.
   * Any `KeepsFive S` with `Scales S g` (in particular `tower k` with `value k = ε₀ ↑↑ (k + 1)`)
     extends *every* `Small (stem ++ Q)` of rank `a` to a `Small` width-5 tape whose rank (when it
     exists) is at least `a + g`.
   * This yields unconditional dichotomies strictly upgrading A-R2403 (`RankWidthArrowBound.five_or_unranked`):
     - for every `k ≥ 2`, either `startRank k + ε₁ ≤ stemNarrowSup 5 ≤ narrowSup 5` (hence
       `coreBound + ε₁ ≤ narrowSup 5`), or an explicit valid stable width-5 extension of
       `Stages.startTape k` is unranked;
     - either `stemNarrowSup 5 % ε₁ = 0` (closed under `+ ε₁`, with `coreBound + ε₁ ≤ narrowSup 5`),
       or `¬ RankedFive` (an explicit valid stable width-5 tape is unranked).
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo
open RawBLPWellFormed RawStableFrontier RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Product BOPath.Interval BOPath.Projection
open RoadRankB RoadRankC RankWidth RankLinked ClaudeRank2Sum
open GeminiRankWidthW GeminiRankWidthThreshold GeminiRankWidthFiveCompression
open Alexander313.Carlson (coreBound)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private noncomputable abbrev R_all : O := JointPinsFullDemandReduction.allRankSup

/-! ### 0. Elementary ordinal divisibility helper -/

/-- If `α` is closed under right-addition by `β > 0` from below, then `β` left-divides `α`. -/
theorem mod_eq_zero_of_forall_add_le {α β : O} (hβ : 0 < β)
    (h : ∀ γ < α, γ + β ≤ α) : α % β = 0 := by
  by_contra hne
  have hpos : 0 < α % β := pos_iff_ne_zero.mpr hne
  have hdm : β * (α / β) + α % β = α := Ordinal.div_add_mod α β
  have hlt : β * (α / β) < α := by
    calc β * (α / β) = β * (α / β) + 0 := (add_zero _).symm
      _ < β * (α / β) + α % β := (Ordinal.isNormal_add_right _).strictMono hpos
      _ = α := hdm
  have hle : β * (α / β) + β ≤ β * (α / β) + α % β := by
    rw [hdm]
    exact h _ hlt
  have hmod : β ≤ α % β := by
    by_contra! hlt'
    exact not_lt_of_ge hle ((Ordinal.isNormal_add_right _).strictMono hlt')
  exact not_lt_of_ge hmod (Ordinal.mod_lt α hβ.ne')

theorem mul_div_eq_of_forall_add_le {α β : O} (hβ : 0 < β)
    (h : ∀ γ < α, γ + β ≤ α) : β * (α / β) = α := by
  have hdm := Ordinal.div_add_mod α β
  rw [mod_eq_zero_of_forall_add_le hβ h, add_zero] at hdm
  exact hdm

/-! ### 1. Exact width-4 calibration and width-`≥ 5` successor / `+ ω` closure on `allNarrowSup` -/

theorem allNarrowRanks_four_eq : allNarrowRanks 4 = {0} := by
  ext α
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, _, hw, hr⟩
    exact rank_zero_of_width_four hw hr
  · rintro rfl
    exact ⟨base, base_valid, base_width_four, base_rank_zero⟩

/-- Exact unconditional calibration of `allNarrowSup n` for `n ≤ 4`. -/
theorem allNarrowSup_eq_zero {n : ℕ} (hn : n ≤ 4) : allNarrowSup n = 0 := by
  unfold allNarrowSup
  rcases Nat.lt_or_eq_of_le hn with hlt | rfl
  · rw [allNarrowRanks_lt_four_empty hlt]
    exact csSup_empty
  · rw [allNarrowRanks_four_eq]
    exact csSup_singleton 0

private theorem nodeRow_valid_snoc {U : Pat} {p : ℕ} (v : Valid U)
    (hp : p = 0 ∨ (3 ≤ p ∧ p ≤ U.length)) :
    Valid (U ++ [nodeRow p (U.length + 1)]) := by
  have hlen : 2 ≤ U.length := v.base_len
  apply valid_snoc v
  rcases hp with rfl | ⟨h3, hle⟩
  · refine ⟨?_, by simp [nodeRow], by simp [nodeRow, fromEnd], by simp [nodeRow, fromEnd],
      by simp [nodeRow, StepAllowed]⟩
    simp [nodeRow, RawOrderedCopy.Increasing]; omega
  · have hne : p ≠ 0 := by omega
    refine ⟨?_, by simp [nodeRow, hne], by simp [nodeRow, hne, fromEnd],
      by simp [nodeRow, hne, fromEnd], by simp [nodeRow, hne, StepAllowed]⟩
    simp [nodeRow, hne, RawOrderedCopy.Increasing]; omega

/-- Appending `nodeRow 0 (U.length + 1)` to *any* valid (possibly unstable) tape `U`
preserves validity, stays within width `max (maxWidth U) 5`, and adds `1` to the rank. -/
theorem valid_append_succ_rank {U : Pat} {α : O} (v : Valid U) (rU : HasRankRaw U α) :
    Valid (U ++ [nodeRow 0 (U.length + 1)]) ∧
    HasRankRaw (U ++ [nodeRow 0 (U.length + 1)]) (α + 1) := by
  refine ⟨nodeRow_valid_snoc v (Or.inl rfl), ?_⟩
  obtain ⟨R, hR⟩ := v.starts
  have hcase : Raw.case (U ++ [nodeRow 0 (U.length + 1)]) = .successor := by
    rw [← hR, case_node]; rfl
  refine HasRankRaw.succ hcase ?_
  rw [List.dropLast_concat]
  exact rU

theorem allNarrowRanks_succ_closed {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ allNarrowRanks n) :
    α + 1 ∈ allNarrowRanks n := by
  rcases hα with ⟨U, v, hw, rU⟩
  obtain ⟨v', r'⟩ := valid_append_succ_rank v rU
  refine ⟨U ++ [nodeRow 0 (U.length + 1)], v', ?_, r'⟩
  intro r hr
  rcases List.mem_append.mp hr with hU | h1
  · exact hw r hU
  · obtain rfl := List.mem_singleton.mp h1
    simp [nodeRow]; omega

theorem allNarrowRanks_add_nat {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ allNarrowRanks n) (m : ℕ) :
    α + (m : O) ∈ allNarrowRanks n := by
  induction m with
  | zero => simpa using hα
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact allNarrowRanks_succ_closed hn ih

theorem allNarrowRanks_lt_allNarrowSup {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ allNarrowRanks n) :
    α < allNarrowSup n :=
  (lt_add_one α).trans_le (le_csSup ⟨_, allNarrow_upper n⟩ (allNarrowRanks_succ_closed hn hα))

theorem allNarrowRanks_add_omega_le {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ allNarrowRanks n) :
    α + ω ≤ allNarrowSup n := by
  have heq : α + ω = ⨆ m : ℕ, α + (m : O) := by
    rw [← Ordinal.iSup_natCast]
    exact (Ordinal.isNormal_add_right α).map_iSup bddAbove_of_small
  rw [heq]
  exact Ordinal.iSup_le fun m =>
    le_csSup ⟨_, allNarrow_upper n⟩ (allNarrowRanks_add_nat hn hα m)

theorem lt_allNarrowSup_add_omega_le {n : ℕ} (hn : 5 ≤ n) {γ : O} (hγ : γ < allNarrowSup n) :
    γ + ω ≤ allNarrowSup n := by
  obtain ⟨α, hα, hlt⟩ := exists_lt_of_lt_csSup' hγ
  exact (add_le_add hlt.le le_rfl).trans (allNarrowRanks_add_omega_le hn hα)

/-- Unconditionally for every `n ≥ 5`, `ω` left-divides `allNarrowSup n`. -/
theorem allNarrowSup_mod_omega {n : ℕ} (hn : 5 ≤ n) : allNarrowSup n % ω = 0 :=
  mod_eq_zero_of_forall_add_le Ordinal.omega0_pos (fun _ hγ => lt_allNarrowSup_add_omega_le hn hγ)

theorem allNarrowSup_isSuccLimit {n : ℕ} (hn : 5 ≤ n) : Order.IsSuccLimit (allNarrowSup n) := by
  have hpos : 0 < allNarrowSup n :=
    ((Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0)).trans_le width_five_lower).trans_le
      ((narrowSup_mono hn).trans (narrowSup_le_allNarrowSup n))
  refine ⟨not_isMin_iff.mpr ⟨0, hpos⟩, fun γ hγ => ?_⟩
  have hlt : γ < allNarrowSup n := hγ.lt
  have hle : γ + ω ≤ allNarrowSup n := lt_allNarrowSup_add_omega_le hn hlt
  have h1 : γ + 1 < γ + ω := (Ordinal.isNormal_add_right γ).strictMono one_lt_omega0
  exact hγ.2 (lt_add_one γ) (h1.trans_le hle)

/-- Unconditionally, `ω` left-divides `allRankSup`. -/
theorem allRankSup_mod_omega : R_all % ω = 0 := by
  apply mod_eq_zero_of_forall_add_le Ordinal.omega0_pos
  intro γ hγ
  change γ < JointPinsFullDemandReduction.allRankSup at hγ
  rw [allRankSup_eq_iSup_allNarrowSup] at hγ
  obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff (f := allNarrowSup)).mp hγ
  let k := max n 5
  have hlt : γ < allNarrowSup k := hn.trans_le (allNarrowSup_mono (le_max_left _ _))
  exact (lt_allNarrowSup_add_omega_le (le_max_right _ _) hlt).trans (allNarrowSup_le_allRankSup k)

/-! ### 2. Unconditional forest right-action and `ε₀`-divisibility on `allNarrowSup n` (`n ≥ 6`) and `allRankSup` -/

/-- Appending an encoded forest `enc x p (U.length + 1)` to any valid (possibly unstable) tape `U`
preserves `Valid`. -/
theorem valid_append_enc :
    ∀ (x : TrackA.F) (p : ℕ) (U : Pat), Valid U → (p = 0 ∨ (3 ≤ p ∧ p ≤ U.length)) →
      Valid (U ++ enc x p (U.length + 1))
  | .nil, _, _, v, _ => by simpa [enc] using v
  | .snoc init kids, p, U, v, hp => by
    have hlen : 2 ≤ U.length := v.base_len
    have v1 : Valid (U ++ enc init p (U.length + 1)) := valid_append_enc init p U v hp
    have hl1 : (U ++ enc init p (U.length + 1)).length = U.length + size init := by
      rw [List.length_append, length_enc]
    have hp1 : p = 0 ∨ (3 ≤ p ∧ p ≤ (U ++ enc init p (U.length + 1)).length) := by
      rcases hp with rfl | ⟨h3, hle⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, by omega⟩
    have v2 : Valid ((U ++ enc init p (U.length + 1)) ++
        [nodeRow p (U.length + 1 + size init)]) := by
      have := nodeRow_valid_snoc v1 hp1
      rwa [hl1, show U.length + size init + 1 = U.length + 1 + size init by omega] at this
    have hl2 : ((U ++ enc init p (U.length + 1)) ++
        [nodeRow p (U.length + 1 + size init)]).length = U.length + 1 + size init := by
      rw [List.length_append, List.length_singleton, hl1]; omega
    have v3 := valid_append_enc kids (U.length + 1 + size init)
      ((U ++ enc init p (U.length + 1)) ++ [nodeRow p (U.length + 1 + size init)])
      v2 (Or.inr ⟨by omega, by omega⟩)
    rw [hl2] at v3
    simpa only [enc, List.append_assoc, List.singleton_append] using v3

/-- Every row of `enc x p i` has length at most `6`. -/
theorem width_enc : ∀ (x : TrackA.F) (p i : ℕ) (r : Row × ℕ), r ∈ enc x p i → r.1.length ≤ 6
  | .nil, _, _, _, hr => by simp [enc] at hr
  | .snoc init kids, p, i, r, hr => by
    simp only [enc, List.mem_append, List.mem_cons] at hr
    rcases hr with h | rfl | h
    · exact width_enc init p i r h
    · unfold nodeRow; split_ifs <;> simp
    · exact width_enc kids _ _ r h

/-- **Unconditional forest right-action on arbitrary valid (possibly unstable) tapes:**
appending `enc x 0 (U.length + 1)` to any valid tape `U` of rank `α` yields a valid tape
of exact rank `α + β` whenever `TrackA.HasRank x β`. No `Stable U` hypothesis is used. -/
theorem hasRankRaw_append_enc {U : Pat} {α : O} (v : Valid U) (rU : HasRankRaw U α)
    {x : TrackA.F} {β : O} (hx : TrackA.HasRank x β) :
    HasRankRaw (U ++ enc x 0 (U.length + 1)) (α + β) := by
  have hlen : 2 ≤ U.length := v.base_len
  obtain ⟨R, rfl⟩ := v.starts
  induction hx with
  | nil =>
    simpa [enc] using rU
  | @succ i β _ ih =>
    have hsplit : (base ++ R) ++ enc (.snoc i .nil) 0 ((base ++ R).length + 1) =
        ((base ++ R) ++ enc i 0 ((base ++ R).length + 1)) ++
          [nodeRow 0 ((base ++ R).length + 1 + size i)] := by
      simp [enc, List.append_assoc]
    have hcase : Raw.case ((base ++ R) ++ enc (.snoc i .nil) 0 ((base ++ R).length + 1)) =
        .successor := by
      rw [hsplit, List.append_assoc base R, case_node]; rfl
    rw [← add_assoc]
    refine HasRankRaw.succ hcase ?_
    rw [hsplit, List.dropLast_concat]
    exact ih
  | @lim i c hc f _ ih =>
    obtain ⟨X, q, j, hq, henc⟩ :=
      enc_last c hc ((base ++ R).length + 1 + size i) ((base ++ R).length + 1 + size i + 1)
        (by omega) (by omega)
    have hcase : Raw.case ((base ++ R) ++ enc (.snoc i c) 0 ((base ++ R).length + 1)) = .limit := by
      have he : (base ++ R) ++ enc (.snoc i c) 0 ((base ++ R).length + 1) =
          base ++ (R ++ enc i 0 ((base ++ R).length + 1) ++
            nodeRow 0 ((base ++ R).length + 1 + size i) :: X) ++ [nodeRow q j] := by
        rw [enc, henc]; simp [List.append_assoc]
      rw [he, case_node, if_neg (by omega)]
    have hE (m : ℕ) :
        E ((base ++ R) ++ enc (.snoc i c) 0 ((base ++ R).length + 1)) (m + 1) =
          some ((base ++ R) ++ enc (TrackA.F.E (m + 1) (.snoc i c)) 0 ((base ++ R).length + 1)) :=
      E_enc (m + 1) c hc i 0 ((base ++ R).length + 1) (base ++ R) rfl (by omega) (by omega)
    have hsup : α + ⨆ m : ℕ, f m = ⨆ m : ℕ, (α + f m) :=
      (Ordinal.isNormal_add_right α).map_iSup bddAbove_of_small
    rw [hsup]
    exact HasRankRaw.lim (fun m => α + f m)
      (fun m => (base ++ R) ++ enc (TrackA.F.E (m + 1) (.snoc i c)) 0 ((base ++ R).length + 1))
      hcase hE ih

/-- For any valid (possibly unstable) tape `U` of rank `α` and any forest `x : TrackA.F`,
`U ++ enc x 0 (U.length + 1)` is valid and has exact rank `α + x.o`. -/
theorem hasRankRaw_append_forest {U : Pat} {α : O} (v : Valid U) (rU : HasRankRaw U α)
    (x : TrackA.F) :
    Valid (U ++ enc x 0 (U.length + 1)) ∧
    HasRankRaw (U ++ enc x 0 (U.length + 1)) (α + x.o) :=
  ⟨valid_append_enc x 0 U v (Or.inl rfl), hasRankRaw_append_enc v rU (TrackA.theorem_O x)⟩

/-- For every `n ≥ 6`, `allNarrowRanks n` is closed under right-addition by `x.o` for all
forests `x : TrackA.F`. -/
theorem allNarrowRanks_add_forest {n : ℕ} (hn : 6 ≤ n) {α : O} (hα : α ∈ allNarrowRanks n)
    (x : TrackA.F) : α + x.o ∈ allNarrowRanks n := by
  rcases hα with ⟨U, v, hw, rU⟩
  obtain ⟨v', r'⟩ := hasRankRaw_append_forest v rU x
  refine ⟨U ++ enc x 0 (U.length + 1), v', ?_, r'⟩
  intro r hr
  rcases List.mem_append.mp hr with hU | hx
  · exact hw r hU
  · exact (width_enc x 0 (U.length + 1) r hx).trans hn

/-- For every `n ≥ 6` and every `α ∈ allNarrowRanks n`, `α + ε₀ ≤ allNarrowSup n`. -/
theorem allNarrowRanks_add_eps0_le {n : ℕ} (hn : 6 ≤ n) {α : O} (hα : α ∈ allNarrowRanks n) :
    α + ε₀ ≤ allNarrowSup n := by
  have heq : α + ε₀ = ⨆ j : ℕ, α + (PhiW j).o := by
    rw [← iSup_PhiW]
    exact (Ordinal.isNormal_add_right α).map_iSup bddAbove_of_small
  rw [heq]
  exact Ordinal.iSup_le fun j =>
    le_csSup ⟨_, allNarrow_upper n⟩ (allNarrowRanks_add_forest hn hα (PhiW j))

/-- For every `n ≥ 6` and every `γ < allNarrowSup n`, `γ + ε₀ ≤ allNarrowSup n`. -/
theorem lt_allNarrowSup_add_eps0_le {n : ℕ} (hn : 6 ≤ n) {γ : O} (hγ : γ < allNarrowSup n) :
    γ + ε₀ ≤ allNarrowSup n := by
  obtain ⟨α, hα, hlt⟩ := exists_lt_of_lt_csSup' hγ
  exact (add_le_add hlt.le le_rfl).trans (allNarrowRanks_add_eps0_le hn hα)

/-- **Unconditional `ε₀`-divisibility of `allNarrowSup n` (`n ≥ 6`)** (no `Stable`, no `LinkedRanked`). -/
theorem allNarrowSup_mod_eps0 {n : ℕ} (hn : 6 ≤ n) : allNarrowSup n % ε₀ = 0 :=
  mod_eq_zero_of_forall_add_le
    (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0))
    (fun _ hγ => lt_allNarrowSup_add_eps0_le hn hγ)

theorem allNarrowSup_eq_eps0_mul_div {n : ℕ} (hn : 6 ≤ n) :
    ε₀ * (allNarrowSup n / ε₀) = allNarrowSup n :=
  mul_div_eq_of_forall_add_le
    (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0))
    (fun _ hγ => lt_allNarrowSup_add_eps0_le hn hγ)

/-- **Unconditional `ε₀`-divisibility of `allRankSup` (`R`)** (no `Stable`, no `LinkedRanked`). -/
theorem lt_allRankSup_add_eps0_le {γ : O} (hγ : γ < R_all) : γ + ε₀ ≤ R_all := by
  change γ < JointPinsFullDemandReduction.allRankSup at hγ
  rw [allRankSup_eq_iSup_allNarrowSup] at hγ
  obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff (f := allNarrowSup)).mp hγ
  let k := max n 6
  have hlt : γ < allNarrowSup k := hn.trans_le (allNarrowSup_mono (le_max_left _ _))
  exact (lt_allNarrowSup_add_eps0_le (le_max_right _ _) hlt).trans (allNarrowSup_le_allRankSup k)

theorem allRankSup_mod_eps0 : R_all % ε₀ = 0 :=
  mod_eq_zero_of_forall_add_le
    (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0))
    (fun _ hγ => lt_allRankSup_add_eps0_le hγ)

theorem allRankSup_eq_eps0_mul_div : ε₀ * (R_all / ε₀) = R_all :=
  mul_div_eq_of_forall_add_le
    (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0))
    (fun _ hγ => lt_allRankSup_add_eps0_le hγ)

/-- Gap jump corollaries for `(W)` at width `n ≥ 6`. -/
theorem narrowSup_lt_allNarrowSup_add_eps0 {n : ℕ} (hn : 6 ≤ n)
    (h : narrowSup n < allNarrowSup n) : narrowSup n + ε₀ ≤ allNarrowSup n :=
  lt_allNarrowSup_add_eps0_le hn h

theorem allNarrowSup_lt_allRankSup_add_eps0 {n : ℕ}
    (h : allNarrowSup n < R_all) : allNarrowSup n + ε₀ ≤ R_all :=
  lt_allRankSup_add_eps0_le h

/-! ### 3. General width-5 `KeepsFive`/`Scales` right-action and dichotomies past `coreBound` -/

/-- Ranks of `stem`-prefixed valid stable width-5 tapes. -/
def stemNarrowRanks5 : Set O :=
  {a | ∃ Q, Small (stem ++ Q) ∧ HasRankRaw (stem ++ Q) a}

/-- Supremum of `stemNarrowRanks5`. -/
noncomputable def stemNarrowSup5 : O := sSup stemNarrowRanks5

theorem stemNarrowRanks5_subset_narrowRanks5 : stemNarrowRanks5 ⊆ narrowRanks 5 := by
  rintro a ⟨Q, s, r⟩
  exact ⟨stem ++ Q, s.valid, s.stable, s.width, r⟩

theorem stemNarrowSup5_le_narrowSup5 : stemNarrowSup5 ≤ narrowSup 5 :=
  csSup_le' fun _ ha => le_csSup ⟨_, narrow_upper 5⟩ (stemNarrowRanks5_subset_narrowRanks5 ha)

theorem startTape_eq_stem (k : ℕ) :
    Stages.startTape k = stem ++ Stages.pairs 2 3 4 k := by
  simp [Stages.startTape, stem, Above.leaf, List.append_assoc]

theorem startRank_mem_stemNarrowRanks5 (k : ℕ) : startRank k ∈ stemNarrowRanks5 := by
  refine ⟨Stages.pairs 2 3 4 k, ?_, ?_⟩
  · rw [← startTape_eq_stem]
    exact ⟨RawNativeFamilyBoundary.every_starter_valid k,
      RawI1NativeCoverage.native_start_stable k, startTape_width k⟩
  · rw [← startTape_eq_stem]
    exact startRank_spec k

theorem nativeStartSup_le_stemNarrowSup5 : nativeStartSup ≤ stemNarrowSup5 :=
  Ordinal.iSup_le fun k =>
    le_csSup ⟨_, fun _ ha => narrow_upper 5 (stemNarrowRanks5_subset_narrowRanks5 ha)⟩
      (startRank_mem_stemNarrowRanks5 k)

/-- Unconditional width-5 chain past `coreBound` for `stemNarrowSup5`. -/
theorem coreBound_le_stemNarrowSup5 : coreBound ≤ stemNarrowSup5 :=
  (coreBound_le_startRank (k := 2) le_rfl).trans
    ((Ordinal.le_iSup startRank 2).trans nativeStartSup_le_stemNarrowSup5)

/-- Width-5 extension of a `stem`-prefixed tape `stem ++ Q` by a `KeepsFive` template `S`. -/
def ext5 (Q : Pat) (S : ℕ → ℕ → Pat) : Pat :=
  stem ++ ((Q ++ [nodeRow 0 (Product.slot Q)]) ++
    S (Product.slot Q) (Product.slot (Q ++ [nodeRow 0 (Product.slot Q)])))

/-- **General width-5 `KeepsFive`/`Scales` right-action law:** for *every* `Small (stem ++ Q)`
of rank `a` and every `KeepsFive S` with `Scales S g`, `ext5 Q S` is `Small` (valid, stable,
width 5) and whenever `ext5 Q S` has rank `y`, `a + g ≤ y`. -/
theorem ext5_small {Q : Pat} {S : ℕ → ℕ → Pat}
    (s : Small (stem ++ Q)) (hK : KeepsFive S) : Small (ext5 Q S) := by
  have s1 : Small (stem ++ (Q ++ [nodeRow 0 (Product.slot Q)])) := by
    rw [← List.append_assoc]
    have hr := s.root (List.prefix_append stem Q)
    have hslot : (stem ++ Q).length + 1 = Product.slot Q := by
      simp [Product.slot, Product.stem_len]
    rwa [hslot] at hr
  have m1 : Marked (stem ++ (Q ++ [nodeRow 0 (Product.slot Q)])) (Product.slot Q) :=
    ⟨Q, [nodeRow 0 (Product.slot Q)], rfl, rfl, ⟨[], rfl⟩⟩
  exact hK m1 s1

theorem ext5_rank_lower {Q : Pat} {S : ℕ → ℕ → Pat} {a g y : O}
    (s : Small (stem ++ Q)) (hK : KeepsFive S) (hS : Scales S g)
    (rQ : HasRankRaw (stem ++ Q) a) (ry : HasRankRaw (ext5 Q S) y) :
    a + g ≤ y := by
  have w1 : Weight Q [nodeRow 0 (Product.slot Q)] 1 := initial_weight Q
  have w2 : Weight Q ([nodeRow 0 (Product.slot Q)] ++
      S (Product.slot Q) (Product.slot (Q ++ [nodeRow 0 (Product.slot Q)]))) (1 * g) := hS w1
  rw [one_mul] at w2
  have s2 := ext5_small s hK
  have heq : ext5 Q S = stem ++ (Q ++ ([nodeRow 0 (Product.slot Q)] ++
      S (Product.slot Q) (Product.slot (Q ++ [nodeRow 0 (Product.slot Q)])))) := by
    simp [ext5, List.append_assoc]
  rw [heq] at s2 ry
  exact w2.here (a := a) ⟨s.valid, s.stable, rQ⟩ ⟨s2.valid, s2.stable, ry⟩

/-- Instantiation with `tower k`: `ext5 Q (tower k)` is `Small` and adds at least `value k`. -/
theorem ext5_tower_small (Q : Pat) (k : ℕ) (s : Small (stem ++ Q)) :
    Small (ext5 Q (tower k)) :=
  ext5_small s (tower_keeps k)

theorem ext5_tower_lower {Q : Pat} {a y : O} (k : ℕ) (s : Small (stem ++ Q))
    (rQ : HasRankRaw (stem ++ Q) a) (ry : HasRankRaw (ext5 Q (tower k)) y) :
    a + value k ≤ y :=
  ext5_rank_lower s (tower_keeps k) (tower_arrow k 0) rQ ry

theorem stemNarrowRanks5_add_eps1_or_unranked {Q : Pat} {a : O}
    (s : Small (stem ++ Q)) (rQ : HasRankRaw (stem ++ Q) a) :
    a + (ε_ (1 : O)) ≤ stemNarrowSup5 ∨ ∃ k : ℕ, ¬ Ranked (ext5 Q (tower k)) := by
  by_cases h : ∀ k : ℕ, Ranked (ext5 Q (tower k))
  · left
    have hbd : BddAbove stemNarrowRanks5 :=
      ⟨stableSup, fun _ ha => narrow_upper 5 (stemNarrowRanks5_subset_narrowRanks5 ha)⟩
    have hval (k : ℕ) : a + value k ≤ stemNarrowSup5 := by
      obtain ⟨y, ry⟩ := h k
      have hy : y ≤ stemNarrowSup5 :=
        le_csSup hbd ⟨_, ext5_tower_small Q k s, ry⟩
      exact (ext5_tower_lower k s rQ ry).trans hy
    have heps : (ε_ (1 : O)) = ⨆ n : ℕ, Product.iter ε₀ n := by
      rw [show (1 : O) = 0 + 1 by simp, ← end_epsilon, ← end_eq]
    have hsup : a + (ε_ (1 : O)) = ⨆ n : ℕ, (a + Product.iter ε₀ n) := by
      rw [heps]
      exact (Ordinal.isNormal_add_right a).map_iSup bddAbove_of_small
    rw [hsup]
    apply Ordinal.iSup_le
    rintro (_ | k)
    · have h0 : Product.iter ε₀ 0 ≤ value 0 := by
        rw [← iter_value 0]
        exact (one_lt_omega0.trans (omega0_lt_epsilon 0)).le.trans (by simp [Product.iter])
      exact (add_le_add le_rfl h0).trans (hval 0)
    · rw [iter_value]
      exact hval k
  · right
    push Not at h
    exact h

/-- **Unconditional dichotomy past `coreBound` (strictly upgrading A-R2403):**
for every `k ≥ 2`, either `startRank k + ε₁ ≤ stemNarrowSup5 ≤ narrowSup 5`
(and hence `coreBound + ε₁ ≤ narrowSup 5`), or an explicit valid stable width-5 extension
of `Stages.startTape k` is unranked. -/
theorem startRank_add_eps1_or_unranked (k : ℕ) :
    startRank k + (ε_ (1 : O)) ≤ stemNarrowSup5 ∨
      ∃ m : ℕ, ¬ Ranked (ext5 (Stages.pairs 2 3 4 k) (tower m)) := by
  have s : Small (stem ++ Stages.pairs 2 3 4 k) := by
    rw [← startTape_eq_stem]
    exact ⟨RawNativeFamilyBoundary.every_starter_valid k,
      RawI1NativeCoverage.native_start_stable k, startTape_width k⟩
  have r : HasRankRaw (stem ++ Stages.pairs 2 3 4 k) (startRank k) := by
    rw [← startTape_eq_stem]
    exact startRank_spec k
  exact stemNarrowRanks5_add_eps1_or_unranked s r

theorem coreBound_add_eps1_or_unranked :
    coreBound + (ε_ (1 : O)) ≤ narrowSup 5 ∨
      ∃ m : ℕ, ¬ Ranked (ext5 (Stages.pairs 2 3 4 2) (tower m)) := by
  rcases startRank_add_eps1_or_unranked 2 with h | h
  · left
    exact ((add_le_add (coreBound_le_startRank le_rfl) le_rfl).trans h).trans
      stemNarrowSup5_le_narrowSup5
  · exact Or.inr h

/-- **Unconditional `ε₁`-divisibility dichotomy for `stemNarrowSup5`:**
either `ε₁` left-divides `stemNarrowSup5` (so `∀ γ < stemNarrowSup5, γ + ε₁ ≤ stemNarrowSup5`
and `coreBound + ε₁ ≤ narrowSup 5`), or `¬ RankedFive`. -/
theorem stemNarrowSup5_mod_eps1_or_not_rankedFive :
    (stemNarrowSup5 % (ε_ (1 : O)) = 0 ∧
      (∀ γ < stemNarrowSup5, γ + (ε_ (1 : O)) ≤ stemNarrowSup5) ∧
      coreBound + (ε_ (1 : O)) ≤ narrowSup 5) ∨
      ¬ RankedFive := by
  by_cases hR : RankedFive
  · left
    have hadd : ∀ γ < stemNarrowSup5, γ + (ε_ (1 : O)) ≤ stemNarrowSup5 := by
      intro γ hγ
      obtain ⟨a, ⟨Q, s, rQ⟩, hlt⟩ := exists_lt_of_lt_csSup' hγ
      rcases stemNarrowRanks5_add_eps1_or_unranked s rQ with hle | ⟨m, hm⟩
      · exact (add_le_add hlt.le le_rfl).trans hle
      · exact (hm (hR (ext5_tower_small Q m s))).elim
    have hpos : (0 : O) < ε_ (1 : O) :=
      Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 1)
    have hmod : stemNarrowSup5 % (ε_ (1 : O)) = 0 :=
      mod_eq_zero_of_forall_add_le hpos hadd
    have hcore : coreBound + (ε_ (1 : O)) ≤ narrowSup 5 := by
      rcases coreBound_add_eps1_or_unranked with hle | ⟨m, hm⟩
      · exact hle
      · have s2 : Small (stem ++ Stages.pairs 2 3 4 2) := by
          rw [← startTape_eq_stem]
          exact ⟨RawNativeFamilyBoundary.every_starter_valid 2,
            RawI1NativeCoverage.native_start_stable 2, startTape_width 2⟩
        exact (hm (hR (ext5_tower_small _ m s2))).elim
    exact ⟨hmod, hadd, hcore⟩
  · exact Or.inr hR

/-- Under `RankedFive`, `stemNarrowSup5` is closed under right-addition by `g` for *every*
`KeepsFive`/`Scales` width-5 operator `S`. -/
theorem stemNarrowSup5_scales_closed (hR : RankedFive) {S : ℕ → ℕ → Pat} {g : O}
    (hK : KeepsFive S) (hS : Scales S g) {γ : O} (hγ : γ < stemNarrowSup5) :
    γ + g ≤ stemNarrowSup5 := by
  obtain ⟨a, ⟨Q, s, rQ⟩, hlt⟩ := exists_lt_of_lt_csSup' hγ
  obtain ⟨y, ry⟩ := hR (ext5_small s hK)
  have hbd : BddAbove stemNarrowRanks5 :=
    ⟨stableSup, fun _ ha => narrow_upper 5 (stemNarrowRanks5_subset_narrowRanks5 ha)⟩
  have hy : y ≤ stemNarrowSup5 := le_csSup hbd ⟨_, ext5_small s hK, ry⟩
  exact (add_le_add hlt.le le_rfl).trans ((ext5_rank_lower s hK hS rQ ry).trans hy)

/-- Under `RankedFive` (and hence under `LinkedRankedAt 6` or `Bare.Available`),
`ε₁` left-divides `stemNarrowSup5` and `coreBound + ε₁ ≤ narrowSup 5`. -/
theorem stemNarrowSup5_mod_eps1_of_rankedFive (hR : RankedFive) :
    stemNarrowSup5 % (ε_ (1 : O)) = 0 ∧
    (ε_ (1 : O)) * (stemNarrowSup5 / (ε_ (1 : O))) = stemNarrowSup5 ∧
    coreBound + (ε_ (1 : O)) ≤ narrowSup 5 := by
  rcases stemNarrowSup5_mod_eps1_or_not_rankedFive with ⟨hmod, hadd, hcore⟩ | hno
  · exact ⟨hmod,
      mul_div_eq_of_forall_add_le (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 1)) hadd,
      hcore⟩
  · exact (hno hR).elim

theorem stemNarrowSup5_mod_eps1_of_available (t : Bare.Available) :
    stemNarrowSup5 % (ε_ (1 : O)) = 0 ∧
    coreBound + (ε_ (1 : O)) ≤ narrowSup 5 := by
  have h := stemNarrowSup5_mod_eps1_of_rankedFive (five_of_linked ((available_linked t).at 6))
  exact ⟨h.1, h.2.2⟩

end LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure

#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_eq_zero
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.valid_append_succ_rank
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_mod_omega
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_isSuccLimit
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allRankSup_mod_omega
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.valid_append_enc
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.hasRankRaw_append_enc
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.hasRankRaw_append_forest
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_mod_eps0
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_eq_eps0_mul_div
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allRankSup_mod_eps0
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allRankSup_eq_eps0_mul_div
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.narrowSup_lt_allNarrowSup_add_eps0
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_lt_allRankSup_add_eps0
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.ext5_small
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.ext5_rank_lower
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.startRank_add_eps1_or_unranked
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.coreBound_add_eps1_or_unranked
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_mod_eps1_or_not_rankedFive
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_scales_closed
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_mod_eps1_of_rankedFive
#print axioms LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_mod_eps1_of_available
