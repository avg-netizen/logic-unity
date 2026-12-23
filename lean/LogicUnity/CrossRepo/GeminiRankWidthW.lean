import LogicUnity.CrossRepo.RankLinkedBounds
import LogicUnity.CrossRepo.RankWidthFive
import LogicUnity.CrossRepo.ClaudeRank2Sum
import LogicUnity.CrossRepo.BOPathProjectionUniform

/-!
# RANK (W): Width-Suprema Hierarchy, Unconditional `linkedTop` Closure, Stabilization Equivalences, and Display Calibration Refinement

Target: `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active 1 (RANK `(W)`).

All results in Sections 1–4 are unconditional in ZFC (no `LinkedRanked`, no `Bare.Available`, no
large-cardinal hypothesis). Section 5 states its display consequences explicitly for any
`t : Bare.Available`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthW

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.BOPath.Interval
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawFrozenSuffixCopy RawIsolatedProduct BOPath BOPath.Above BOPath.Above.Product
open BOPath.Projection (stableSup all_spectrum stable_spectrum stable_le stable_below
  bounded_if_gap rank_le_calls)
open JointPinsFullDemandReduction (allRankSup)
open RoadRankB RoadRankC ClaudeRank2Linked ClaudeRank2Sum RankLinked
open OpusRankWidthMove (blockRanks blockSup block_upper itr itr_large)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Unrestricted width supremum, `StableReaches`, `linkedTop`, and unconditional exhaustion -/

/-- Ranks of all valid tapes (not assumed `Stable`) whose rows have length at most `n`. -/
def allNarrowRanks (n : ℕ) : Set O :=
  {a | ∃ P, Valid P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧ HasRankRaw P a}

/-- Supremum of the ranks of all valid tapes of row width at most `n`. -/
noncomputable def allNarrowSup (n : ℕ) : O := sSup (allNarrowRanks n)

/-- Stable counterpart of `RoadRankB.Reaches n`: valid *stable* tapes of width at most `n`
have ranks cofinal in `stableSup`. -/
def StableReaches (n : ℕ) : Prop :=
  ∀ x < stableSup, ∃ P a, Valid P ∧ Stable P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧ HasRankRaw P a ∧ x < a

/-- Supremum of `linkedSup n` over all finite widths `n`. -/
noncomputable def linkedTop : O := ⨆ n : ℕ, linkedSup n

/-- Maximum row length of a tape `P`. -/
def maxWidth (P : Pat) : ℕ :=
  P.foldr (fun r m => max r.1.length m) 0

theorem le_maxWidth {P : Pat} {r : Row × ℕ} (hr : r ∈ P) : r.1.length ≤ maxWidth P := by
  induction P with
  | nil => simp at hr
  | cons s rest ih =>
    simp only [maxWidth, List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem allNarrow_upper (n : ℕ) : allRankSup ∈ upperBounds (allNarrowRanks n) := by
  rintro a ⟨P, v, _, r⟩
  exact (all_spectrum.mp ⟨P, v, r⟩).le

theorem allNarrowSup_le_allRankSup (n : ℕ) : allNarrowSup n ≤ allRankSup :=
  csSup_le' (allNarrow_upper n)

theorem narrowSup_mono : Monotone narrowSup := by
  intro m n h
  apply csSup_le'
  rintro a ⟨P, v, st, w, r⟩
  exact le_csSup ⟨_, narrow_upper n⟩ ⟨P, v, st, fun t mt => (w t mt).trans h, r⟩

theorem allNarrowSup_mono : Monotone allNarrowSup := by
  intro m n h
  apply csSup_le'
  rintro a ⟨P, v, w, r⟩
  exact le_csSup ⟨_, allNarrow_upper n⟩ ⟨P, v, fun t mt => (w t mt).trans h, r⟩

theorem linkedSup_mono : Monotone linkedSup := by
  intro m n h
  apply csSup_le'
  rintro a ⟨W, k, w⟩
  exact le_linkedSup ⟨W, k, fun r mr => (w r mr).trans h⟩

theorem isoSup_mono : Monotone isoSup := by
  intro m n h
  apply csSup_le'
  rintro a ⟨D, iso, v, st, w, r⟩
  exact le_csSup ⟨_, iso_upper n⟩ ⟨D, iso, v, st, fun t mt => (w t mt).trans h, r⟩

theorem blockSup_mono : Monotone blockSup := by
  intro m n h
  apply csSup_le'
  rintro a ⟨W, k, w⟩
  exact le_csSup ⟨_, block_upper n⟩ ⟨W, k, fun r mr => (w r mr).trans h⟩

/-- Unconditional exhaustion of `stableSup` by `narrowSup n`. -/
theorem stableSup_eq_iSup_narrowSup : stableSup = ⨆ n : ℕ, narrowSup n := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P, v, st, a, r⟩
    rw [RawNumericLeaves.value_eq r]
    exact (le_csSup ⟨_, narrow_upper (maxWidth P)⟩
      ⟨P, v, st, fun t mt => le_maxWidth mt, r⟩).trans (Ordinal.le_iSup narrowSup (maxWidth P))
  · exact Ordinal.iSup_le narrow_le

/-- Unconditional exhaustion of `allRankSup` by `allNarrowSup n`. -/
theorem allRankSup_eq_iSup_allNarrowSup : allRankSup = ⨆ n : ℕ, allNarrowSup n := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P, v, h⟩
    exact (le_csSup ⟨_, allNarrow_upper (maxWidth P)⟩
      ⟨P, v, fun t mt => le_maxWidth mt, Classical.choose_spec h⟩).trans
      (Ordinal.le_iSup allNarrowSup (maxWidth P))
  · exact Ordinal.iSup_le allNarrowSup_le_allRankSup

/-- Unconditional identification `linkedTop = sSup linkedRanks`. -/
theorem linkedTop_eq_sSup_linkedRanks : linkedTop = sSup linkedRanks := by
  have bd : BddAbove linkedRanks :=
    ⟨stableSup, by rintro a ⟨W, _, v, st, r⟩; exact stable_le v st r⟩
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    apply csSup_le'
    rintro a ⟨W, k, _⟩
    exact le_csSup bd ⟨W, k.linked, k.valid, k.stable, k.rank⟩
  · apply csSup_le'
    rintro a ⟨W, l, v, st, r⟩
    exact (le_linkedSup (n := maxWidth W) ⟨W, ⟨l, v, st, r⟩, fun t mt => le_maxWidth mt⟩).trans
      (Ordinal.le_iSup linkedSup (maxWidth W))

/-! ### 2. Unconditional 6-level width chain and conditional collapse -/

theorem blockSup_le_linkedSup (n : ℕ) : blockSup n ≤ linkedSup n := by
  apply csSup_le'
  rintro a ⟨W, k, w⟩
  exact le_linkedSup ⟨W, RankLinked.ofBlock k, w⟩

theorem linkedSup_le_isoSup (h : 6 ≤ n) : linkedSup n ≤ isoSup n := by
  apply csSup_le'
  rintro a ⟨W, k, w⟩
  have hstem : stem ++ W = base ++ (Above.leaf ++ W) := by
    simp [stem, base, Above.leaf]
  have hiso : Isolated (Above.leaf ++ W) := by
    intro r hr
    rcases List.mem_append.mp hr with hl | hw
    · have e : r = ([0, 1, 2] ++ [3, 4], 2) := by simpa [Above.leaf, nodeRow] using hl
      rw [e]
      exact .root rfl (by intro z hz; simp at hz; omega)
    · exact (k.linked r hw).shell
  have hwidth : ∀ r ∈ base ++ (Above.leaf ++ W), r.1.length ≤ n := by
    rw [← hstem]
    intro r hr
    rcases List.mem_append.mp hr with hs | hw
    · exact (RoadRankB.stem_len r hs).trans h
    · exact w r hw
  exact le_csSup ⟨_, iso_upper n⟩
    ⟨Above.leaf ++ W, hiso, hstem ▸ k.valid, hstem ▸ k.stable, hwidth, hstem ▸ k.rank⟩

theorem isoSup_le_narrowSup (n : ℕ) : isoSup n ≤ narrowSup n := by
  apply csSup_le'
  rintro a ⟨D, _, v, st, w, r⟩
  exact le_csSup ⟨_, narrow_upper n⟩ ⟨base ++ D, v, st, w, r⟩

theorem narrowSup_le_allNarrowSup (n : ℕ) : narrowSup n ≤ allNarrowSup n := by
  apply csSup_le'
  rintro a ⟨P, v, _, w, r⟩
  exact le_csSup ⟨_, allNarrow_upper n⟩ ⟨P, v, w, r⟩

/-- Unconditional 6-level width chain for every `n ≥ 6`. -/
theorem width_chain (h : 6 ≤ n) :
    blockSup n ≤ linkedSup n ∧
    linkedSup n ≤ isoSup n ∧
    isoSup n ≤ narrowSup n ∧
    narrowSup n ≤ allNarrowSup n ∧
    allNarrowSup n ≤ allRankSup :=
  ⟨blockSup_le_linkedSup n, linkedSup_le_isoSup h, isoSup_le_narrowSup n,
    narrowSup_le_allNarrowSup n, allNarrowSup_le_allRankSup n⟩

/-- Under `LinkedRankedAt n` (`n ≥ 6`), `linkedSup n`, `isoSup n`, and `narrowSup n` coincide. -/
theorem width_collapse_of_linkedRankedAt (h : 6 ≤ n) (r : LinkedRankedAt n) :
    linkedSup n = isoSup n ∧ isoSup n = narrowSup n := by
  have heq : narrowSup n = linkedSup n := RankLinked.narrow_eq h r
  have h1 : linkedSup n ≤ isoSup n := linkedSup_le_isoSup h
  have h2 : isoSup n ≤ narrowSup n := isoSup_le_narrowSup n
  exact ⟨le_antisymm h1 (heq ▸ h2), le_antisymm h2 (heq ▸ h1)⟩

/-! ### 3. Unconditional closure of `linkedTop` -/

theorem linkedTop_eq_iSup_ge_six : linkedTop = ⨆ n : ℕ, linkedSup (n + 6) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact (linkedSup_mono (Nat.le_add_right n 6)).trans
      (Ordinal.le_iSup (fun k => linkedSup (k + 6)) n)
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup linkedSup (n + 6)

theorem linkedTop_le_isoTop : linkedTop ≤ isoTop := by
  rw [linkedTop_eq_iSup_ge_six]
  apply Ordinal.iSup_le
  intro n
  refine (linkedSup_le_isoSup (Nat.le_add_left 6 n)).trans ?_
  apply csSup_le'
  rintro a ⟨D, iso, v, st, _, r⟩
  exact le_csSup ⟨_, isoAll_upper⟩ ⟨D, iso, v, st, r⟩

theorem linkedTop_le_stableSup : linkedTop ≤ stableSup :=
  linkedTop_le_isoTop.trans isoTop_le

theorem linkedTop_pos : 0 < linkedTop := by
  have hc : (0 : O) < Alexander313.Carlson.coreBound :=
    zero_lt_one.trans (OpusRankWidthMove.one_lt_eps core_power)
  exact hc.trans_le ((le_linkedSup (n := 6) (RankLinked.core_mem le_rfl)).trans
    (Ordinal.le_iSup linkedSup 6))

/-- Unconditional in ZFC: `linkedTop` is a fixed point of `ε_`. -/
theorem epsilon_fixed_linkedTop : ε_ linkedTop = linkedTop := by
  rw [linkedTop_eq_iSup_ge_six]
  rw [eps_kernel.normal.map_iSup Ordinal.bddAbove_of_small]
  congr 1
  funext n
  exact RankLinked.epsilon_fixed (Nat.le_add_left 6 n)

/-- Unconditional in ZFC: `linkedTop` is in the range of `hierarchy linkedTop`. -/
theorem linkedTop_iter : linkedTop ∈ Set.range (RankLinked.hierarchy linkedTop) := by
  rw [RankLinked.hierarchy, ← itr_large]
  rw [RankLinked.mem_itr large_works eps_kernel linkedTop_pos.ne']
  intro β hβ k
  rw [linkedTop_eq_iSup_ge_six] at hβ ⊢
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hβ
  have hsup : (⨆ m : ℕ, linkedSup (m + 6)) = ⨆ m : ℕ, linkedSup (n + m + 6) := by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro m
      exact (linkedSup_mono (by omega : m + 6 ≤ n + m + 6)).trans
        (Ordinal.le_iSup (fun j => linkedSup (n + j + 6)) m)
    · apply Ordinal.iSup_le
      intro m
      exact Ordinal.le_iSup (fun j => linkedSup (j + 6)) (n + m)
  rw [hsup]
  have hnorm := RankLinked.itr_pow_normal large_works eps_kernel β k
  rw [hnorm.map_iSup Ordinal.bddAbove_of_small]
  congr 1
  funext m
  have hle : linkedSup (n + 6) ≤ linkedSup (n + m + 6) := linkedSup_mono (by omega)
  have hβm : β < linkedSup (n + m + 6) := hn.trans_le hle
  have hposm : linkedSup (n + m + 6) ≠ 0 := ne_of_gt (zero_le.trans_lt hβm)
  have hmem := RankLinked.linked_iter (n := n + m + 6) (by omega)
  rw [RankLinked.hierarchy, ← itr_large, RankLinked.mem_itr large_works eps_kernel hposm] at hmem
  exact hmem β hβm k

/-- Unconditional in ZFC: `linkedTop` is closed under `nextOf (hierarchy α) z`. -/
theorem linkedTop_iter_closed (l : α < linkedTop) (a : z < linkedTop) :
    nextOf (RankLinked.hierarchy α) z < linkedTop := by
  rw [linkedTop_eq_iSup_ge_six] at l a ⊢
  obtain ⟨n₁, h₁⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨n₂, h₂⟩ := Ordinal.lt_iSup_iff.mp a
  let m := max n₁ n₂
  have hα : α < linkedSup (m + 6) := h₁.trans_le (linkedSup_mono (by omega))
  have hz : z < linkedSup (m + 6) := h₂.trans_le (linkedSup_mono (by omega))
  exact (RankLinked.linked_iter_closed (by omega) hα hz).trans_le
    (Ordinal.le_iSup (fun k => linkedSup (k + 6)) m)

/-- Unconditional in ZFC: `linkedTop` is additively principal. -/
theorem linkedTop_principal : IsPrincipal (· + ·) linkedTop := by
  have he : (ω : O) ^ linkedTop = linkedTop := by
    have := Ordinal.omega0_opow_epsilon linkedTop
    rwa [epsilon_fixed_linkedTop] at this
  rw [← he]
  exact isPrincipal_add_omega0_opow linkedTop

theorem linkedTop_eq_stableSup_of_linkedRanked (H : LinkedRanked) : linkedTop = stableSup := by
  rw [linkedTop_eq_sSup_linkedRanks, ClaudeRank2Linked.stableSup_eq H]

/-! ### 4. Exact equivalences and stabilization dichotomies for RANK `(W)` -/

/-- Exact unconditional characterization of `RoadRankB.Reaches n`. -/
theorem reaches_iff_stableSup_le_allNarrowSup : Reaches n ↔ stableSup ≤ allNarrowSup n := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨P, a, v, w, r, ha⟩ := h _ hlt
    have hle : a ≤ allNarrowSup n := le_csSup ⟨_, allNarrow_upper n⟩ ⟨P, v, w, r⟩
    exact ha.not_ge hle
  · intro hle x hx
    obtain ⟨a, ⟨P, v, w, r⟩, hxa⟩ := exists_lt_of_lt_csSup' (hx.trans_le hle)
    exact ⟨P, a, v, w, r, hxa⟩

/-- Exact unconditional characterization of `StableReaches n`. -/
theorem stableReaches_iff_narrowSup_eq : StableReaches n ↔ narrowSup n = stableSup := by
  constructor
  · intro h
    apply le_antisymm (narrow_le n)
    by_contra! hlt
    obtain ⟨P, a, v, st, w, r, ha⟩ := h _ hlt
    have hle : a ≤ narrowSup n := le_csSup ⟨_, narrow_upper n⟩ ⟨P, v, st, w, r⟩
    exact ha.not_ge hle
  · intro heq x hx
    rw [← heq] at hx
    obtain ⟨a, ⟨P, v, st, w, r⟩, hxa⟩ := exists_lt_of_lt_csSup' hx
    exact ⟨P, a, v, st, w, r, hxa⟩

theorem stableReaches_imp_reaches (h : StableReaches n) : Reaches n :=
  reaches_iff_stableSup_le_allNarrowSup.mpr
    ((stableReaches_iff_narrowSup_eq.mp h).symm.le.trans (narrowSup_le_allNarrowSup n))

theorem reaches_mono {m n : ℕ} (h : m ≤ n) (hr : Reaches m) : Reaches n :=
  reaches_iff_stableSup_le_allNarrowSup.mpr
    ((reaches_iff_stableSup_le_allNarrowSup.mp hr).trans (allNarrowSup_mono h))

theorem stableReaches_mono {m n : ℕ} (h : m ≤ n) (hr : StableReaches m) : StableReaches n :=
  stableReaches_iff_narrowSup_eq.mpr
    (le_antisymm (narrow_le n)
      ((stableReaches_iff_narrowSup_eq.mp hr).symm.le.trans (narrowSup_mono h)))

/-- Stable width `n` reaches `stableSup` iff `narrowSup` stabilizes at `n`. -/
theorem stableReaches_iff_eventually_const :
    StableReaches n ↔ ∀ m, n ≤ m → narrowSup m = narrowSup n := by
  rw [stableReaches_iff_narrowSup_eq]
  constructor
  · intro heq m hm
    exact le_antisymm ((narrow_le m).trans heq.symm.le) (narrowSup_mono hm)
  · intro hconst
    apply le_antisymm (narrow_le n)
    rw [stableSup_eq_iSup_narrowSup]
    apply Ordinal.iSup_le
    intro m
    rcases le_total n m with hnm | hmn
    · exact (hconst m hnm).le
    · exact narrowSup_mono hmn

theorem exists_stableReaches_iff_stabilizes :
    (∃ n, StableReaches n) ↔ ∃ n, ∀ m, n ≤ m → narrowSup m = narrowSup n :=
  exists_congr fun _ => stableReaches_iff_eventually_const

theorem not_exists_stableReaches_iff_cofinal_growth :
    (∀ n, ¬ StableReaches n) ↔ ∀ n, ∃ m, n < m ∧ narrowSup n < narrowSup m := by
  constructor
  · intro h n
    have hlt : narrowSup n < stableSup :=
      lt_of_le_of_ne (narrow_le n) (fun e => h n (stableReaches_iff_narrowSup_eq.mpr e))
    rw [stableSup_eq_iSup_narrowSup] at hlt
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt
    refine ⟨m, ?_, hm⟩
    by_contra! hmn
    exact hm.not_ge (narrowSup_mono hmn)
  · intro h n hsr
    obtain ⟨m, hnm, hlt⟩ := h n
    have heq := (stableReaches_iff_eventually_const.mp hsr) m hnm.le
    exact hlt.ne heq.symm

theorem allNarrowSup_eq_allRankSup_iff_eventually_const :
    allNarrowSup n = allRankSup ↔ ∀ m, n ≤ m → allNarrowSup m = allNarrowSup n := by
  constructor
  · intro heq m hm
    exact le_antisymm ((allNarrowSup_le_allRankSup m).trans heq.symm.le) (allNarrowSup_mono hm)
  · intro hconst
    apply le_antisymm (allNarrowSup_le_allRankSup n)
    rw [allRankSup_eq_iSup_allNarrowSup]
    apply Ordinal.iSup_le
    intro m
    rcases le_total n m with hnm | hmn
    · exact (hconst m hnm).le
    · exact allNarrowSup_mono hmn

/-- If `stableSup < allRankSup`, then some fixed stable width `5 * k + 2` already reaches
`stableSup`. -/
theorem stableSup_lt_allRankSup_imp_exists_stableReaches (h : stableSup < allRankSup) :
    ∃ k, StableReaches (5 * k + 2) := by
  obtain ⟨k, hsat⟩ := bounded_if_gap h
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨Q, y, v, st, prof, r, hxy⟩ := hsat x hx
  exact ⟨Q, y, v, st, prof.width, r, hxy⟩

/-- Unconditional strengthening of `RoadRankB.never_reaches`: `∀ n, narrowSup n < stableSup`
already forces `allRankSup = stableSup`. -/
theorem allRankSup_eq_stableSup_of_narrowSup_lt (h : ∀ n, narrowSup n < stableSup) :
    allRankSup = stableSup := by
  rcases stable_below.eq_or_lt with heq | hlt
  · exact heq.symm
  · obtain ⟨k, hsr⟩ := stableSup_lt_allRankSup_imp_exists_stableReaches hlt
    exact absurd (stableReaches_iff_narrowSup_eq.mp hsr) (h (5 * k + 2)).ne

theorem reaches_iff_allNarrowSup_eq_of_eq (h : allRankSup = stableSup) :
    Reaches n ↔ allNarrowSup n = allRankSup := by
  rw [reaches_iff_stableSup_le_allNarrowSup, ← h]
  exact ⟨fun hle => le_antisymm (allNarrowSup_le_allRankSup n) hle, fun heq => heq.symm.le⟩

/-! ### 5. Display calibration refinement -/

theorem allNarrowSup_le_bare_width (t : Bare.Available) (hn : 2 ≤ n) :
    allNarrowSup n ≤ Bare.width t n := by
  apply csSup_le'
  rintro a ⟨P, v, w, r⟩
  exact ((rank_le_calls r).trans_lt (narrow_width t hn v w)).le

theorem allNarrowSup_le_bare_start (t : Bare.Available) (hn : 2 ≤ n) :
    allNarrowSup n ≤ Bare.start t (n + 1) :=
  (allNarrowSup_le_bare_width t hn).trans (width_le_start t n)

theorem allNarrowRanks_lt_four_empty (hn : n < 4) : allNarrowRanks n = ∅ := by
  ext a
  simp only [allNarrowRanks, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro P ⟨v, w, _⟩
  obtain ⟨B, hB⟩ := v.starts
  have hmem : ([0, 1, 2, 3], 1) ∈ P := by
    rw [← hB]
    simp [base]
  have hlen := w _ hmem
  simp at hlen
  omega

/-- Refinement of `ClaudeRank2Sum.calibrated_iff_stable`: the `allRankSup = stableSup` conjunct
is redundant; `R = sup bₙ` iff every bare width `w(k)` is strictly below `U`. -/
theorem calibrated_iff_bare_width_lt_stableSup (t : Bare.Available) :
    allRankSup = Bare.stage t ↔ ∀ k, Bare.width t k < stableSup := by
  constructor
  · intro e
    exact (ClaudeRank2Sum.calibrated_iff_stable t).mp e |>.2
  · intro hw
    have hnr : ∀ k, ¬ Reaches k := by
      intro k hr
      by_cases hk : 2 ≤ k
      · exact (hw k).not_ge (hr.width t hk)
      · have hemp := allNarrowRanks_lt_four_empty (by omega : k < 4)
        have hzero : allNarrowSup k = 0 := by simp [allNarrowSup, hemp]
        have hpos : (0 : O) < stableSup := linkedTop_pos.trans_le linkedTop_le_stableSup
        have hle := reaches_iff_stableSup_le_allNarrowSup.mp hr
        rw [hzero] at hle
        exact hpos.not_ge hle
    exact (ClaudeRank2Sum.calibrated_iff_stable t).mpr ⟨never_reaches hnr, hw⟩

/-- Exact negation of display calibration in terms of `Bare.width` and `stableSup`. -/
theorem not_calibrated_iff_exists_stableSup_le_bare_width (t : Bare.Available) :
    allRankSup < Bare.stage t ↔ ∃ k, stableSup ≤ Bare.width t k := by
  constructor
  · intro hlt
    by_contra! hall
    exact hlt.ne ((calibrated_iff_bare_width_lt_stableSup t).mpr hall)
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_ne (Bare.lower t) fun heq =>
      hk.not_gt ((calibrated_iff_bare_width_lt_stableSup t).mp heq k)

end LogicUnity.CrossRepo.GeminiRankWidthW

#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.stableSup_eq_iSup_narrowSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.allRankSup_eq_iSup_allNarrowSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_eq_sSup_linkedRanks
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.width_chain
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.width_collapse_of_linkedRankedAt
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.epsilon_fixed_linkedTop
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_iter
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_iter_closed
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_principal
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.linkedTop_eq_stableSup_of_linkedRanked
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.reaches_iff_stableSup_le_allNarrowSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.stableReaches_iff_narrowSup_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.stableReaches_iff_eventually_const
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.not_exists_stableReaches_iff_cofinal_growth
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.allRankSup_eq_stableSup_of_narrowSup_lt
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.stableSup_lt_allRankSup_imp_exists_stableReaches
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.calibrated_iff_bare_width_lt_stableSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthW.not_calibrated_iff_exists_stableSup_le_bare_width
