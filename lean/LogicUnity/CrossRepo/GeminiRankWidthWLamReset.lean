import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse
import LogicUnity.CrossRepo.DotRankWidthCompressionCriterion
import LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim

/-!
# RANK (W): Unconditional `isoSup`/`linkedSup` right-action and divisibility,
`LamRankedAt n` weakening, and `ResetSim`/`Compression` completeness (`n ≥ 6`)

Target: `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 (RANK `(W)`).

Sections:
1. Unconditional right-addition closure of `narrowRanks n` by `isoRanks n` and `linkedNarrow n`,
   exact ordinal divisibility `isoSup n ∣ narrowSup n` (`n ≥ 5`), `linkedSup n ∣ narrowSup n`
   (`n ≥ 6`), `isoTop ∣ stableSup`, `linkedTop ∣ stableSup`, and unconditional `isoTop` closure
   under addition and `× ω`.
2. Sharp weakening of `LinkedRankedAt n` / `LinkedRanked` to `LamRankedAt n` / `LamRanked`
   (rank preservation along `ClaudeRank2Linked.lam`), recovering `narrowSup n = linkedSup n = isoSup n`,
   additive principality, `ε_`-fixity, `× ω` closure, `stableSup = linkedTop = isoTop`, and
   `StableReaches n ↔ linkedTop = linkedSup n`.
3. Exact semantic completeness of `DotRankWidthCompressionCriterion.ResetSim`
   (`height P ≤ calls C ↔ ∃ S, ResetSim S ∧ S P C`), exact rank characterization on deletion-free
   epsilon limit roots, `Compression n → PaidCompression n` (`n ≥ 6`), and the conditional converse
   `RootCompression n` under `linkedTop = linkedSup n` + `RootLinkedCofinal n`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthWLamReset

open Relation Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open LogicUnity.Lanes.AstraA2
open RawMacroLeaves (Ranked)
open RawNumericLeaves (value value_eq)
open RawPaidHeight (PaidEnd rank_weighted paid_ranked_endpoint raw_rank_compresses)
open RawRankCutCertificates RawIsolatedProduct RawFrozenSuffixCopy
open BOPath BOPath.Above BOPath.Above.Product
open BOPath.Projection (stableSup calls calls_eq calls_bound calls_exact rank_le_calls
  stable_spectrum stable_le below_stable)
open JointPinsFullDemandReduction (allRankSup)
open RoadRankB RoadRankC ClaudeRank2Linked ClaudeRank2Sum RankLinked
open GeminiRankWidthW GeminiRankIsolatedWidthCollapse
open DotRankWidthUpperSemanticReset DotRankWidthUpperSemanticExact
open DotRankWidthCompressionCriterion DotRankWidthCompressionPaidSim

noncomputable section
private abbrev O := Ordinal.{0}

/-! ### 1. Unconditional `isoSup`/`linkedSup` right-action and exact ordinal divisibility -/

/-- Unconditionally (no `LinkedRankedAt n`), attaching an isolated width-`≤ n` stable tape
above any valid stable width-`≤ n` tape adds their ranks and stays within width `≤ n`. -/
theorem narrowRanks_add_isoRanks {n : ℕ} {a b : O}
    (ha : a ∈ narrowRanks n) (hb : b ∈ isoRanks n) : a + b ∈ narrowRanks n := by
  obtain ⟨U, u, su, wu, ru⟩ := ha
  obtain ⟨D, iso, v, sv, wd, rd⟩ := hb
  obtain ⟨vt, stt, rt⟩ := ClaudeRank2Sum.attach u su ru iso v sv rd
  refine ⟨inflate U D, vt, stt, ?_, rt⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact wu r h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    simpa [mapRow] using wd s (List.mem_append_right _ hs)

/-- Unconditionally, `x < narrowSup n` and `y < isoSup n` implies `x + y < narrowSup n`. -/
theorem narrowSup_add_isoSup_lt {n : ℕ} {x y : O}
    (hx : x < narrowSup n) (hy : y < isoSup n) : x + y < narrowSup n := by
  obtain ⟨a, ha, xa⟩ := exists_lt_of_lt_csSup' hx
  obtain ⟨b, hb, yb⟩ := exists_lt_of_lt_csSup' hy
  have top : a + b ≤ narrowSup n :=
    le_csSup ⟨_, narrow_upper n⟩ (narrowRanks_add_isoRanks ha hb)
  calc x + y ≤ a + y := add_le_add xa.le le_rfl
    _ < a + b := (add_lt_add_iff_left a).mpr yb
    _ ≤ narrowSup n := top

/-- Unconditionally, for `6 ≤ n`, `x < narrowSup n` and `y < linkedSup n` implies
`x + y < narrowSup n`. -/
theorem narrowSup_add_linkedSup_lt {n : ℕ} (h6 : 6 ≤ n) {x y : O}
    (hx : x < narrowSup n) (hy : y < linkedSup n) : x + y < narrowSup n :=
  narrowSup_add_isoSup_lt hx (hy.trans_le (linkedSup_le_isoSup h6))

/-- Unconditionally, `isoRanks n` is nonempty for `4 ≤ n` (witnessed by `base`). -/
theorem zero_mem_isoRanks {n : ℕ} (h4 : 4 ≤ n) : (0 : O) ∈ isoRanks n := by
  refine ⟨[], fun _ h => by simp at h, ?_, ?_, ?_, ?_⟩
  · simpa [base] using (valid_iff_syntax.mpr (by decide) : Valid base)
  · simpa [base] using (stable_of_local (by decide) : Stable base)
  · intro r hr
    simp only [List.append_nil, base, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp <;> omega
  · simpa [base] using (HasRankRaw.zero (by decide) : HasRankRaw base 0)

/-- Unconditionally, for every `n`, every `a ∈ narrowRanks n` satisfies
`a + isoSup n ≤ narrowSup n`. -/
theorem narrowRanks_add_isoSup_le {n : ℕ} {a : O}
    (ha : a ∈ narrowRanks n) : a + isoSup n ≤ narrowSup n := by
  by_contra! hlt
  have ha_le : a ≤ narrowSup n := le_csSup ⟨_, narrow_upper n⟩ ha
  have hy_lt : narrowSup n - a < isoSup n := by
    by_contra! hge
    have hle : a + isoSup n ≤ a + (narrowSup n - a) := add_le_add le_rfl hge
    rw [Ordinal.add_sub_cancel_of_le ha_le] at hle
    exact hlt.not_ge hle
  obtain ⟨b, hb, hyb⟩ := exists_lt_of_lt_csSup' hy_lt
  have h1 : narrowSup n < a + b := by
    rw [← Ordinal.add_sub_cancel_of_le ha_le]
    exact (add_lt_add_iff_left a).mpr hyb
  exact h1.not_ge (le_csSup ⟨_, narrow_upper n⟩ (narrowRanks_add_isoRanks ha hb))

/-- Unconditionally, for `6 ≤ n`, every `a ∈ narrowRanks n` satisfies
`a + linkedSup n ≤ narrowSup n`. -/
theorem narrowRanks_add_linkedSup_le {n : ℕ} (h6 : 6 ≤ n) {a : O}
    (ha : a ∈ narrowRanks n) : a + linkedSup n ≤ narrowSup n :=
  (add_le_add le_rfl (linkedSup_le_isoSup h6)).trans (narrowRanks_add_isoSup_le ha)

/-- General ordinal divisibility criterion: if `B` is a limit ordinal and `x < A → y < B → x + y < A`,
then `A % B = 0` (so `B` divides `A` on the left). -/
theorem mod_eq_zero_of_add_lt {A B : O} (hB : Order.IsSuccLimit B)
    (hadd : ∀ x < A, ∀ y < B, x + y < A) : A % B = 0 := by
  by_contra hne
  have hpos : 0 < A % B := pos_iff_ne_zero.mpr hne
  have hmod_lt : A % B < B := Ordinal.mod_lt A hB.ne_zero
  have hmul_lt : B * (A / B) < A := by
    conv_rhs => rw [← Ordinal.div_add_mod A B]
    exact lt_add_of_pos_right _ hpos
  have hstep := hadd (B * (A / B)) hmul_lt (A % B + 1) (hB.add_one_lt hmod_lt)
  rw [← add_assoc, Ordinal.div_add_mod] at hstep
  exact (lt_add_one A).not_ge hstep.le

theorem mul_div_eq_of_add_lt {A B : O} (hB : Order.IsSuccLimit B)
    (hadd : ∀ x < A, ∀ y < B, x + y < A) : B * (A / B) = A := by
  have h := Ordinal.div_add_mod A B
  rw [mod_eq_zero_of_add_lt hB hadd, add_zero] at h
  exact h

private theorem one_lt_omega0 : (1 : O) < ω := by
  simp

private theorem isSuccLimit_of_add_one_lt {A : O} (hne : A ≠ 0) (h : ∀ x < A, x + 1 < A) :
    Order.IsSuccLimit A :=
  Ordinal.isSuccLimit_iff.mpr ⟨hne, fun x hx => hx.2 (lt_add_one x) (h x hx.lt)⟩

/-- Unconditionally, `isoSup n` is a limit ordinal for every `5 ≤ n`. -/
theorem isoSup_isSuccLimit {n : ℕ} (h5 : 5 ≤ n) : Order.IsSuccLimit (isoSup n) := by
  have hω : (ω : O) ≤ isoSup n := by
    rw [← isoSup_five]
    exact isoSup_mono h5
  exact isSuccLimit_of_add_one_lt (omega0_pos.trans_le hω).ne'
    (fun x hx => iso_add hx (one_lt_omega0.trans_le hω))

/-- Unconditionally, `isoTop` is the supremum of `isoSup n` over all finite widths `n`. -/
theorem isoTop_eq_iSup_isoSup : isoTop = ⨆ n : ℕ, isoSup n := by
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨D, iso, v, s, r⟩
    exact (le_csSup ⟨_, iso_upper (maxWidth (base ++ D))⟩
      ⟨D, iso, v, s, fun t ht => le_maxWidth ht, r⟩).trans
      (Ordinal.le_iSup isoSup (maxWidth (base ++ D)))
  · apply Ordinal.iSup_le
    intro n
    apply csSup_le'
    rintro a ⟨D, iso, v, s, _, r⟩
    exact le_csSup ⟨_, isoAll_upper⟩ ⟨D, iso, v, s, r⟩

/-- Unconditionally, `isoTop` is closed under addition (`IsPrincipal (· + ·) isoTop`). -/
theorem isoTop_add {x y : O} (hx : x < isoTop) (hy : y < isoTop) : x + y < isoTop := by
  obtain ⟨a, ⟨D', iso', v', s', r'⟩, xa⟩ := exists_lt_of_lt_csSup' hx
  obtain ⟨b, ⟨D, iso, v, s, r⟩, yb⟩ := exists_lt_of_lt_csSup' hy
  obtain ⟨vt, stt, rt⟩ := ClaudeRank2Sum.attach v' s' r' iso v s r
  rw [ClaudeRank2Sum.inflate_base] at vt stt rt
  have top : a + b ≤ isoTop :=
    le_csSup ⟨_, isoAll_upper⟩ ⟨_, isolated_append iso' (lift_isolated iso _), vt, stt, rt⟩
  calc x + y ≤ a + y := add_le_add xa.le le_rfl
    _ < a + b := (add_lt_add_iff_left a).mpr yb
    _ ≤ isoTop := top

theorem isoTop_principal : IsPrincipal (· + ·) isoTop :=
  fun _ _ hx hy => isoTop_add hx hy

/-- Unconditionally, `isoTop` is closed under `x ↦ x * ω`. -/
theorem isoTop_mul_omega {x : O} (hx : x < isoTop) : x * ω < isoTop := by
  rw [isoTop_eq_iSup_isoSup] at hx ⊢
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
  have hle : x < isoSup (max n 6) := hn.trans_le (isoSup_mono (le_max_left n 6))
  exact (isoSup_mul_omega (le_max_right n 6) hle).trans_le (Ordinal.le_iSup isoSup (max n 6))

/-- Unconditionally, `isoTop` is a limit ordinal. -/
theorem isoTop_isSuccLimit : Order.IsSuccLimit isoTop := by
  have hle : isoSup 5 ≤ isoTop := by
    rw [isoTop_eq_iSup_isoSup]
    exact Ordinal.le_iSup isoSup 5
  have hω : (ω : O) ≤ isoTop := isoSup_five ▸ hle
  exact isSuccLimit_of_add_one_lt (omega0_pos.trans_le hω).ne'
    (fun x hx => isoTop_add hx (one_lt_omega0.trans_le hω))

/-- Unconditionally, `linkedSup n` is a limit ordinal for every `6 ≤ n`. -/
theorem linkedSup_isSuccLimit {n : ℕ} (h6 : 6 ≤ n) : Order.IsSuccLimit (linkedSup n) := by
  have hε : ε_ (linkedSup n) = linkedSup n := RankLinked.epsilon_fixed h6
  have h1 : (1 : O) < linkedSup n := RankWidth.threshold.mpr h6
  have hprin : IsPrincipal (· + ·) (linkedSup n) := by
    have hpow : (ω : O) ^ (linkedSup n) = linkedSup n := by
      have := Ordinal.omega0_opow_epsilon (linkedSup n)
      rwa [hε] at this
    exact hpow ▸ isPrincipal_add_omega0_opow (linkedSup n)
  exact isSuccLimit_of_add_one_lt (zero_lt_one.trans h1).ne' (fun x hx => hprin hx h1)

/-- Unconditionally, `linkedTop` is a limit ordinal. -/
theorem linkedTop_isSuccLimit : Order.IsSuccLimit linkedTop := by
  have h1 : (1 : O) < linkedTop :=
    (RankWidth.threshold.mpr (le_refl 6)).trans_le (Ordinal.le_iSup linkedSup 6)
  exact isSuccLimit_of_add_one_lt (zero_lt_one.trans h1).ne'
    (fun x hx => linkedTop_principal hx h1)

/-- Unconditionally, `linkedTop ≤ isoTop`. -/
theorem linkedTop_le_isoTop : linkedTop ≤ isoTop := by
  rw [isoTop_eq_iSup_isoSup]
  apply Ordinal.iSup_le
  intro n
  by_cases h6 : 6 ≤ n
  · exact (linkedSup_le_isoSup h6).trans (Ordinal.le_iSup isoSup n)
  · have hlt : n < 6 := by omega
    have h1 : linkedSup n = 1 := RankWidth.below_six hlt
    rw [h1]
    have hω : (ω : O) ≤ isoSup 5 := by rw [isoSup_five]
    exact (one_lt_omega0.le.trans hω).trans (Ordinal.le_iSup isoSup 5)

/-- **Unconditional divisibility**: for every `5 ≤ n`, `isoSup n` divides `narrowSup n` on the left. -/
theorem narrowSup_mod_isoSup {n : ℕ} (h5 : 5 ≤ n) : narrowSup n % isoSup n = 0 :=
  mod_eq_zero_of_add_lt (isoSup_isSuccLimit h5) (fun _ hx _ hy => narrowSup_add_isoSup_lt hx hy)

theorem narrowSup_eq_isoSup_mul_div {n : ℕ} (h5 : 5 ≤ n) :
    isoSup n * (narrowSup n / isoSup n) = narrowSup n :=
  mul_div_eq_of_add_lt (isoSup_isSuccLimit h5) (fun _ hx _ hy => narrowSup_add_isoSup_lt hx hy)

/-- **Unconditional divisibility**: for every `6 ≤ n`, `linkedSup n` divides `narrowSup n` on the left. -/
theorem narrowSup_mod_linkedSup {n : ℕ} (h6 : 6 ≤ n) : narrowSup n % linkedSup n = 0 :=
  mod_eq_zero_of_add_lt (linkedSup_isSuccLimit h6)
    (fun _ hx _ hy => narrowSup_add_linkedSup_lt h6 hx hy)

theorem narrowSup_eq_linkedSup_mul_div {n : ℕ} (h6 : 6 ≤ n) :
    linkedSup n * (narrowSup n / linkedSup n) = narrowSup n :=
  mul_div_eq_of_add_lt (linkedSup_isSuccLimit h6)
    (fun _ hx _ hy => narrowSup_add_linkedSup_lt h6 hx hy)

/-- **Unconditional divisibility**: `isoTop` divides `stableSup` on the left. -/
theorem stableSup_mod_isoTop : stableSup % isoTop = 0 :=
  mod_eq_zero_of_add_lt isoTop_isSuccLimit (fun _ hx _ hy => stable_add_iso hx hy)

theorem stableSup_eq_isoTop_mul_div : isoTop * (stableSup / isoTop) = stableSup :=
  mul_div_eq_of_add_lt isoTop_isSuccLimit (fun _ hx _ hy => stable_add_iso hx hy)

/-- **Unconditional divisibility**: `linkedTop` divides `stableSup` on the left. -/
theorem stableSup_mod_linkedTop : stableSup % linkedTop = 0 :=
  mod_eq_zero_of_add_lt linkedTop_isSuccLimit
    (fun _ hx _ hy => stable_add_iso hx (hy.trans_le linkedTop_le_isoTop))

theorem stableSup_eq_linkedTop_mul_div : linkedTop * (stableSup / linkedTop) = stableSup :=
  mul_div_eq_of_add_lt linkedTop_isSuccLimit
    (fun _ hx _ hy => stable_add_iso hx (hy.trans_le linkedTop_le_isoTop))

/-! ### 2. Sharp weakening: `LamRankedAt n` and `LamRanked` -/

/-- Rank preservation along `ClaudeRank2Linked.lam` at width `≤ n`: strictly weaker than
`LinkedRankedAt n` (only asks that ranked stable tapes remain ranked after `lam`). -/
def LamRankedAt (n : ℕ) : Prop :=
  ∀ P, Valid P → Stable P → (∀ r ∈ P, r.1.length ≤ n) → Ranked P → Ranked (lam P)

/-- Global rank preservation along `ClaudeRank2Linked.lam`. -/
def LamRanked : Prop :=
  ∀ P, Valid P → Stable P → Ranked P → Ranked (lam P)

theorem LinkedRankedAt.toLamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LinkedRankedAt n) :
    LamRankedAt n :=
  fun _ v st w _ => H _ (lam_linked v) (lam_valid v) (lam_stable v st) (lam_width h6 w)

theorem LinkedRanked.toLamRanked (H : LinkedRanked) : LamRanked :=
  fun _ v st _ => H _ (lam_linked v) (lam_valid v) (lam_stable v st)

theorem LamRanked.at (H : LamRanked) (n : ℕ) : LamRankedAt n :=
  fun P v st _ r => H P v st r

/-- Under `LamRankedAt n` (`6 ≤ n`), `narrowSup n = linkedSup n`. -/
theorem narrowSup_eq_linkedSup_of_lamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n) :
    narrowSup n = linkedSup n := by
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨P, v, st, w, rp⟩
    obtain ⟨c, rl⟩ := H P v st w ⟨a, rp⟩
    obtain ⟨b, bc, hb⟩ := le_lam v st rl
    rw [hasRankRaw_unique rp hb]
    have wl := lam_width h6 w
    have w' : RankLinked.Width n (P.map la) := by
      intro r hr
      exact wl r (List.mem_append_right _ hr)
    exact bc.trans (le_linkedSup ⟨P.map la, ⟨lam_linked v, lam_valid v, lam_stable v st, rl⟩, w'⟩)
  · exact (linkedSup_le_isoSup h6).trans (GeminiRankWidthW.isoSup_le_narrowSup n)

/-- Under `LamRankedAt n` (`6 ≤ n`), `isoSup n = narrowSup n`. -/
theorem isoSup_eq_narrowSup_of_lamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n) :
    isoSup n = narrowSup n :=
  le_antisymm (GeminiRankWidthW.isoSup_le_narrowSup n)
    ((narrowSup_eq_linkedSup_of_lamRankedAt h6 H).le.trans (linkedSup_le_isoSup h6))

/-- Under `LamRankedAt n` (`6 ≤ n`), `narrowSup n` is additively principal. -/
theorem narrowSup_principal_of_lamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n) :
    IsPrincipal (· + ·) (narrowSup n) := by
  rw [← isoSup_eq_narrowSup_of_lamRankedAt h6 H]
  exact iso_principal n

/-- Under `LamRankedAt n` (`6 ≤ n`), `narrowSup n` is fixed by `ε_`. -/
theorem narrowSup_epsilon_of_lamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n) :
    ε_ (narrowSup n) = narrowSup n := by
  rw [narrowSup_eq_linkedSup_of_lamRankedAt h6 H]
  exact RankLinked.epsilon_fixed h6

/-- Under `LamRankedAt n` (`6 ≤ n`), `narrowSup n` is closed under `x ↦ x * ω`. -/
theorem narrowSup_mul_omega_of_lamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n)
    {x : O} (hx : x < narrowSup n) : x * ω < narrowSup n := by
  rw [← isoSup_eq_narrowSup_of_lamRankedAt h6 H] at hx ⊢
  exact isoSup_mul_omega h6 hx

/-- Under `LamRanked`, `stableSup = linkedTop`. -/
theorem stableSup_eq_linkedTop_of_lamRanked (H : LamRanked) : stableSup = linkedTop := by
  apply le_antisymm
  · rw [stableSup_eq_iSup_narrowSup]
    apply Ordinal.iSup_le
    intro n
    have h1 : narrowSup n ≤ narrowSup (max n 6) := narrowSup_mono (le_max_left n 6)
    have h2 : narrowSup (max n 6) = linkedSup (max n 6) :=
      narrowSup_eq_linkedSup_of_lamRankedAt (le_max_right n 6) (H.at _)
    exact (h1.trans_eq h2).trans (Ordinal.le_iSup linkedSup (max n 6))
  · exact linkedTop_le_isoTop.trans isoTop_le

/-- Under `LamRanked`, `isoTop = stableSup`. -/
theorem isoTop_eq_stableSup_of_lamRanked (H : LamRanked) : isoTop = stableSup :=
  le_antisymm isoTop_le ((stableSup_eq_linkedTop_of_lamRanked H).le.trans linkedTop_le_isoTop)

/-- Under `LamRanked`, `stableSup` is additively principal. -/
theorem stableSup_principal_of_lamRanked (H : LamRanked) : IsPrincipal (· + ·) stableSup := by
  rw [← isoTop_eq_stableSup_of_lamRanked H]
  exact isoTop_principal

/-- Under `LamRanked`, `stableSup` is fixed by `ε_`. -/
theorem stableSup_epsilon_of_lamRanked (H : LamRanked) : ε_ stableSup = stableSup := by
  rw [stableSup_eq_linkedTop_of_lamRanked H]
  exact epsilon_fixed_linkedTop

/-- Under `LamRanked`, `stableSup` is closed under `x ↦ x * ω`. -/
theorem stableSup_mul_omega_of_lamRanked (H : LamRanked) {x : O} (hx : x < stableSup) :
    x * ω < stableSup := by
  rw [← isoTop_eq_stableSup_of_lamRanked H] at hx ⊢
  exact isoTop_mul_omega hx

/-- Under `LamRanked`, `allRankSup` is additively principal iff `allRankSup = stableSup`. -/
theorem principal_iff_of_lamRanked (H : LamRanked) :
    IsPrincipal (· + ·) allRankSup ↔ allRankSup = stableSup :=
  ⟨BOPath.Interval.collapse, fun e => by rw [e]; exact stableSup_principal_of_lamRanked H⟩

/-- Under `LamRanked`, `ε_ allRankSup = allRankSup ↔ allRankSup = stableSup`. -/
theorem epsilon_iff_of_lamRanked (H : LamRanked) :
    ε_ allRankSup = allRankSup ↔ allRankSup = stableSup := by
  constructor
  · intro e
    apply BOPath.Interval.collapse
    have hpow : (ω : O) ^ allRankSup = allRankSup := by
      have := Ordinal.omega0_opow_epsilon allRankSup
      rwa [e] at this
    exact hpow ▸ isPrincipal_add_omega0_opow allRankSup
  · intro e
    rw [e]
    exact stableSup_epsilon_of_lamRanked H

/-- Under `LamRanked`, `StableReaches n ↔ linkedTop = linkedSup n` for every `6 ≤ n`. -/
theorem stableReaches_iff_linkedTop_eq_of_lamRanked {n : ℕ} (h6 : 6 ≤ n) (H : LamRanked) :
    StableReaches n ↔ linkedTop = linkedSup n := by
  rw [stableReaches_iff_narrowSup_eq, narrowSup_eq_linkedSup_of_lamRankedAt h6 (H.at n),
    stableSup_eq_linkedTop_of_lamRanked H, eq_comm]

/-- `DotRankWidthCompressionCriterion.compression_W` holds under the weaker hypothesis `LamRanked`. -/
theorem compression_W_of_lamRanked {n : ℕ} (h6 : 6 ≤ n) (K : Compression n) (H : LamRanked) :
    stableSup = linkedSup n := by
  rw [stableSup_eq_linkedTop_of_lamRanked H]
  exact le_antisymm (Ordinal.iSup_le (compression_linked h6 K)) (Ordinal.le_iSup linkedSup n)

/-- `DotRankWidthCompressionPaidSim.paid_compression_W` holds under the weaker hypothesis `LamRanked`. -/
theorem paid_compression_W_of_lamRanked {n : ℕ} (K : PaidCompression n) (H : LamRanked) :
    stableSup = linkedSup n := by
  rw [stableSup_eq_linkedTop_of_lamRanked H]
  refine le_antisymm ?_ (Ordinal.le_iSup linkedSup n)
  apply Ordinal.iSup_le
  intro m
  unfold linkedSup
  apply csSup_le'
  rintro a ⟨U, TU, _⟩
  obtain ⟨V, b, S, TV, W, HS, L⟩ := K U a TU
  exact (exact_rank_domination HS TU.rank TV.rank L).trans (le_linkedSup ⟨V, TV, W⟩)

/-! ### 3. Exact semantic completeness of `ResetSim` and comparison of `Compression n` vs `PaidCompression n` -/

/-- Canonical semantic reset-simulation relation: `height P ≤ calls C` on accessible pairs. -/
def resetRel (P C : Pat) : Prop :=
  Acc Reset P ∧ Acc (StepR rawStep) C ∧ height P ≤ calls C

/-- `resetRel` is a valid `ResetSim`. -/
theorem resetRel_sim : ResetSim resetRel := by
  intro P C ⟨aP, aC, hle⟩ Q rQP
  have hlt : height Q < calls C := (height_lt aP rQP).trans_le hle
  rw [calls_eq aC, aC.rank_eq] at hlt
  obtain ⟨⟨D, hDC⟩, hltD⟩ := Ordinal.lt_iSup_iff.mp hlt
  have hle' : height Q ≤ calls D := by
    rw [calls_eq (aC.inv hDC)]
    exact Order.le_of_lt_add_one hltD
  exact ⟨D, TransGen.single hDC, aP.inv rQP, aC.inv hDC, hle'⟩

/-- **Exact semantic completeness of `ResetSim`**: on accessible pairs, `height P ≤ calls C`
if and only if some `ResetSim` relates `P` to `C`. -/
theorem height_le_calls_iff_exists_resetSim {P C : Pat}
    (aP : Acc Reset P) (aC : Acc (StepR rawStep) C) :
    height P ≤ calls C ↔ ∃ S, ResetSim S ∧ S P C :=
  ⟨fun h => ⟨resetRel, resetRel_sim, aP, aC, h⟩,
   fun ⟨_, hS, hPC⟩ => sim_height hS hPC aP aC⟩

/-- On deletion-free stable limit roots above `ε₀` with `ω ^ a = a`, `a ≤ b` is exact for
the existence of a `ResetSim`. -/
theorem rank_le_iff_exists_resetSim {P C : Pat} {a b : O}
    (rP : Root P) (hP : HasRankRaw P a) (lP : Raw.case P = .limit)
    (eP : (ω : O) ^ a = a) (gP : ε₀ < a)
    (rC : Root C) (hC : HasRankRaw C b) (lC : Raw.case C = .limit) :
    a ≤ b ↔ ∃ S, ResetSim S ∧ S P C := by
  have aP : Acc Reset P := (ranked_iff_reset rP.valid).mp ⟨a, hP⟩
  have aC : Acc (StepR rawStep) C := raw_calls_accessible hC
  rw [← height_le_calls_iff_exists_resetSim aP aC,
    fixed_point_height_exact rP hP lP eP gP, calls_exact rC hC lC]

/-- Unconditionally, `Compression n` (`6 ≤ n`) implies `linkedTop = linkedSup n`. -/
theorem compression_implies_linkedTop_eq {n : ℕ} (h6 : 6 ≤ n) (K : Compression n) :
    linkedTop = linkedSup n :=
  le_antisymm (Ordinal.iSup_le (compression_linked h6 K)) (Ordinal.le_iSup linkedSup n)

/-- Canonical semantic paid-simulation relation (self-contained for repo-only compilation). -/
private def paidRel (P C : Pat) : Prop :=
  Ranked P ∧ Ranked C ∧ value P ≤ value C

private theorem paidRel_sim : PaidSim paidRel := by
  intro P C ⟨⟨a, hP⟩, ⟨b, hC⟩, hle⟩ Q hQP
  obtain ⟨q, hQ⟩ := paid_ranked_endpoint hQP ⟨a, hP⟩
  have hqa : q < a := paid_strict hP hQ hQP
  have hqb : q < b := hqa.trans_le (by rwa [value_eq hP, value_eq hC] at hle)
  rw [rank_weighted hC] at hqb
  obtain ⟨⟨K, hKC⟩, hltK⟩ := Ordinal.lt_iSup_iff.mp hqb
  obtain ⟨k, hK⟩ := paid_ranked_endpoint hKC ⟨b, hC⟩
  have hqk : q ≤ k := by
    rw [value_eq hK] at hltK
    exact Order.le_of_lt_add_one hltK
  exact ⟨K, K, hKC, Reaches.refl K, ⟨q, hQ⟩, ⟨k, hK⟩, by rwa [value_eq hQ, value_eq hK]⟩

/-- Unconditionally, `linkedTop = linkedSup n` implies `PaidCompression n`. -/
theorem paidCompression_of_linkedTop_eq {n : ℕ} (heq : linkedTop = linkedSup n) :
    PaidCompression n := by
  intro U a TU
  have hm : a ∈ RankLinked.ranks (maxWidth U + 6) :=
    ⟨U, TU, fun r hr => (le_maxWidth hr).trans (by omega)⟩
  obtain ⟨c, hc, hac, _⟩ := RankLinked.next_eps (by omega : 6 ≤ maxWidth U + 6) hm
  have hc_le : c ≤ linkedSup n := by
    rw [← heq]
    exact (le_linkedSup hc).trans (Ordinal.le_iSup linkedSup (maxWidth U + 6))
  have ha_lt : a < linkedSup n := hac.trans_le hc_le
  obtain ⟨b, ⟨V, TV, WV⟩, hab⟩ := exists_lt_of_lt_csSup' ha_lt
  refine ⟨V, b, paidRel, TV, WV, paidRel_sim, ⟨a, TU.rank⟩, ⟨b, TV.rank⟩, ?_⟩
  rw [value_eq TU.rank, value_eq TV.rank]
  exact hab.le

/-- Unconditionally, for `6 ≤ n`, `Compression n` implies `PaidCompression n`. -/
theorem compression_implies_paidCompression {n : ℕ} (h6 : 6 ≤ n) (K : Compression n) :
    PaidCompression n :=
  paidCompression_of_linkedTop_eq (compression_implies_linkedTop_eq h6 K)

/-- Cofinality of deletion-free limit linked tapes of width `≤ n` in `linkedSup n`. -/
def RootLinkedCofinal (n : ℕ) : Prop :=
  ∀ x < linkedSup n, ∃ V b, Tape V b ∧ RankLinked.Width n V ∧
    Root (stem ++ V) ∧ Raw.case (stem ++ V) = .limit ∧ x < b

/-- `Compression n` restricted to deletion-free source tapes `Root (stem ++ U)`. -/
def RootCompression (n : ℕ) : Prop :=
  ∀ U a, Tape U a → Root (stem ++ U) → (ω : O) ^ a = a → ε₀ < a →
    ∃ (V : Pat) (b : O) (S : Pat → Pat → Prop), Tape V b ∧ RankLinked.Width n V ∧
      Root (stem ++ V) ∧ Raw.case (stem ++ V) = .limit ∧ ResetSim S ∧ S (stem ++ U) (stem ++ V)

/-- Conditional semantic converse for `ResetSim` compression: if `linkedTop = linkedSup n` (`6 ≤ n`)
and deletion-free limit linked tapes of width `≤ n` are cofinal in `linkedSup n`, then
`RootCompression n` holds via the semantic relation `resetRel`. -/
theorem rootCompression_of_linkedTop_eq {n : ℕ} (h6 : 6 ≤ n)
    (heq : linkedTop = linkedSup n) (hcof : RootLinkedCofinal n) :
    RootCompression n := by
  intro U a TU rU _ _
  have hm : a ∈ RankLinked.ranks (maxWidth U + 6) :=
    ⟨U, TU, fun r hr => (le_maxWidth hr).trans (by omega)⟩
  obtain ⟨c, hc, hac, _⟩ := RankLinked.next_eps (by omega : 6 ≤ maxWidth U + 6) hm
  have ha_lt : a < linkedSup n :=
    hac.trans_le ((le_linkedSup hc).trans ((Ordinal.le_iSup linkedSup _).trans_eq heq))
  have hω_lt : (ω : O) < linkedSup n := by
    have hε0 : ε₀ < linkedSup n :=
      BOPath.Series.core_large.trans_le (le_linkedSup (RankLinked.core_mem h6))
    have hω_ε0 : (ω : O) < ε₀ := by
      have hpow : (ω : O) ^ ε₀ = ε₀ := Ordinal.omega0_opow_epsilon 0
      have h1 : (1 : O) < ε₀ := OpusRankWidthMove.one_lt_eps hpow
      have h2 := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
      simpa [hpow] using h2
    exact hω_ε0.trans hε0
  have hprin : IsPrincipal (· + ·) (linkedSup n) := by
    have hε := RankLinked.epsilon_fixed h6
    have hpow : (ω : O) ^ (linkedSup n) = linkedSup n := by
      have := Ordinal.omega0_opow_epsilon (linkedSup n)
      rwa [hε] at this
    exact hpow ▸ isPrincipal_add_omega0_opow (linkedSup n)
  have hcalls_lt : calls (stem ++ U) < linkedSup n :=
    (calls_bound rU TU.rank).trans (hprin ha_lt hω_lt)
  have hht_lt : height (stem ++ U) < linkedSup n :=
    (height_le_calls TU.valid TU.rank).trans_lt hcalls_lt
  obtain ⟨V, b, TV, WV, rV, lV, hltb⟩ := hcof (height (stem ++ U)) hht_lt
  have hle : height (stem ++ U) ≤ calls (stem ++ V) := by
    rw [calls_exact rV TV.rank lV]
    exact hltb.le
  exact ⟨V, b, resetRel, TV, WV, rV, lV, resetRel_sim,
    (ranked_iff_reset TU.valid).mp ⟨a, TU.rank⟩, raw_calls_accessible TV.rank, hle⟩

end

#print axioms narrowRanks_add_isoRanks
#print axioms narrowSup_add_isoSup_lt
#print axioms narrowSup_add_linkedSup_lt
#print axioms narrowRanks_add_isoSup_le
#print axioms narrowRanks_add_linkedSup_le
#print axioms narrowSup_mod_isoSup
#print axioms narrowSup_eq_isoSup_mul_div
#print axioms narrowSup_mod_linkedSup
#print axioms narrowSup_eq_linkedSup_mul_div
#print axioms stableSup_mod_isoTop
#print axioms stableSup_eq_isoTop_mul_div
#print axioms stableSup_mod_linkedTop
#print axioms stableSup_eq_linkedTop_mul_div
#print axioms isoTop_eq_iSup_isoSup
#print axioms isoTop_principal
#print axioms isoTop_mul_omega
#print axioms narrowSup_eq_linkedSup_of_lamRankedAt
#print axioms isoSup_eq_narrowSup_of_lamRankedAt
#print axioms narrowSup_principal_of_lamRankedAt
#print axioms narrowSup_epsilon_of_lamRankedAt
#print axioms narrowSup_mul_omega_of_lamRankedAt
#print axioms stableSup_eq_linkedTop_of_lamRanked
#print axioms isoTop_eq_stableSup_of_lamRanked
#print axioms stableSup_principal_of_lamRanked
#print axioms stableSup_epsilon_of_lamRanked
#print axioms stableSup_mul_omega_of_lamRanked
#print axioms principal_iff_of_lamRanked
#print axioms epsilon_iff_of_lamRanked
#print axioms stableReaches_iff_linkedTop_eq_of_lamRanked
#print axioms compression_W_of_lamRanked
#print axioms paid_compression_W_of_lamRanked
#print axioms resetRel_sim
#print axioms height_le_calls_iff_exists_resetSim
#print axioms rank_le_iff_exists_resetSim
#print axioms compression_implies_linkedTop_eq
#print axioms paidCompression_of_linkedTop_eq
#print axioms compression_implies_paidCompression
#print axioms rootCompression_of_linkedTop_eq

end LogicUnity.CrossRepo.GeminiRankWidthWLamReset
