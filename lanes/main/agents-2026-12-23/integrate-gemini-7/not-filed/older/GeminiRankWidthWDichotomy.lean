import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse
import LogicUnity.CrossRepo.DotRankWidthCompressionCriterion
import LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim

/-!
# RANK (W): Exact `narrowSup n = linkedSup n` vs. Unranked `lam`-Image Dichotomy,
Multiplicative `× 2` Gap Jump, Unconditional `linkedTop` Kernel Fixity, and Limit-Ordinal Closure

Target: `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 (RANK `(W)`, components 4, 6, 8).

Sections:
1. Unconditional limit-ordinality of `narrowSup n` (`5 ≤ n`) and `stableSup`, width-5 `ω`-divisibility,
   and exact multiplicative `× 2` gap equivalences (`B < A ↔ B * 2 ≤ A`) for `(isoSup n, narrowSup n)`
   (`5 ≤ n`), `(linkedSup n, narrowSup n)` (`6 ≤ n`), `(isoTop, stableSup)`, and `(linkedTop, stableSup)`.
2. Unconditional unranked `lam`-image witnesses (`linkedSup n < rank P → ¬ Ranked (lam P)` and
   `linkedTop < rank P → ¬ Ranked (lam P)`), plus exact unconditional dichotomies at every width
   `n ≥ 6` and globally: either `narrowSup n = linkedSup n` (resp. `stableSup = linkedTop`) or
   `linkedSup n * 2 ≤ narrowSup n` (resp. `linkedTop * 2 ≤ stableSup`) together with an infinite
   injective family of valid, stable, linked width-`≤ n` tapes that are all unranked.
3. Unconditional `Kernel.fixed` on `linkedTop` for every bounded-width supported normal function
   `Kernel T F`, plus `LamRankedAt n` / `LamRanked` generalizations of `Kernel.narrow_fixed`,
   `Kernel.stable_fixed`, and `Kernel.fixed_iff`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthWDichotomy

open Relation Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open LogicUnity.Lanes.AstraA2
open RawMacroLeaves (Ranked)
open RawNumericLeaves (value value_eq)
open RawPaidHeight (PaidEnd rank_weighted paid_ranked_endpoint raw_rank_compresses)
open RawRankCutCertificates RawIsolatedProduct RawFrozenSuffixCopy
open BOPath BOPath.Above BOPath.Above.Product
open BOPath.Projection (stableSup)
open JointPinsFullDemandReduction (allRankSup)
open RoadRankB RoadRankC ClaudeRank2Linked ClaudeRank2Sum RankLinked
open OpusRankWidthMove (Wide)
open GeminiRankWidthW GeminiRankIsolatedWidthCollapse
open DotRankWidthCompressionCriterion DotRankWidthCompressionPaidSim

noncomputable section
private abbrev O := Ordinal.{0}

/-! ### Private self-contained divisibility & closure helpers (for standalone repo compilation) -/

private theorem one_lt_omega0 : (1 : O) < ω := by
  simp

private theorem isSuccLimit_of_add_one_lt {A : O} (hne : A ≠ 0) (h : ∀ x < A, x + 1 < A) :
    Order.IsSuccLimit A :=
  Ordinal.isSuccLimit_iff.mpr ⟨hne, fun x hx => hx.2 (lt_add_one x) (h x hx.lt)⟩

private theorem narrowRanks_add_isoRanks' {n : ℕ} {a b : O}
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

private theorem narrowSup_add_isoSup_lt' {n : ℕ} {x y : O}
    (hx : x < narrowSup n) (hy : y < isoSup n) : x + y < narrowSup n := by
  obtain ⟨a, ha, xa⟩ := exists_lt_of_lt_csSup' hx
  obtain ⟨b, hb, yb⟩ := exists_lt_of_lt_csSup' hy
  have top : a + b ≤ narrowSup n :=
    le_csSup ⟨_, narrow_upper n⟩ (narrowRanks_add_isoRanks' ha hb)
  calc x + y ≤ a + y := add_le_add xa.le le_rfl
    _ < a + b := (add_lt_add_iff_left a).mpr yb
    _ ≤ narrowSup n := top

private theorem mod_eq_zero_of_add_lt' {A B : O} (hB : Order.IsSuccLimit B)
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

private theorem isoSup_isSuccLimit' {n : ℕ} (h5 : 5 ≤ n) : Order.IsSuccLimit (isoSup n) := by
  have hω : (ω : O) ≤ isoSup n := isoSup_five ▸ isoSup_mono h5
  exact isSuccLimit_of_add_one_lt (omega0_pos.trans_le hω).ne'
    (fun x hx => iso_add hx (one_lt_omega0.trans_le hω))

private theorem linkedSup_isSuccLimit' {n : ℕ} (h6 : 6 ≤ n) : Order.IsSuccLimit (linkedSup n) := by
  have hε : ε_ (linkedSup n) = linkedSup n := RankLinked.epsilon_fixed h6
  have h1 : (1 : O) < linkedSup n := RankWidth.threshold.mpr h6
  have hprin : IsPrincipal (· + ·) (linkedSup n) := by
    have hpow : (ω : O) ^ (linkedSup n) = linkedSup n := by
      have := Ordinal.omega0_opow_epsilon (linkedSup n)
      rwa [hε] at this
    exact hpow ▸ isPrincipal_add_omega0_opow (linkedSup n)
  exact isSuccLimit_of_add_one_lt (zero_lt_one.trans h1).ne' (fun x hx => hprin hx h1)

private theorem isoTop_eq_iSup_isoSup' : isoTop = ⨆ n : ℕ, isoSup n := by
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

private theorem isoTop_add' {x y : O} (hx : x < isoTop) (hy : y < isoTop) : x + y < isoTop := by
  obtain ⟨a, ⟨D', iso', v', s', r'⟩, xa⟩ := exists_lt_of_lt_csSup' hx
  obtain ⟨b, ⟨D, iso, v, s, r⟩, yb⟩ := exists_lt_of_lt_csSup' hy
  obtain ⟨vt, stt, rt⟩ := ClaudeRank2Sum.attach v' s' r' iso v s r
  rw [ClaudeRank2Sum.inflate_base] at vt stt rt
  have top : a + b ≤ isoTop :=
    le_csSup ⟨_, isoAll_upper⟩ ⟨_, isolated_append iso' (lift_isolated iso _), vt, stt, rt⟩
  calc x + y ≤ a + y := add_le_add xa.le le_rfl
    _ < a + b := (add_lt_add_iff_left a).mpr yb
    _ ≤ isoTop := top

private theorem isoTop_isSuccLimit' : Order.IsSuccLimit isoTop := by
  have hω : (ω : O) ≤ isoTop := by
    rw [isoTop_eq_iSup_isoSup', ← isoSup_five]
    exact Ordinal.le_iSup isoSup 5
  exact isSuccLimit_of_add_one_lt (omega0_pos.trans_le hω).ne'
    (fun x hx => isoTop_add' hx (one_lt_omega0.trans_le hω))

private theorem linkedTop_isSuccLimit' : Order.IsSuccLimit linkedTop := by
  have h1 : (1 : O) < linkedTop :=
    (RankWidth.threshold.mpr (le_refl 6)).trans_le (Ordinal.le_iSup linkedSup 6)
  exact isSuccLimit_of_add_one_lt (zero_lt_one.trans h1).ne'
    (fun x hx => linkedTop_principal hx h1)

private theorem linkedTop_le_isoTop' : linkedTop ≤ isoTop := by
  rw [isoTop_eq_iSup_isoSup']
  apply Ordinal.iSup_le
  intro n
  by_cases h6 : 6 ≤ n
  · exact (linkedSup_le_isoSup h6).trans (Ordinal.le_iSup isoSup n)
  · have hlt : n < 6 := by omega
    rw [RankWidth.below_six hlt]
    have hω : (ω : O) ≤ isoSup 5 := by rw [isoSup_five]
    exact (one_lt_omega0.le.trans hω).trans (Ordinal.le_iSup isoSup 5)

/-! ### 1. Unconditional limit-ordinality and multiplicative `× 2` gap equivalences -/

/-- General ordinal gap jump: if `0 < B` and `B` divides `A` on the left (`A % B = 0`),
then `B < A` is equivalent to `B * 2 ≤ A`. -/
theorem lt_iff_mul_two_le_of_mod_zero {A B : O} (hB : 0 < B) (hmod : A % B = 0) :
    B < A ↔ B * 2 ≤ A := by
  have hmul : B * (A / B) = A := by
    have h := Ordinal.div_add_mod A B
    rwa [hmod, add_zero] at h
  constructor
  · intro hlt
    have h2 : (2 : O) ≤ A / B := by
      by_contra! hlt2
      have hle1 : A / B ≤ 1 := by
        have h11 : (2 : O) = 1 + 1 := by norm_num
        rw [h11] at hlt2
        exact Order.le_of_lt_add_one hlt2
      have hle : A ≤ B := by
        calc A = B * (A / B) := hmul.symm
          _ ≤ B * 1 := mul_le_mul_right hle1 B
          _ = B := mul_one B
      exact hlt.not_ge hle
    exact (mul_le_mul_right h2 B).trans_eq hmul
  · intro hge
    have h12 : (1 : O) < 2 := by norm_num
    have hlt2 : B < B * 2 := by
      simpa [mul_one] using (mul_lt_mul_of_pos_left h12 hB)
    exact hlt2.trans_le hge

/-- Unconditionally, `narrowSup n` is a limit ordinal for every `5 ≤ n`. -/
theorem narrowSup_isSuccLimit {n : ℕ} (h5 : 5 ≤ n) : Order.IsSuccLimit (narrowSup n) := by
  have hω : (ω : O) ≤ isoSup n := isoSup_five ▸ isoSup_mono h5
  have hpos : (0 : O) < narrowSup n :=
    omega0_pos.trans_le (hω.trans (GeminiRankWidthW.isoSup_le_narrowSup n))
  exact isSuccLimit_of_add_one_lt hpos.ne'
    (fun x hx => narrowSup_add_isoSup_lt' hx (one_lt_omega0.trans_le hω))

/-- Unconditionally, `stableSup` is a limit ordinal. -/
theorem stableSup_isSuccLimit : Order.IsSuccLimit stableSup := by
  have hω : (ω : O) ≤ isoTop := by
    rw [isoTop_eq_iSup_isoSup', ← isoSup_five]
    exact Ordinal.le_iSup isoSup 5
  have hpos : (0 : O) < stableSup := omega0_pos.trans_le (hω.trans isoTop_le)
  exact isSuccLimit_of_add_one_lt hpos.ne'
    (fun x hx => stable_add_iso hx (one_lt_omega0.trans_le hω))

/-- Unconditionally at width 5, `ω` divides `narrowSup 5` on the left. -/
theorem narrowSup_five_mod_omega : narrowSup 5 % ω = 0 := by
  rw [← isoSup_five]
  exact mod_eq_zero_of_add_lt' (isoSup_isSuccLimit' (le_refl 5))
    (fun _ hx _ hy => narrowSup_add_isoSup_lt' hx hy)

theorem narrowSup_five_eq_omega_mul_div : ω * (narrowSup 5 / ω) = narrowSup 5 := by
  have h := Ordinal.div_add_mod (narrowSup 5) ω
  rwa [narrowSup_five_mod_omega, add_zero] at h

/-- Unconditional multiplicative `× 2` gap equivalence for `isoSup n` vs. `narrowSup n` (`5 ≤ n`). -/
theorem isoSup_lt_narrowSup_iff_mul_two {n : ℕ} (h5 : 5 ≤ n) :
    isoSup n < narrowSup n ↔ isoSup n * 2 ≤ narrowSup n :=
  lt_iff_mul_two_le_of_mod_zero (isoSup_isSuccLimit' h5).pos
    (mod_eq_zero_of_add_lt' (isoSup_isSuccLimit' h5)
      (fun _ hx _ hy => narrowSup_add_isoSup_lt' hx hy))

/-- Unconditional multiplicative `× 2` gap equivalence for `linkedSup n` vs. `narrowSup n` (`6 ≤ n`). -/
theorem linkedSup_lt_narrowSup_iff_mul_two {n : ℕ} (h6 : 6 ≤ n) :
    linkedSup n < narrowSup n ↔ linkedSup n * 2 ≤ narrowSup n :=
  lt_iff_mul_two_le_of_mod_zero (linkedSup_isSuccLimit' h6).pos
    (mod_eq_zero_of_add_lt' (linkedSup_isSuccLimit' h6)
      (fun _ hx _ hy => narrowSup_add_isoSup_lt' hx (hy.trans_le (linkedSup_le_isoSup h6))))

/-- Unconditional multiplicative `× 2` gap equivalence for `isoTop` vs. `stableSup`. -/
theorem isoTop_lt_stableSup_iff_mul_two :
    isoTop < stableSup ↔ isoTop * 2 ≤ stableSup :=
  lt_iff_mul_two_le_of_mod_zero isoTop_isSuccLimit'.pos
    (mod_eq_zero_of_add_lt' isoTop_isSuccLimit' (fun _ hx _ hy => stable_add_iso hx hy))

/-- Unconditional multiplicative `× 2` gap equivalence for `linkedTop` vs. `stableSup`. -/
theorem linkedTop_lt_stableSup_iff_mul_two :
    linkedTop < stableSup ↔ linkedTop * 2 ≤ stableSup :=
  lt_iff_mul_two_le_of_mod_zero linkedTop_isSuccLimit'.pos
    (mod_eq_zero_of_add_lt' linkedTop_isSuccLimit'
      (fun _ hx _ hy => stable_add_iso hx (hy.trans_le linkedTop_le_isoTop')))

/-! ### 2. Unranked `lam`-images and exact unconditional dichotomies -/

/-- Unconditionally, for `6 ≤ n`, any valid stable width-`≤ n` tape `P` with rank strictly
above `linkedSup n` has an unranked linked image `¬ Ranked (lam P)`. -/
theorem unranked_lam_of_gt_linkedSup {n : ℕ} (h6 : 6 ≤ n) {P : Pat} {a : O}
    (v : Valid P) (st : Stable P) (w : ∀ r ∈ P, r.1.length ≤ n)
    (rp : HasRankRaw P a) (hlt : linkedSup n < a) :
    ¬ Ranked (lam P) := by
  rintro ⟨c, rl⟩
  obtain ⟨b, bc, hb⟩ := le_lam v st rl
  rw [hasRankRaw_unique rp hb] at hlt
  have wl := lam_width h6 w
  have w' : RankLinked.Width n (P.map la) := fun r hr => wl r (List.mem_append_right _ hr)
  have hc_le : c ≤ linkedSup n :=
    le_linkedSup ⟨P.map la, ⟨lam_linked v, lam_valid v, lam_stable v st, rl⟩, w'⟩
  exact hlt.not_ge (bc.trans hc_le)

/-- Unconditionally, any valid stable tape `P` with rank strictly above `linkedTop` has an
unranked linked image `¬ Ranked (lam P)`. -/
theorem unranked_lam_of_gt_linkedTop {P : Pat} {a : O}
    (v : Valid P) (st : Stable P) (rp : HasRankRaw P a) (hlt : linkedTop < a) :
    ¬ Ranked (lam P) := by
  let n := max (maxWidth P) 6
  have h6 : 6 ≤ n := le_max_right _ _
  have w : ∀ r ∈ P, r.1.length ≤ n := fun r hr => (le_maxWidth hr).trans (le_max_left _ _)
  exact unranked_lam_of_gt_linkedSup h6 v st w rp
    ((Ordinal.le_iSup linkedSup n).trans_lt hlt)

/-- Iterated inflation of `P` by an isolated tape `D`: appends `k` copies of `D` above `P`. -/
def iterInflate (P D : Pat) : ℕ → Pat
  | 0 => P
  | k + 1 => inflate (iterInflate P D k) D

private theorem iterInflate_length (P D : Pat) (k : ℕ) :
    (iterInflate P D k).length = P.length + k * D.length := by
  induction k with
  | zero => simp [iterInflate]
  | succ k ih =>
    simp [iterInflate, inflate, Lift, ih, Nat.succ_mul]
    omega

private theorem iterInflate_props {n : ℕ} {P D : Pat} {a b : O}
    (vP : Valid P) (sP : Stable P) (wP : ∀ r ∈ P, r.1.length ≤ n) (rP : HasRankRaw P a)
    (iso : Isolated D) (vD : Valid (base ++ D)) (sD : Stable (base ++ D))
    (wD : ∀ r ∈ base ++ D, r.1.length ≤ n) (rD : HasRankRaw (base ++ D) b) (k : ℕ) :
    Valid (iterInflate P D k) ∧ Stable (iterInflate P D k) ∧
      (∀ r ∈ iterInflate P D k, r.1.length ≤ n) ∧
      HasRankRaw (iterInflate P D k) (a + b * k) := by
  induction k with
  | zero =>
    exact ⟨vP, sP, wP, by simpa [iterInflate] using rP⟩
  | succ k ih =>
    obtain ⟨vk, sk, wk, rk⟩ := ih
    obtain ⟨v', s', r'⟩ := ClaudeRank2Sum.attach vk sk rk iso vD sD rD
    refine ⟨v', s', ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact wk r h
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        simpa [mapRow] using wD s (List.mem_append_right _ hs)
    · have hadd : a + b * (k : O) + b = a + b * ((k + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
      rwa [hadd] at r'

private theorem exists_pos_iso_five :
    ∃ D b, Isolated D ∧ Valid (base ++ D) ∧ Stable (base ++ D) ∧
      (∀ r ∈ base ++ D, r.1.length ≤ 5) ∧ HasRankRaw (base ++ D) b ∧ 0 < D.length := by
  have hpos : (0 : O) < isoSup 5 := isoSup_five ▸ omega0_pos
  obtain ⟨b, ⟨D, iso, v, st, wd, rb⟩, hb0⟩ := exists_lt_of_lt_csSup' hpos
  have hne : D ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at rb
    have h0 : b = 0 := hasRankRaw_unique rb (HasRankRaw.zero (by decide))
    exact hb0.ne' h0
  exact ⟨D, b, iso, v, st, wd, rb, List.length_pos_of_ne_nil hne⟩

/-- **Exact unconditional dichotomy at every width `n ≥ 6`**:
either `narrowSup n = linkedSup n` (so `narrowSup n = isoSup n` and all linked closure laws apply),
or `linkedSup n * 2 ≤ narrowSup n` and there is an infinite injective family of valid, stable,
linked width-`≤ n` tapes that are all unranked. -/
theorem narrowSup_eq_or_unranked_linked {n : ℕ} (h6 : 6 ≤ n) :
    narrowSup n = linkedSup n ∨
      (linkedSup n * 2 ≤ narrowSup n ∧
        ∃ f : ℕ → Pat, Function.Injective f ∧
          ∀ k, Linked (f k) ∧ Valid (stem ++ f k) ∧ Stable (stem ++ f k) ∧
            RankLinked.Width n (f k) ∧ ¬ Ranked (stem ++ f k)) := by
  by_cases heq : narrowSup n = linkedSup n
  · exact Or.inl heq
  · right
    have hlt : linkedSup n < narrowSup n :=
      lt_of_le_of_ne (RankLinked.linked_le h6) (Ne.symm heq)
    refine ⟨(linkedSup_lt_narrowSup_iff_mul_two h6).mp hlt, ?_⟩
    obtain ⟨a, ⟨P, vP, sP, wP, rP⟩, ha⟩ := exists_lt_of_lt_csSup' hlt
    obtain ⟨D, b, iso, vD, sD, wD5, rD, hDpos⟩ := exists_pos_iso_five
    have wD : ∀ r ∈ base ++ D, r.1.length ≤ n := fun r hr => (wD5 r hr).trans (by omega)
    refine ⟨fun k => (iterInflate P D k).map la, ?_, ?_⟩
    · intro k1 k2 h
      have hlen : (iterInflate P D k1).length = (iterInflate P D k2).length := by
        have := congrArg List.length h
        simpa [List.length_map] using this
      rw [iterInflate_length, iterInflate_length] at hlen
      exact Nat.eq_of_mul_eq_mul_right hDpos (Nat.add_left_cancel hlen)
    · intro k
      obtain ⟨vk, sk, wk, rk⟩ := iterInflate_props vP sP wP rP iso vD sD wD rD k
      have hlt_k : linkedSup n < a + b * (k : O) := ha.trans_le le_self_add
      have wlk := lam_width h6 wk
      refine ⟨lam_linked vk, lam_valid vk, lam_stable vk sk,
        fun r hr => wlk r (List.mem_append_right _ hr),
        unranked_lam_of_gt_linkedSup h6 vk sk wk rk hlt_k⟩

/-- **Exact unconditional global dichotomy**:
either `stableSup = linkedTop` (so `stableSup = isoTop` and all linked closure laws apply),
or `linkedTop * 2 ≤ stableSup` and there is an infinite injective family of valid, stable,
linked tapes that are all unranked. -/
theorem stableSup_eq_or_unranked_linked :
    stableSup = linkedTop ∨
      (linkedTop * 2 ≤ stableSup ∧
        ∃ f : ℕ → Pat, Function.Injective f ∧
          ∀ k, Linked (f k) ∧ Valid (stem ++ f k) ∧ Stable (stem ++ f k) ∧
            ¬ Ranked (stem ++ f k)) := by
  by_cases heq : stableSup = linkedTop
  · exact Or.inl heq
  · right
    have hle : linkedTop ≤ stableSup := linkedTop_le_isoTop'.trans isoTop_le
    have hlt : linkedTop < stableSup := lt_of_le_of_ne hle (Ne.symm heq)
    refine ⟨linkedTop_lt_stableSup_iff_mul_two.mp hlt, ?_⟩
    obtain ⟨_, ⟨⟨P, vP, sP, ⟨a, rP⟩⟩, rfl⟩, ha⟩ := exists_lt_of_lt_csSup' hlt
    rw [value_eq rP] at ha
    obtain ⟨D, b, iso, vD, sD, wD5, rD, hDpos⟩ := exists_pos_iso_five
    let n := max (maxWidth P) 6
    have wP : ∀ r ∈ P, r.1.length ≤ n := fun r hr => (le_maxWidth hr).trans (le_max_left _ _)
    have wD : ∀ r ∈ base ++ D, r.1.length ≤ n :=
      fun r hr => (wD5 r hr).trans ((by omega : 5 ≤ 6).trans (le_max_right _ _))
    refine ⟨fun k => (iterInflate P D k).map la, ?_, ?_⟩
    · intro k1 k2 h
      have hlen : (iterInflate P D k1).length = (iterInflate P D k2).length := by
        have := congrArg List.length h
        simpa [List.length_map] using this
      rw [iterInflate_length, iterInflate_length] at hlen
      exact Nat.eq_of_mul_eq_mul_right hDpos (Nat.add_left_cancel hlen)
    · intro k
      obtain ⟨vk, sk, _, rk⟩ := iterInflate_props vP sP wP rP iso vD sD wD rD k
      have hlt_k : linkedTop < a + b * (k : O) := ha.trans_le le_self_add
      exact ⟨lam_linked vk, lam_valid vk, lam_stable vk sk,
        unranked_lam_of_gt_linkedTop vk sk rk hlt_k⟩

/-- Exact characterization of strict gap `linkedSup n < narrowSup n` (`6 ≤ n`). -/
theorem linkedSup_lt_narrowSup_iff_exists_unranked_lam {n : ℕ} (h6 : 6 ≤ n) :
    linkedSup n < narrowSup n ↔
      ∃ P a, Valid P ∧ Stable P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧
        HasRankRaw P a ∧ linkedSup n < a ∧ ¬ Ranked (lam P) := by
  constructor
  · intro hlt
    obtain ⟨a, ⟨P, vP, sP, wP, rP⟩, ha⟩ := exists_lt_of_lt_csSup' hlt
    exact ⟨P, a, vP, sP, wP, rP, ha, unranked_lam_of_gt_linkedSup h6 vP sP wP rP ha⟩
  · rintro ⟨P, a, vP, sP, wP, rP, ha, _⟩
    exact ha.trans_le (le_csSup ⟨_, narrow_upper n⟩ ⟨P, vP, sP, wP, rP⟩)

/-! ### 3. Unconditional `Kernel.fixed` on `linkedTop` and `LamRanked` kernel fixity -/

/-- Unconditionally (no `LinkedRanked` or `LamRanked`), every bounded-width supported normal
function `Kernel T F` fixes `linkedTop`. -/
theorem kernel_linkedTop_fixed {m : ℕ} {T : ℕ → Pat} {F : O → O}
    (s : Kernel T F) (wT : Wide m T) :
    F linkedTop = linkedTop := by
  refine le_antisymm ?_ s.normal.strictMono.le_apply
  unfold linkedTop
  rw [s.normal.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro i
  let k := i + m + 6
  have hk6 : 6 ≤ k := by omega
  have wTk : Wide k T := fun j t ht => (wT j t ht).trans (by omega)
  have e := s.fixed hk6 wTk
  exact ((s.normal.monotone (RankLinked.linked_mono (show i ≤ k by omega))).trans_eq e).trans
    (Ordinal.le_iSup linkedSup k)

/-- Rank preservation along `ClaudeRank2Linked.lam` at width `≤ n`. -/
def LamRankedAt (n : ℕ) : Prop :=
  ∀ P, Valid P → Stable P → (∀ r ∈ P, r.1.length ≤ n) → Ranked P → Ranked (lam P)

/-- Global rank preservation along `ClaudeRank2Linked.lam`. -/
def LamRanked : Prop :=
  ∀ P, Valid P → Stable P → Ranked P → Ranked (lam P)

private theorem narrowSup_eq_linkedSup_of_lamRankedAt' {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n) :
    narrowSup n = linkedSup n := by
  rcases narrowSup_eq_or_unranked_linked h6 with heq | ⟨hlt2, _⟩
  · exact heq
  · have hlt : linkedSup n < narrowSup n := (linkedSup_lt_narrowSup_iff_mul_two h6).mpr hlt2
    obtain ⟨P, a, vP, sP, wP, rP, _, hunr⟩ :=
      (linkedSup_lt_narrowSup_iff_exists_unranked_lam h6).mp hlt
    exact (hunr (H P vP sP wP ⟨a, rP⟩)).elim

private theorem stableSup_eq_linkedTop_of_lamRanked' (H : LamRanked) :
    stableSup = linkedTop := by
  rcases stableSup_eq_or_unranked_linked with heq | ⟨hlt2, _⟩
  · exact heq
  · have hlt : linkedTop < stableSup := linkedTop_lt_stableSup_iff_mul_two.mpr hlt2
    obtain ⟨_, ⟨⟨P, vP, sP, ⟨a, rP⟩⟩, rfl⟩, ha⟩ := exists_lt_of_lt_csSup' hlt
    rw [value_eq rP] at ha
    exact (unranked_lam_of_gt_linkedTop vP sP rP ha (H P vP sP ⟨a, rP⟩)).elim

/-- Under `LamRankedAt n` (`6 ≤ n`), every width-`≤ n` supported normal function `Kernel T F`
fixes `narrowSup n`. -/
theorem kernel_narrowSup_fixed_of_lamRankedAt {n : ℕ} (h6 : 6 ≤ n) (H : LamRankedAt n)
    {T : ℕ → Pat} {F : O → O} (s : Kernel T F) (wT : Wide n T) :
    F (narrowSup n) = narrowSup n := by
  rw [narrowSup_eq_linkedSup_of_lamRankedAt' h6 H]
  exact s.fixed h6 wT

/-- Under `LamRanked`, every bounded-width supported normal function `Kernel T F` fixes `stableSup`. -/
theorem kernel_stableSup_fixed_of_lamRanked (H : LamRanked)
    {m : ℕ} {T : ℕ → Pat} {F : O → O} (s : Kernel T F) (wT : Wide m T) :
    F stableSup = stableSup := by
  rw [stableSup_eq_linkedTop_of_lamRanked' H]
  exact kernel_linkedTop_fixed s wT

/-- Under `LamRanked`, `F allRankSup = allRankSup ↔ allRankSup = stableSup` for every
bounded-width supported normal function `Kernel T F`. -/
theorem kernel_fixed_iff_of_lamRanked (H : LamRanked)
    {m : ℕ} {T : ℕ → Pat} {F : O → O} (s : Kernel T F) (wT : Wide m T) :
    F allRankSup = allRankSup ↔ allRankSup = stableSup :=
  ⟨s.collapse, fun e => by rw [e]; exact kernel_stableSup_fixed_of_lamRanked H s wT⟩

end

#print axioms lt_iff_mul_two_le_of_mod_zero
#print axioms narrowSup_isSuccLimit
#print axioms stableSup_isSuccLimit
#print axioms narrowSup_five_mod_omega
#print axioms narrowSup_five_eq_omega_mul_div
#print axioms isoSup_lt_narrowSup_iff_mul_two
#print axioms linkedSup_lt_narrowSup_iff_mul_two
#print axioms isoTop_lt_stableSup_iff_mul_two
#print axioms linkedTop_lt_stableSup_iff_mul_two
#print axioms unranked_lam_of_gt_linkedSup
#print axioms unranked_lam_of_gt_linkedTop
#print axioms narrowSup_eq_or_unranked_linked
#print axioms stableSup_eq_or_unranked_linked
#print axioms linkedSup_lt_narrowSup_iff_exists_unranked_lam
#print axioms kernel_linkedTop_fixed
#print axioms kernel_narrowSup_fixed_of_lamRankedAt
#print axioms kernel_stableSup_fixed_of_lamRanked
#print axioms kernel_fixed_iff_of_lamRanked

end LogicUnity.CrossRepo.GeminiRankWidthWDichotomy
