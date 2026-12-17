import LogicUnity.CrossRepo.RnSharpWilkenLandmarks
import LogicUnity.CrossRepo.RnSharpGammaZero

/-!
# Direct Upper-Coordinate Forcing & Exact-Atom Criteria for Wilken 2021 §3.1 Landmarks

Generalizes `RnQ2DirectUpper` (which handled `Q₂ = φ(2,0)·(ω²+2)`) unconditionally in pure `R₂` to:

1. **All finite `(n+1)`-forks** (`n : ℕ`):
   - `forkUnit n = φ(n+1, 0)`
   - `forkSrc n = φ(n+1, 0) · ω^(n+1)`
   - `forkTarget n i = forkSrc n + φ(n+1, 0) · (i + 1)` (`i : Fin (n+1)`)
   - `forkRoof n = φ(n+1, 0) · (ω^(n+1) + n + 1)`
   Every realization at or below `forkRoof n` has all `n + 2` coordinates uniquely forced;
   exact attainment is equivalent to the `n + 1` literal positive atoms
   `∀ i : Fin (n+1), rows 2 (forkSrc n) (forkTarget n i)`;
   no `x < forkSrc n` admits an `(n+1)`-fork; and for `n = k + 1`, exact attainment forces a
   cofinal grid of `(k+1)`-forks at `(forkUnit (k+1) * ω^(k+1) * m, y)` below `forkSrc (k+1)`
   reaching `forkSrc (k+1)` in row 1.

2. **`P₃` (`c <₂ b <₁ d`)**:
   - `p3Unit = φ(ω, 0)`
   - `p3Src = φ(ω, 0) · ω^ω`
   - `p3Mid = φ(ω, 0) · (ω^ω + ω)`
   - `p3Top = p3Mid + 1`
   Every `P₃`-configuration with `d ≤ p3Top` has `c = p3Src ∧ b = p3Mid ∧ d = p3Top`,
   exact attainment is equivalent to `rows 2 p3Src p3Mid ∧ rows 1 p3Mid p3Top`, and no
   `x < p3Src` is the source of a `P₃`-configuration.

3. **`G₀` (`c <₂ b <₁ d ∧ c <₂ d`)**:
   - `g0Unit = Γ₀²`
   - `g0Src = Γ₀² · ω`
   - `g0Mid = Γ₀² · (ω + 1)`
   - `g0Top = g0Mid + Γ₀`
   Every `G₀`-configuration with `d ≤ g0Top` has `c = g0Src ∧ b = g0Mid ∧ d = g0Top`,
   exact attainment is equivalent to `rows 2 g0Src g0Mid ∧ rows 1 g0Mid g0Top ∧ rows 2 g0Src g0Top`,
   and no `x < g0Src` is the source of a `G₀`-configuration.

4. **`R1Calculator` (`by decide`) row-1 shadow checks** for `ω¹`, `ω²`, `ω³`, and `ω^ω`
   (row-1 shadows only, not verifications of row-2 atoms).
-/

namespace LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.CrossRepo.RnSharpWilkenLandmarks
open LogicUnity.CrossRepo.RnSharpGammaZero
open LogicUnity.CrossRepo.RnVeblenOmega (ForkPos)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. General finite `(n + 1)`-forks -/

noncomputable def forkUnit (n : ℕ) : Ord := veblen ((n : Ord) + 1) 0

noncomputable def forkSrc (n : ℕ) : Ord :=
  forkUnit n * (ω : Ord) ^ ((n + 1 : ℕ) : Ord)

noncomputable def forkTarget (n : ℕ) (i : Fin (n + 1)) : Ord :=
  forkSrc n + forkUnit n * ((i.1 + 1 : ℕ) : Ord)

noncomputable def forkRoof (n : ℕ) : Ord :=
  forkUnit n * ((ω : Ord) ^ ((n + 1 : ℕ) : Ord) + ((n + 1 : ℕ) : Ord))

theorem forkUnit_pos (n : ℕ) : 0 < forkUnit n := veblen_pos

theorem forkRoof_eq (n : ℕ) :
    forkRoof n = forkSrc n + forkUnit n * ((n + 1 : ℕ) : Ord) := by
  unfold forkRoof forkSrc
  exact mul_add _ _ _

theorem forkTarget_last (n : ℕ) :
    forkTarget n ⟨n, Nat.lt_succ_self n⟩ = forkRoof n := by
  unfold forkTarget
  rw [forkRoof_eq]

theorem forkSrc_lt_target_zero (n : ℕ) :
    forkSrc n < forkTarget n ⟨0, Nat.succ_pos n⟩ := by
  unfold forkTarget
  refine lt_add_of_pos_right _ ?_
  simpa only [zero_add, Nat.cast_one, mul_one] using forkUnit_pos n

theorem forkTarget_strictMono (n : ℕ) : StrictMono (forkTarget n) := by
  intro i j hij
  unfold forkTarget
  refine (add_lt_add_iff_left _).2 ?_
  exact (mul_lt_mul_iff_of_pos_left (forkUnit_pos n)).2 (by exact_mod_cast Nat.add_lt_add_right hij 1)

theorem forkUnit_dvd_forkSrc (n : ℕ) : forkUnit n ∣ forkSrc n := ⟨_, rfl⟩

/-- Any realization of an `(n + 1)`-fork at or below `forkRoof n` has all `n + 2`
coordinates uniquely forced to the printed Wilken values. -/
theorem fork_coordinates_forced (hR : presents (· ≤ 2) false rows) {n : ℕ}
    {c : Ord} {y : Fin (n + 1) → Ord}
    (hmono : StrictMono y) (hc0 : c < y ⟨0, Nat.succ_pos n⟩)
    (h2 : ∀ i, rows 2 c (y i))
    (hroof : y ⟨n, Nat.lt_succ_self n⟩ ≤ forkRoof n) :
    c = forkSrc n ∧ ∀ i, y i = forkTarget n i := by
  have hf : ForkPos rows n c (y ⟨n, Nat.lt_succ_self n⟩) :=
    forkPos_of_vec y hc0 (fun i => hmono (Nat.lt_succ_self i.1)) h2
  have hcs : forkSrc n ≤ c := fork_sharp_source_le hR hf
  have hgap : ∀ i : Fin (n + 1), ∀ u < y i, u + forkUnit n ≤ y i :=
    fun i => fork_target_add_le hR hf (h2 i)
  have hdvd_y : ∀ i : Fin (n + 1), forkUnit n ∣ y i :=
    fun i => dvd_of_forall_add_le (forkUnit_pos n) (hgap i)
  have hdvd_t : ∀ i : Fin (n + 1), forkUnit n ∣ forkTarget n i := fun i =>
    dvd_add (forkUnit_dvd_forkSrc n) ⟨_, rfl⟩
  have htarget_step : ∀ (j : ℕ) (hj : j + 1 < n + 1),
      forkTarget n ⟨j, Nat.lt_of_succ_lt hj⟩ + forkUnit n = forkTarget n ⟨j + 1, hj⟩ := by
    intro j hj
    unfold forkTarget
    rw [add_assoc]
    congr 1
    calc forkUnit n * ((j + 1 : ℕ) : Ord) + forkUnit n
        = forkUnit n * ((j + 1 : ℕ) : Ord) + forkUnit n * 1 := by rw [mul_one]
      _ = forkUnit n * (((j + 1 : ℕ) : Ord) + 1) := (mul_add _ _ _).symm
      _ = forkUnit n * ((j + 1 + 1 : ℕ) : Ord) := by congr 1
  have hyt_ge : ∀ i : Fin (n + 1), forkTarget n i ≤ y i := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      unfold forkTarget
      simpa only [zero_add, Nat.cast_one, mul_one] using
        (add_le_add hcs le_rfl).trans (hgap ⟨0, hk⟩ c hc0)
    | succ k ih =>
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      have hlt : y ⟨k, hk'⟩ < y ⟨k + 1, hk⟩ := hmono (Nat.lt_succ_self k)
      have hstep := (add_le_add hprev le_rfl).trans (hgap ⟨k + 1, hk⟩ _ hlt)
      rwa [htarget_step k hk] at hstep
  have hyt_le : ∀ i : Fin (n + 1), y i ≤ forkTarget n i := by
    intro ⟨k, hk⟩
    have hback : ∀ d : ℕ, (hd : d ≤ n) → y ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ ≤
        forkTarget n ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa only [Nat.sub_zero, forkTarget_last] using hroof
      | succ d ih =>
        intro hd
        have hd' : d ≤ n := Nat.le_of_succ_le hd
        have hprev := ih hd'
        by_contra! hh
        have hadd := add_le_of_dvd_lt
          (hdvd_t ⟨n - (d + 1), Nat.lt_succ_of_le (Nat.sub_le n _)⟩)
          (hdvd_y ⟨n - (d + 1), Nat.lt_succ_of_le (Nat.sub_le n _)⟩) hh
        have hidx : (n - (d + 1)) + 1 = n - d := by omega
        have hstep := htarget_step (n - (d + 1)) (by omega)
        have hstep' : forkTarget n ⟨n - (d + 1), Nat.lt_succ_of_le (Nat.sub_le n _)⟩ + forkUnit n =
            forkTarget n ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n _)⟩ := by
          convert hstep using 2
          ext; exact hidx.symm
        rw [hstep'] at hadd
        have hlt_y : y ⟨n - (d + 1), Nat.lt_succ_of_le (Nat.sub_le n _)⟩ <
            y ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n _)⟩ :=
          hmono (by show n - (d + 1) < n - d; omega)
        exact (hadd.trans_lt hlt_y).not_ge hprev
    have hd : n - k ≤ n := Nat.sub_le n k
    have hidx : n - (n - k) = k := Nat.sub_sub_self (Nat.le_of_lt_succ hk)
    simpa only [hidx] using hback (n - k) hd
  have hy_eq : ∀ i, y i = forkTarget n i := fun i => le_antisymm (hyt_le i) (hyt_ge i)
  have hc_dvd : forkUnit n ∣ c :=
    fork_dvd_rowOne_pred hR hf le_rfl ((LogicUnity.CrossRepo.RnKappaIndex.laws hR).refl c)
  have hc_le : c ≤ forkSrc n := by
    by_contra! hh
    have hstep := add_le_of_dvd_lt (forkUnit_dvd_forkSrc n) hc_dvd hh
    have h0 := hy_eq ⟨0, Nat.succ_pos n⟩
    unfold forkTarget at h0
    simp only [zero_add, Nat.cast_one, mul_one] at h0
    exact (h0 ▸ hc0).not_ge hstep
  exact ⟨le_antisymm hc_le hcs, hy_eq⟩

/-- Exact attainment of the printed `(n + 1)`-fork roof is equivalent to the
`n + 1` literal positive row-two atoms at `forkSrc n`. -/
theorem exact_fork_iff_atoms (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    (∃ (c : Ord) (y : Fin (n + 1) → Ord),
      StrictMono y ∧ c < y ⟨0, Nat.succ_pos n⟩ ∧
      (∀ i, rows 2 c (y i)) ∧ y ⟨n, Nat.lt_succ_self n⟩ ≤ forkRoof n) ↔
    (∀ i : Fin (n + 1), rows 2 (forkSrc n) (forkTarget n i)) := by
  constructor
  · rintro ⟨c, y, hmono, hc0, h2, hroof⟩
    obtain ⟨hc, hy⟩ := fork_coordinates_forced hR hmono hc0 h2 hroof
    intro i
    simpa only [hc, hy i] using h2 i
  · intro h2
    exact ⟨forkSrc n, forkTarget n, forkTarget_strictMono n, forkSrc_lt_target_zero n, h2,
      (forkTarget_last n).le⟩

/-- Below `forkSrc n`, no ordinal admits an `(n + 1)`-fork. -/
theorem fork_subsrc_no_fork (hR : presents (· ≤ 2) false rows) (n : ℕ)
    {x d : Ord} (hx : x < forkSrc n) : ¬ ForkPos rows n x d :=
  fun hf => hx.not_ge (fork_sharp_source_le hR hf)

/-- Absorption arithmetic for finite powers: if `0 < x < forkSrc n`, `forkUnit n ∣ x`,
and `∀ u < x, u + forkUnit n * ω^n ≤ x`, then `x = (forkUnit n * ω^n) * m` for some `m > 0`. -/
theorem fork_grid_of_absorption {n : ℕ} {x : Ord}
    (hx0 : 0 < x) (hxs : x < forkSrc n)
    (hxd : forkUnit n ∣ x)
    (habs : ∀ u < x, u + forkUnit n * (ω : Ord) ^ (n : Ord) ≤ x) :
    ∃ m : ℕ, 0 < m ∧ x = (forkUnit n * (ω : Ord) ^ (n : Ord)) * (m : Ord) := by
  obtain ⟨q, rfl⟩ := hxd
  set p : Ord := (ω : Ord) ^ (n : Ord)
  have hp_pos : 0 < p := opow_pos (n : Ord) omega0_pos
  have hpow_succ : (ω : Ord) ^ ((n + 1 : ℕ) : Ord) = p * ω := by
    change (ω : Ord) ^ ((n + 1 : ℕ) : Ord) = (ω : Ord) ^ (n : Ord) * ω
    rw [show ((n + 1 : ℕ) : Ord) = (n : Ord) + 1 by norm_cast, opow_add, opow_one]
  have hqBound : q < p * ω := by
    unfold forkSrc at hxs
    rw [hpow_succ] at hxs
    exact (mul_lt_mul_iff_of_pos_left (forkUnit_pos n)).1 hxs
  have decomp := Ordinal.div_add_mod q p
  have hrem : q % p < p := Ordinal.mod_lt q hp_pos.ne'
  have hrem0 : q % p = 0 := by
    by_contra hn0
    have htail : p * (q / p) < q := by
      calc p * (q / p)
          < p * (q / p) + q % p := lt_add_of_pos_right _ (pos_of_ne_zero hn0)
        _ = q := decomp
    have hu : forkUnit n * (p * (q / p)) < forkUnit n * q :=
      (mul_lt_mul_iff_of_pos_left (forkUnit_pos n)).2 htail
    have hb := habs _ hu
    rw [← mul_add] at hb
    have hbig : q < p * (q / p) + p := by
      conv_lhs => rw [← decomp]
      exact (add_lt_add_iff_left _).2 hrem
    exact ((mul_lt_mul_iff_of_pos_left (forkUnit_pos n)).2 hbig).not_ge hb
  rw [hrem0, add_zero] at decomp
  have hqfin : q / p < ω := by
    apply (mul_lt_mul_iff_of_pos_left hp_pos).1
    simpa only [decomp] using hqBound
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hqfin
  have hxe : forkUnit n * q = forkUnit n * p * (m : Ord) := by
    rw [mul_assoc, ← hm, decomp]
  refine ⟨m, ?_, hxe⟩
  by_contra! h
  have hz : m = 0 := Nat.eq_zero_of_le_zero h
  rw [hxe, hz, Nat.cast_zero, mul_zero] at hx0
  exact lt_irrefl _ hx0

/-- An upper witness for an `(k + 2)`-fork at `forkSrc (k + 1)` forces a cofinal grid of
`(k + 1)`-forks at `(forkUnit (k + 1) * ω^(k+1) * m, y)` below `forkSrc (k + 1)`, each
reaching `forkSrc (k + 1)` in row 1. -/
theorem fork_upper_forces_cofinal_grid (hR : presents (· ≤ 2) false rows) (k : ℕ)
    (h2 : ∀ i : Fin (k + 2), rows 2 (forkSrc (k + 1)) (forkTarget (k + 1) i)) :
    ∀ u < forkSrc (k + 1), ∃ (m : ℕ) (y : Ord), 0 < m ∧
      u < (forkUnit (k + 1) * (ω : Ord) ^ ((k + 1 : ℕ) : Ord)) * (m : Ord) ∧
      (forkUnit (k + 1) * (ω : Ord) ^ ((k + 1 : ℕ) : Ord)) * (m : Ord) < y ∧
      y < forkSrc (k + 1) ∧
      rows 1 ((forkUnit (k + 1) * (ω : Ord) ^ ((k + 1 : ℕ) : Ord)) * (m : Ord))
        (forkSrc (k + 1)) ∧
      ForkPos rows k ((forkUnit (k + 1) * (ω : Ord) ^ ((k + 1 : ℕ) : Ord)) * (m : Ord)) y := by
  intro u hu
  have hf : ForkPos rows (k + 1) (forkSrc (k + 1))
      (forkTarget (k + 1) ⟨k + 1, Nat.lt_succ_self _⟩) :=
    forkPos_of_vec (forkTarget (k + 1)) (forkSrc_lt_target_zero (k + 1))
      (fun i => forkTarget_strictMono (k + 1) (Nat.lt_succ_self i.1)) h2
  obtain ⟨x, y, hux, hxs, hys, hreach, hxy⟩ := forkPos_reflect_below hR hf hu
  have hdvd : ∀ z ≤ forkSrc (k + 1), rows 1 z (forkSrc (k + 1)) → forkUnit (k + 1) ∣ z :=
    fun z hz hr => fork_dvd_rowOne_pred hR hf hz hr
  have habs : ∀ v < x, v + forkUnit (k + 1) * (ω : Ord) ^ ((k + 1 : ℕ) : Ord) ≤ x := fun v hv => by
    have := forkPos_add_mul_opow_le hR (α := forkUnit (k + 1)) hxy
      (fun z _ hz hr => hdvd z (hz.trans hxs.le) (presented_row_trans hR (by decide) hr hreach)) v hv
    simpa only [Nat.cast_add, Nat.cast_one] using this
  obtain ⟨m, hm, he⟩ := fork_grid_of_absorption (zero_le.trans_lt hux) hxs (hdvd x hxs.le hreach) habs
  exact ⟨m, y, hm, he ▸ hux, he ▸ ForkPos.lt hxy, hys, he ▸ hreach, he ▸ hxy⟩

/-! ### 2. Exact `P₃` (`φ(ω, 0) · (ω^ω + ω) + 1`) -/

noncomputable def p3Unit : Ord := veblen ω 0
noncomputable def p3Src : Ord := p3Unit * (ω : Ord) ^ ω
noncomputable def p3Mid : Ord := p3Unit * ((ω : Ord) ^ ω + ω)
noncomputable def p3Top : Ord := p3Mid + 1

theorem p3Unit_pos : 0 < p3Unit := veblen_pos

theorem p3Mid_eq : p3Mid = p3Src + p3Unit * ω := mul_add _ _ _

theorem p3Src_lt_p3Mid : p3Src < p3Mid := by
  rw [p3Mid_eq]
  exact lt_add_of_pos_right _ (mul_pos p3Unit_pos omega0_pos)

theorem p3Mid_lt_p3Top : p3Mid < p3Top := lt_add_of_pos_right _ zero_lt_one

/-- For any `P₃`-configuration `c <₂ b <₁ d`, `p3Src ∣ c` (in fact `p3Unit · ω^ω ∣ c`). -/
theorem p3Src_dvd_source (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    p3Src ∣ c := by
  refine dvd_of_forall_add_le (mul_pos p3Unit_pos (opow_pos ω omega0_pos)) fun u hu => ?_
  refine le_of_forall_lt fun η hη => ?_
  by_cases h : η < u
  · exact h.trans hu
  · have hle : u ≤ η := le_of_not_gt h
    have hη_eq : η = u + (η - u) := (Ordinal.add_sub_cancel_of_le hle).symm
    have hδ : η - u < p3Src := (add_lt_add_iff_left u).1 (hη_eq ▸ hη)
    have hnorm : Order.IsNormal (fun ξ : Ord => p3Unit * (ω : Ord) ^ ξ) :=
      (Ordinal.isNormal_mul_right p3Unit_pos).comp (Ordinal.isNormal_opow one_lt_omega0)
    have hex : ∃ n : ℕ, η - u < p3Unit * (ω : Ord) ^ (n : Ord) := by
      by_contra hall
      push Not at hall
      have hle' : p3Unit * (ω : Ord) ^ ω ≤ η - u :=
        (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 (η - u) (fun ξ hξ => by
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hξ
          exact hall n)
      exact (not_le_of_gt hδ) hle'
    obtain ⟨n, hn⟩ := hex
    obtain ⟨bn, _, hfn⟩ := RnVeblenOmega.exists_forkPos_below hR hcb hbd h2cb h1bd n
    have habs := forkPos_add_mul_opow_le hR (α := p3Unit) hfn
      (fun z _ hz hr => p3_dvd_rowOne_pred hR hcb hbd h2cb h1bd hz hr) u hu
    calc η = u + (η - u) := hη_eq
      _ < u + p3Unit * (ω : Ord) ^ (n : Ord) := (add_lt_add_iff_left u).2 hn
      _ ≤ u + p3Unit * (ω : Ord) ^ ((n + 1 : ℕ) : Ord) :=
          add_le_add le_rfl ((mul_le_mul_iff_of_pos_left p3Unit_pos).2
            ((opow_le_opow_iff_right one_lt_omega0).2 (by exact_mod_cast Nat.le_succ n)))
      _ ≤ c := habs

/-- Any `P₃`-configuration at or below `p3Top` has all three coordinates uniquely forced. -/
theorem p3_coordinates_forced (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d)
    (htop : d ≤ p3Top) :
    c = p3Src ∧ b = p3Mid ∧ d = p3Top := by
  have hcs : p3Src ≤ c := p3_sharp_source_le hR hcb hbd h2cb h1bd
  have hbm : p3Mid ≤ b := p3_sharp_mid_le hR hcb hbd h2cb h1bd
  have hdt : p3Top ≤ d := p3_sharp_top_le hR hcb hbd h2cb h1bd
  have hde : d = p3Top := le_antisymm htop hdt
  have hbe : b = p3Mid := by
    refine le_antisymm ?_ hbm
    have hb_lt : b < p3Top := hde ▸ hbd
    exact Order.lt_add_one_iff.1 hb_lt
  have hce : c = p3Src := by
    refine le_antisymm ?_ hcs
    by_contra! hh
    have hdvd : p3Src ∣ c := p3Src_dvd_source hR hcb hbd h2cb h1bd
    have hstep : p3Src + p3Src ≤ c := add_le_of_dvd_lt dvd_rfl hdvd hh
    have hlt_src : p3Unit * ω < p3Src := by
      unfold p3Src
      refine (mul_lt_mul_iff_of_pos_left p3Unit_pos).2 ?_
      simpa only [opow_one] using (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
    have hbig : p3Mid < c := by
      rw [p3Mid_eq]
      exact ((add_lt_add_iff_left p3Src).2 hlt_src).trans_le hstep
    exact (hbe ▸ hcb).not_ge hbig.le
  exact ⟨hce, hbe, hde⟩

/-- Exact attainment of `p3Top` is equivalent to the two literal positive atoms. -/
theorem exact_p3_iff_atoms (hR : presents (· ≤ 2) false rows) :
    (∃ c b d, c < b ∧ b < d ∧ rows 2 c b ∧ rows 1 b d ∧ d ≤ p3Top) ↔
    (rows 2 p3Src p3Mid ∧ rows 1 p3Mid p3Top) := by
  constructor
  · rintro ⟨c, b, d, hcb, hbd, h2cb, h1bd, htop⟩
    obtain ⟨hc, hb, hd⟩ := p3_coordinates_forced hR hcb hbd h2cb h1bd htop
    exact ⟨hc ▸ hb ▸ h2cb, hb ▸ hd ▸ h1bd⟩
  · rintro ⟨h2, h1⟩
    exact ⟨p3Src, p3Mid, p3Top, p3Src_lt_p3Mid, p3Mid_lt_p3Top, h2, h1, le_rfl⟩

/-- No ordinal strictly below `p3Src` is the source of a `P₃`-configuration. -/
theorem p3_subsrc_no_p3 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < p3Src) (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) :
    ¬ rows 1 b d :=
  fun h1bd => hc.not_ge (p3_sharp_source_le hR hcb hbd h2cb h1bd)

/-! ### 3. Exact `G₀` (`Γ₀² · (ω + 1) + Γ₀`) -/

noncomputable def g0Unit : Ord := (Γ₀ : Ord) ^ (2 : Ord)
noncomputable def g0Src : Ord := g0Unit * ω
noncomputable def g0Mid : Ord := g0Unit * (ω + 1)
noncomputable def g0Top : Ord := g0Mid + Γ₀

theorem g0Unit_pos : 0 < g0Unit := opow_pos (2 : Ord) isSuccLimit_gamma0.bot_lt

theorem g0Mid_eq : g0Mid = g0Src + g0Unit := by
  unfold g0Mid g0Src
  rw [mul_add, mul_one]

theorem g0Src_lt_g0Mid : g0Src < g0Mid := by
  rw [g0Mid_eq]
  exact lt_add_of_pos_right _ g0Unit_pos

theorem g0Mid_lt_g0Top : g0Mid < g0Top := lt_add_of_pos_right _ isSuccLimit_gamma0.bot_lt

theorem gamma0_le_g0Unit : (Γ₀ : Ord) ≤ g0Unit := by
  unfold g0Unit
  rw [show (2 : Ord) = 1 + 1 by norm_num, opow_add, opow_one]
  simpa only [mul_one] using
    (mul_le_mul_iff_of_pos_left isSuccLimit_gamma0.bot_lt).2 (Order.one_le_iff_pos.2 isSuccLimit_gamma0.bot_lt)

/-- Any `G₀`-configuration at or below `g0Top` has all three coordinates uniquely forced. -/
theorem g0_coordinates_forced (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d)
    (htop : d ≤ g0Top) :
    c = g0Src ∧ b = g0Mid ∧ d = g0Top := by
  have hcs : g0Src ≤ c := g0_sharp_source_gamma0_sq_mul_omega0 hR hcb hbd h2cb h1bd h2cd
  have hbm : g0Mid ≤ b := g0_sharp_mid_gamma0_sq hR hcb hbd h2cb h1bd h2cd
  have hdt : g0Top ≤ d := g0_sharp_top_gamma0_sq hR hcb hbd h2cb h1bd h2cd
  have hde : d = g0Top := le_antisymm htop hdt
  have hbe : b = g0Mid := by
    refine le_antisymm ?_ hbm
    by_contra! hh
    have hgap := g0_sharp_mid_add_gamma0_sq_le hR hcb hbd h2cb h1bd h2cd g0Mid hh
    have hle : g0Top ≤ b := (add_le_add le_rfl gamma0_le_g0Unit).trans hgap
    exact (hde ▸ hbd).not_ge hle
  have hce : c = g0Src := by
    refine le_antisymm ?_ hcs
    by_contra! hh
    have hdvd : g0Src ∣ c := g0_sharp_source_gamma0_sq_mul_omega0_dvd hR hcb hbd h2cb h1bd h2cd
    have hstep : g0Src + g0Src ≤ c := add_le_of_dvd_lt dvd_rfl hdvd hh
    have hlt : g0Unit < g0Src := by
      unfold g0Src
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left g0Unit_pos).2 one_lt_omega0
    have hbig : g0Mid < c := by
      rw [g0Mid_eq]
      exact ((add_lt_add_iff_left g0Src).2 hlt).trans_le hstep
    exact (hbe ▸ hcb).not_ge hbig.le
  exact ⟨hce, hbe, hde⟩

/-- Exact attainment of `g0Top` is equivalent to the three literal positive atoms. -/
theorem exact_g0_iff_atoms (hR : presents (· ≤ 2) false rows) :
    (∃ c b d, c < b ∧ b < d ∧ rows 2 c b ∧ rows 1 b d ∧ rows 2 c d ∧ d ≤ g0Top) ↔
    (rows 2 g0Src g0Mid ∧ rows 1 g0Mid g0Top ∧ rows 2 g0Src g0Top) := by
  constructor
  · rintro ⟨c, b, d, hcb, hbd, h2cb, h1bd, h2cd, htop⟩
    obtain ⟨hc, hb, hd⟩ := g0_coordinates_forced hR hcb hbd h2cb h1bd h2cd htop
    exact ⟨hc ▸ hb ▸ h2cb, hb ▸ hd ▸ h1bd, hc ▸ hd ▸ h2cd⟩
  · rintro ⟨h2cb, h1bd, h2cd⟩
    exact ⟨g0Src, g0Mid, g0Top, g0Src_lt_g0Mid, g0Mid_lt_g0Top, h2cb, h1bd, h2cd, le_rfl⟩

/-- No ordinal strictly below `g0Src` is the source of a `G₀`-configuration. -/
theorem g0_subsrc_no_g0 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < g0Src) (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    ¬ rows 2 c d :=
  fun h2cd => hc.not_ge (g0_sharp_source_gamma0_sq_mul_omega0 hR hcb hbd h2cb h1bd h2cd)

/-! ### 4. `R1Calculator` (`by decide`) row-1 shadow checks below `ε₀` -/

section R1ShadowChecks

open R1Calculator

private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nThree : ONote := .oadd .zero 3 .zero
private def nOmega : ONote := .oadd nOne 1 .zero
private def nOmegaOne : ONote := .oadd nOne 1 nOne
private def nOmegaTwo : ONote := .oadd nOne 1 nTwo
private def nSq : ONote := .oadd nTwo 1 .zero
private def nSqTwo : ONote := .oadd nTwo 1 nTwo
private def nSqThree : ONote := .oadd nTwo 1 nThree
private def nCube : ONote := .oadd nThree 1 .zero
private def nCubeThree : ONote := .oadd nThree 1 nThree
private def nCubeFour : ONote := .oadd nThree 1 (.oadd .zero 4 .zero)
private def nOmegaPlus1 : ONote := .oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := .oadd nOne 1 nTwo
private def nPowOmega : ONote := .oadd nOmega 1 .zero
private def nPowOmegaPlusOmegaPlus1 : ONote := .oadd nOmega 1 nOmegaPlus1
private def nPowOmegaPlusOmegaPlus2 : ONote := .oadd nOmega 1 nOmegaPlus2

/-- Row-1 shadows only (`ω¹`, `ω²`, `ω³`, `ω^ω`), not verifications of row-2 atoms. -/
theorem r1check_fork_shadows :
    (endpoint nOmega = nOmegaPlus1 ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaPlus2, by decide⟩ = false) ∧
    (endpoint nSq = nSqTwo ∧
      intervalCheck ⟨nSq, by decide⟩ ⟨nSqTwo, by decide⟩ = true ∧
      intervalCheck ⟨nSq, by decide⟩ ⟨nSqThree, by decide⟩ = false) ∧
    (endpoint nCube = nCubeThree ∧
      intervalCheck ⟨nCube, by decide⟩ ⟨nCubeThree, by decide⟩ = true ∧
      intervalCheck ⟨nCube, by decide⟩ ⟨nCubeFour, by decide⟩ = false) ∧
    (endpoint nPowOmega = nPowOmegaPlusOmegaPlus1 ∧
      intervalCheck ⟨nPowOmega, by decide⟩ ⟨nPowOmegaPlusOmegaPlus1, by decide⟩ = true ∧
      intervalCheck ⟨nPowOmega, by decide⟩ ⟨nPowOmegaPlusOmegaPlus2, by decide⟩ = false) := by
  decide

end R1ShadowChecks

end LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper

#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.fork_coordinates_forced
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.exact_fork_iff_atoms
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.fork_subsrc_no_fork
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.fork_grid_of_absorption
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.fork_upper_forces_cofinal_grid
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.p3Src_dvd_source
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.p3_coordinates_forced
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.exact_p3_iff_atoms
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.p3_subsrc_no_p3
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.g0_coordinates_forced
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.exact_g0_iff_atoms
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.g0_subsrc_no_g0
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksDirectUpper.r1check_fork_shadows
