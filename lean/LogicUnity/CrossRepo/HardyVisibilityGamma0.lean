import LogicUnity.CrossRepo.HardyVeblenDom
import LogicUnity.CrossRepo.DeepTermCompare3Sup

/-! # Hardy visibility and Laver-`F` lower bound to the Feferman–Schütte ordinal `Γ₀`

Extends A-R1097 (`HardyVeblen{Sys,Dom,Check}.lean`, `φ(ω, 0)`) unconditionally in Lean to the
Feferman–Schütte ordinal `Γ₀` via the copy-head-free `DeepItems` fragment `InF3`:

1. **Binary Veblen fundamental sequences (`fsΓ`) on `Γ₀`**:
   Extends `HardyVisibility.Veblen.fs` with the limit-index clause
   `φ(K, 0)[n] = φ(K[n], 0)` and `φ(K, γ + 1)[n] = φ(K[n], φ(K, γ) + 1)` (`IsSuccLimit K`).
   Proves `lt_monoΓ`, `above_fix_lt`, `bachmannΓ` (for `n ≥ 1`), `iSup_fsΓ`, `fsΓ_eq_veblen`
   (exact agreement with A-R1097 below `φ(ω, 0)`), and packages `sysΓ : FundSys` (clamped at `n < 2`).
2. **General `DeepItems` Hardy visibility (`hardy_le_output_deep`)** and **BLP validity (`valid_rows_inF3`)**.
3. **Domination (`dom_gamma0`)** on all `InF3` limit terms for `m ≥ 2`, using `DeepTermCompare3`'s
   exact symbolic forest operators (`nfp3_spec`, `thmP`, `thmL`, `hier_Tf`).
4. **Surjectivity of `InF3` onto `Iio Γ₀`** (`inF3_surjective`).
5. **Main theorems**: `hardy_visibility_gamma0` and `hardy_F_of_rank_gamma0`.
-/

namespace LogicUnity.CrossRepo.HardyVisibilityGamma0

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.HardyVisibility
open LogicUnity.CrossRepo.HardyVisibility.Std
  (Canon exists_canon canon_mul canon_unique pre ex canon_pre_ex pre_ex_eq
   canon_ne_zero_of_limit canon_le exp_gt gap canon_add isSuccLimit_sub opow_dvd natSucc_lt_omega0)
open LogicUnity.CrossRepo.HardyVisibility.Veblen
  (nf nf_unique isSuccLimit_opow opow_veblen veblen_eq_opow isSuccLimit_veblen prev)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare3
  (InF3 FOp3 nfp3 nfp3_spec nf3 nf3_good nf3_val move_inF3 lim_inF3 InF3_lt_gamma0
   G G_least eq_G G_exp G_mono G_opow G_succ Tf Tf_exp Tf_mono hier_Tf
   U_main U_nat thmP thmL pending_row limit_markers exists_one_add not_limit_add_succ)

noncomputable section
open Classical

abbrev O := Ordinal.{0}

private theorem add_one_ne_zero' (x : O) : x + 1 ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one x))

private theorem veblen_le_left {a b : O} (h : a ≤ b) (c : O) : veblen a c ≤ veblen b c := by
  rcases h.lt_or_eq with hlt | rfl
  · rw [← veblen_veblen_of_lt hlt c]
    exact veblen_le_veblen_iff_right.2 (right_le_veblen b c)
  · exact le_rfl

private theorem mul_two_eq_add (x : O) : x * 2 = x + x := by
  have h2 : (2 : O) = 1 + 1 := by norm_num
  rw [h2, mul_add, mul_one]

private theorem add_eq_right_of_opow_eq {p ζ : O} (hp : ω ^ p = p) (h : ζ < p) : ζ + p = p := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro x hx
    by_cases hζx : x < ζ
    · exact hζx.trans h
    · have hle : ζ ≤ x := not_lt.1 hζx
      have hsub : ζ + (x - ζ) = x := Ordinal.add_sub_cancel_of_le hle
      have hlt : x - ζ < p := (add_lt_add_iff_left ζ).1 (hsub.symm ▸ hx)
      rw [← hsub, ← hp]
      exact isPrincipal_add_omega0_opow p (hp.symm ▸ h) (hp.symm ▸ hlt)
  · exact le_add_self

private theorem veblen_zero_le_of_fix {K x : O} (hK : 0 < K) (hx : ∀ j < K, veblen j x = x) :
    veblen K 0 ≤ x := by
  have hK0 : K ≠ 0 := ne_of_gt hK
  have hx0 : 0 < x := by
    have h0 := hx 0 hK
    rw [veblen_zero_apply] at h0
    rw [← h0]; exact opow_pos x omega0_pos
  have hl : IsLeast {β : O | 0 < veblen K β} 0 := by
    refine ⟨?_, fun _ _ => zero_le⟩
    show 0 < veblen K 0
    refine lt_of_lt_of_le zero_lt_one ?_
    rw [← opow_zero (a := ω), ← veblen_zero_apply]
    exact veblen_le_left (zero_le : 0 ≤ K) 0
  have hG := (DeepTermCompare2.least_form hK0 (G_least K) hl).1
  rw [← hG]
  exact (G_least K 0).2 ⟨hx0, hx⟩

private theorem veblen_succ_le_of_fix {K γ x : O} (hK : 0 < K) (hx : ∀ j < K, veblen j x = x)
    (hγ : veblen K γ < x) : veblen K (γ + 1) ≤ x := by
  have hK0 : K ≠ 0 := ne_of_gt hK
  have hl : IsLeast {β : O | veblen K γ < veblen K β} (γ + 1) :=
    ⟨veblen_lt_veblen_iff_right.2 (lt_add_one γ),
      fun _ hβ => Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hβ)⟩
  have hG := (DeepTermCompare2.least_form hK0 (G_least K) hl).1
  rw [← hG]
  exact (G_least K (veblen K γ)).2 ⟨hγ, hx⟩

/-! ## Section 1: Binary Veblen fundamental sequences on `Γ₀` -/

/-- `invVeblen₁ c < ω ^ c` whenever `ω ^ c < Γ₀`. -/
theorem invVeblen₁_lt_of_lt_gamma0 {c : O} (hc : ω ^ c < Γ₀) : invVeblen₁ c < ω ^ c := by
  have hle : invVeblen₁ c ≤ veblen (invVeblen₁ c) 0 := left_le_veblen (invVeblen₁ c) 0
  have hle2 : veblen (invVeblen₁ c) 0 ≤ ω ^ c := by
    rw [← veblen_invVeblen₁_invVeblen₂ c]
    exact veblen_le_veblen_iff_right.2 zero_le
  rcases (hle.trans hle2).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hfix : veblen (invVeblen₁ c) 0 = invVeblen₁ c :=
      le_antisymm (heq ▸ hle2) hle
    have hgam : Γ₀ ≤ invVeblen₁ c := gamma_zero_le_of_veblen_le hfix.le
    exact not_lt.2 hgam (heq ▸ hc)

/-- One principal step for `fsΓ` at exponent `c`. -/
def stepAuxΓ (α c : O) (rec : ∀ β, β < α → ℕ → O) (n : ℕ) : O :=
  if c = 0 then 0
  else if hβ : IsSuccLimit (invVeblen₂ c) ∧ invVeblen₂ c < α then
    veblen (invVeblen₁ c) (rec (invVeblen₂ c) hβ.2 n)
  else if hK : IsSuccLimit (invVeblen₁ c) ∧ invVeblen₁ c < α then
    veblen (rec (invVeblen₁ c) hK.2 n)
      (if invVeblen₂ c = 0 then 0 else veblen (invVeblen₁ c) (Ordinal.pred (invVeblen₂ c)) + 1)
  else if invVeblen₁ c = 0 then
    ω ^ Ordinal.pred (invVeblen₂ c) * ((n : O) + 1)
  else
    (veblen (Ordinal.pred (invVeblen₁ c)))^[n] (prev (invVeblen₁ c) (invVeblen₂ c) + 1)

def stepΓ (α : O) (rec : ∀ β, β < α → ℕ → O) (n : ℕ) : O :=
  pre α + stepAuxΓ α (ex α) rec n

/-- Binary Veblen fundamental sequence system on `Γ₀`. -/
def fsΓ : O → ℕ → O := wellFounded_lt.fix stepΓ

/-- Principal fundamental term `φ(K, β)[n]` for `K, β < Γ₀`. -/
def pvΓ (K β : O) (n : ℕ) : O :=
  if IsSuccLimit β then veblen K (fsΓ β n)
  else if IsSuccLimit K then veblen (fsΓ K n) (if β = 0 then 0 else veblen K (Ordinal.pred β) + 1)
  else if K = 0 then ω ^ Ordinal.pred β * ((n : O) + 1)
  else (veblen (Ordinal.pred K))^[n] (prev K β + 1)

def prinΓ (c : O) (n : ℕ) : O := pvΓ (invVeblen₁ c) (invVeblen₂ c) n

theorem fsΓ_canon {α ζ c : O} (h : Canon α ζ c) (hc : c ≠ 0) (hα : α < Γ₀) (n : ℕ) :
    fsΓ α n = ζ + prinΓ c n := by
  obtain ⟨hp, he⟩ := pre_ex_eq h
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepΓ α) n
  change fsΓ α n = _ at e
  rw [e]
  unfold stepΓ
  rw [hp, he]
  unfold stepAuxΓ
  rw [if_neg hc]
  unfold prinΓ pvΓ
  have hβlt : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) (canon_le h)
  have hKlt : invVeblen₁ c < α :=
    lt_of_lt_of_le (invVeblen₁_lt_of_lt_gamma0 (lt_of_le_of_lt (canon_le h) hα)) (canon_le h)
  by_cases hlβ : IsSuccLimit (invVeblen₂ c)
  · rw [dif_pos ⟨hlβ, hβlt⟩, if_pos hlβ]; rfl
  · rw [dif_neg (fun h' => hlβ h'.1), if_neg hlβ]
    by_cases hlK : IsSuccLimit (invVeblen₁ c)
    · rw [dif_pos ⟨hlK, hKlt⟩, if_pos hlK]; rfl
    · rw [dif_neg (fun h' => hlK h'.1), if_neg hlK]

theorem prinΓ_of_nf {c K β : O} (e : ω ^ c = veblen K β) (h : β < veblen K β) (n : ℕ) :
    prinΓ c n = pvΓ K β n := by
  obtain ⟨e1, e2⟩ := nf c
  obtain ⟨rfl, rfl⟩ := nf_unique (e1.trans e) (by rw [e1]; exact e2) h
  rfl

theorem fsΓ_veblen_of_nf {K β : O} (h : β < veblen K β) (hKβ : veblen K β < Γ₀)
    (hne : K ≠ 0 ∨ β ≠ 0) (n : ℕ) :
    fsΓ (veblen K β) n = pvΓ K β n := by
  obtain ⟨c, hc⟩ := veblen_eq_opow K β
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [opow_zero] at hc
    have hl := isSuccLimit_veblen hne
    rw [hc] at hl; exact absurd hl (by simpa using Order.not_isSuccLimit_succ (0 : O))
  have hcan : Canon (veblen K β) 0 c := ⟨by rw [zero_add, hc], dvd_zero _⟩
  rw [fsΓ_canon hcan hc0 hKβ n, zero_add, prinΓ_of_nf hc.symm h n]

/-- Strict inequality, monotonicity in `n`, and positivity for `fsΓ` below `Γ₀`. -/
theorem lt_mono_posΓ : ∀ α < Γ₀, IsSuccLimit α →
    ∀ n, 0 < fsΓ α n ∧ fsΓ α n < α ∧ fsΓ α n ≤ fsΓ α (n + 1) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim n
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    have hKβ_eq : veblen (invVeblen₁ c) (invVeblen₂ c) = ω ^ c := (nf c).1
    have hβlt : invVeblen₂ c < ω ^ c := (nf c).2
    have hwc_le : ω ^ c ≤ α := canon_le hcan
    have hKlt : invVeblen₁ c < ω ^ c := invVeblen₁_lt_of_lt_gamma0 (lt_of_le_of_lt hwc_le hα)
    set K := invVeblen₁ c
    set β := invVeblen₂ c
    have hfs : ∀ m, fsΓ α m = ζ + pvΓ K β m := fun m => fsΓ_canon hcan hc0 hα m
    rw [hfs n, hfs (n + 1)]
    suffices hpv : 0 < pvΓ K β n ∧ pvΓ K β n < ω ^ c ∧ pvΓ K β n ≤ pvΓ K β (n + 1) by
      refine ⟨lt_of_lt_of_le hpv.1 le_add_self, ?_, add_le_add le_rfl hpv.2.2⟩
      rw [hcan.1]; exact (isNormal_add_right ζ).strictMono hpv.2.1
    unfold pvΓ
    by_cases hlβ : IsSuccLimit β
    · rw [if_pos hlβ, if_pos hlβ]
      have hβ_lt_α : β < α := lt_of_lt_of_le hβlt hwc_le
      obtain ⟨_, h1, h2⟩ := ih β hβ_lt_α (hβ_lt_α.trans hα) hlβ n
      refine ⟨lt_of_lt_of_le zero_lt_one (by
        have h0 : (1 : O) ≤ veblen K 0 := by
          rw [← opow_zero (a := ω), ← veblen_zero_apply]; exact veblen_le_left (zero_le : 0 ≤ K) 0
        exact h0.trans (veblen_le_veblen_iff_right.2 zero_le)),
        by rw [← hKβ_eq]; exact veblen_lt_veblen_iff_right.2 h1,
        veblen_le_veblen_iff_right.2 h2⟩
    · rw [if_neg hlβ, if_neg hlβ]
      by_cases hlK : IsSuccLimit K
      · rw [if_pos hlK, if_pos hlK]
        have hK_lt_α : K < α := lt_of_lt_of_le hKlt hwc_le
        obtain ⟨_, h1, h2⟩ := ih K hK_lt_α (hK_lt_α.trans hα) hlK n
        set arg := if β = 0 then 0 else veblen K (Ordinal.pred β) + 1
        have harg_lt : arg < veblen K β := by
          dsimp [arg]
          split_ifs with hβ0
          · rw [hβ0]
            exact lt_of_lt_of_le zero_lt_one (by
              rw [← opow_zero (a := ω), ← veblen_zero_apply]; exact veblen_le_left (zero_le : 0 ≤ K) 0)
          · have hpred : Ordinal.pred β + 1 = β := by
              rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | h'
              · exact absurd h0 hβ0
              · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
              · exact absurd h' hlβ
            have hlt' : veblen K (Ordinal.pred β) < veblen K β :=
              veblen_lt_veblen_iff_right.2 (lt_of_lt_of_eq (lt_add_one _) hpred)
            exact (isSuccLimit_veblen (Or.inl hlK.ne_bot)).add_one_lt hlt'
        refine ⟨lt_of_lt_of_le zero_lt_one (by
          rw [← opow_zero (a := ω), ← veblen_zero_apply]
          exact (veblen_le_left (zero_le : 0 ≤ fsΓ K n) 0).trans (veblen_le_veblen_iff_right.2 zero_le)),
          ?_, veblen_le_left h2 _⟩
        rw [← hKβ_eq]
        rw [← veblen_veblen_of_lt h1 β]
        exact veblen_lt_veblen_iff_right.2 harg_lt
      · rw [if_neg hlK, if_neg hlK]
        by_cases hK0 : K = 0
        · rw [if_pos hK0, if_pos hK0]
          have hβ0 : β ≠ 0 := by
            intro h0; rw [hK0, h0, veblen_zero_apply, opow_zero] at hKβ_eq
            have : (1 : O) < ω ^ c := by
              rw [← opow_zero (a := ω)]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hc0)
            exact absurd hKβ_eq.symm (ne_of_gt this)
          have hpred : Ordinal.pred β + 1 = β := by
            rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | h'
            · exact absurd h0 hβ0
            · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd h' hlβ
          refine ⟨mul_pos (opow_pos _ omega0_pos) (lt_of_lt_of_le zero_lt_one le_add_self), ?_,
            mul_le_mul_right (add_le_add (by exact_mod_cast Nat.le_succ n) le_rfl) _⟩
          have hβ_eq : ω ^ c = ω ^ Ordinal.pred β * ω := by
            rw [← hKβ_eq, hK0, veblen_zero_apply, ← hpred, opow_add, opow_one, Ordinal.pred_add_one]
          rw [hβ_eq]
          exact mul_lt_mul_of_pos_left (natSucc_lt_omega0 n) (opow_pos _ omega0_pos)
        · rw [if_neg hK0, if_neg hK0]
          have hKpred : Ordinal.pred K + 1 = K := by
            rcases zero_or_succ_or_isSuccLimit K with h0 | ⟨K₁, hK1⟩ | h'
            · exact absurd h0 hK0
            · rw [← hK1, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd h' hlK
          have hKlt' : Ordinal.pred K < K := lt_of_lt_of_eq (lt_add_one _) hKpred
          have hbase_lt : prev K β + 1 < veblen K β := by
            unfold prev
            split_ifs with hβ0
            · rw [zero_add]
              exact lt_of_lt_of_le one_lt_omega0 (by
                have h1 : (1 : O) ≤ veblen K 0 := by
                  rw [← opow_zero (a := ω), ← veblen_zero_apply]
                  exact veblen_le_left (zero_le : 0 ≤ K) 0
                have h2 : ω ^ (1 : O) ≤ ω ^ veblen K 0 := opow_le_opow_right omega0_pos h1
                rw [opow_one, opow_veblen hK0] at h2
                exact h2.trans (veblen_le_veblen_iff_right.2 zero_le))
            · have hpred : Ordinal.pred β + 1 = β := by
                rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | h'
                · exact absurd h0 hβ0
                · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
                · exact absurd h' hlβ
              exact (isSuccLimit_veblen (Or.inl hK0)).add_one_lt
                (veblen_lt_veblen_iff_right.2 (lt_of_lt_of_eq (lt_add_one _) hpred))
          have hiter_lt : ∀ m : ℕ, (veblen (Ordinal.pred K))^[m] (prev K β + 1) < veblen K β := by
            intro m
            induction m with
            | zero => exact hbase_lt
            | succ m ihm =>
              rw [Function.iterate_succ_apply', ← veblen_veblen_of_lt hKlt' β]
              exact veblen_lt_veblen_iff_right.2 ihm
          have hiter_pos : ∀ m : ℕ, 0 < (veblen (Ordinal.pred K))^[m] (prev K β + 1) := by
            intro m
            induction m with
            | zero => exact lt_of_lt_of_le zero_lt_one le_add_self
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact lt_of_lt_of_le ihm (right_le_veblen _ _)
          refine ⟨hiter_pos n, by rw [← hKβ_eq]; exact hiter_lt n, ?_⟩
          rw [Function.iterate_succ_apply']
          exact right_le_veblen _ _

theorem fsΓ_pos {α : O} (hα : α < Γ₀) (hlim : IsSuccLimit α) (n : ℕ) : 0 < fsΓ α n :=
  (lt_mono_posΓ α hα hlim n).1

theorem fsΓ_lt {α : O} (hα : α < Γ₀) (hlim : IsSuccLimit α) (n : ℕ) : fsΓ α n < α :=
  (lt_mono_posΓ α hα hlim n).2.1

theorem fsΓ_mono {α : O} (hα : α < Γ₀) (hlim : IsSuccLimit α) : Monotone (fsΓ α) :=
  monotone_nat_of_le_succ fun n => (lt_mono_posΓ α hα hlim n).2.2

/-- Helper: a common fixed point of `{φ_j | j < K}` for `K > 0` is additively principal (or 0). -/
theorem isPrincipal_of_fix {K p : O} (hK : 0 < K) (hp : ∀ j < K, veblen j p = p) (hp0 : p ≠ 0) :
    IsPrincipal (· + ·) p ∧ IsSuccLimit p := by
  have hop : ω ^ p = p := by simpa [veblen_zero_apply] using hp 0 hK
  refine ⟨by rw [← hop]; exact isPrincipal_add_omega0_opow p,
    by rw [← hop]; exact isSuccLimit_opow hp0⟩

/-- **Above-fixed-point lemma** (`n ≥ 1`): if `p` is a common fixed point of `{φ_j | j < K}`
(`K > 0`), `p < α < Γ₀` is a limit that is NOT a common fixed point of `{φ_j | j < K}`, then
`p < fsΓ α n`. -/
theorem above_fix_lt {K p : O} (hK : 0 < K) (hp : ∀ j < K, veblen j p = p) :
    ∀ α < Γ₀, p < α → IsSuccLimit α → ¬ (∀ j < K, veblen j α = α) →
      ∀ n, 1 ≤ n → p < fsΓ α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hpα hlim hnotfix n hn
    by_cases hp0 : p = 0
    · subst hp0; exact fsΓ_pos hα hlim n
    obtain ⟨hprin, hplim⟩ := isPrincipal_of_fix hK hp hp0
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    rw [fsΓ_canon hcan hc0 hα n]
    have hpv_pos : 0 < prinΓ c n := by
      have hwc_lt : ω ^ c < Γ₀ := lt_of_le_of_lt (canon_le hcan) hα
      have hwc_lim : IsSuccLimit (ω ^ c) := isSuccLimit_opow hc0
      have := fsΓ_pos hwc_lt hwc_lim n
      rwa [fsΓ_canon ⟨(zero_add _).symm, dvd_zero _⟩ hc0 hwc_lt n, zero_add] at this
    by_cases hζp : p ≤ ζ
    · exact lt_of_le_of_lt hζp (lt_add_of_pos_right ζ hpv_pos)
    have hζ_lt_p : ζ < p := not_le.1 hζp
    have hwc_gt_p : p < ω ^ c := by
      by_contra hle
      have hwc_le_p : ω ^ c ≤ p := not_lt.1 hle
      rcases hwc_le_p.lt_or_eq with hlt | heq
      · have : ζ + ω ^ c < p := hprin hζ_lt_p hlt
        rw [← hcan.1] at this; exact not_lt.2 hpα.le this
      · -- `ω ^ c = p`, so `ζ + p = p` since `ζ < p` and `p` is principal, contradicting `p < α`
        have hop : ω ^ p = p := by simpa [veblen_zero_apply] using hp 0 hK
        have : ζ + ω ^ c = p := by rw [heq]; exact add_eq_right_of_opow_eq hop hζ_lt_p
        rw [← hcan.1] at this; exact hpα.ne' this
    have hζ0 : ζ = 0 := by
      by_contra hζne
      obtain ⟨q, hq⟩ := hcan.2
      have hq0 : q ≠ 0 := fun h => hζne (by rw [hq, h, mul_zero])
      have : ω ^ c ≤ ζ := by
        rw [hq]; exact le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.2 hq0)
      exact not_lt.2 (hwc_gt_p.le.trans this) hζ_lt_p
    subst hζ0
    rw [zero_add]
    have hα_eq : α = ω ^ c := by rw [hcan.1, zero_add]
    set K' := invVeblen₁ c
    set β' := invVeblen₂ c
    have hK'β' : veblen K' β' = ω ^ c := (nf c).1
    have hβ'lt : β' < ω ^ c := (nf c).2
    have hK'lt : K' < K := by
      by_contra hge
      have hKK' : K ≤ K' := not_lt.1 hge
      apply hnotfix
      intro j hj
      rw [hα_eq, ← hK'β']
      exact veblen_veblen_of_lt (lt_of_lt_of_le hj hKK') β'
    have hp_fixK' : veblen K' p = p := hp K' hK'lt
    have hβ'_gt_p : p < β' := by
      have : veblen K' p < veblen K' β' := by rw [hp_fixK', hK'β']; exact hwc_gt_p
      exact veblen_lt_veblen_iff_right.1 this
    change p < pvΓ K' β' n
    unfold pvΓ
    by_cases hlβ' : IsSuccLimit β'
    · rw [if_pos hlβ']
      have hβ'_lt_α : β' < α := hα_eq ▸ hβ'lt
      have hβ'_notfix : ¬ (∀ j < K, veblen j β' = β') := by
        intro hfix
        have := hfix K' hK'lt
        exact hβ'lt.ne (this.symm.trans hK'β')
      have ihβ := ih β' hβ'_lt_α (hβ'_lt_α.trans hα) hβ'_gt_p hlβ' hβ'_notfix n hn
      rw [← hp_fixK']
      exact veblen_lt_veblen_iff_right.2 ihβ
    · rw [if_neg hlβ']
      have hβ'0 : β' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hβ'_gt_p)
      have hpred : Ordinal.pred β' + 1 = β' := by
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | h'
        · exact absurd h0 hβ'0
        · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
        · exact absurd h' hlβ'
      have hp_le_pred : p ≤ Ordinal.pred β' :=
        Order.lt_add_one_iff.1 (hpred.symm ▸ hβ'_gt_p)
      have hp_le_prev : p ≤ veblen K' (Ordinal.pred β') := by
        rw [← hp_fixK']; exact veblen_le_veblen_iff_right.2 hp_le_pred
      by_cases hlK' : IsSuccLimit K'
      · rw [if_pos hlK', if_neg hβ'0]
        exact lt_of_lt_of_le (lt_of_le_of_lt hp_le_prev (lt_add_one _)) (right_le_veblen _ _)
      · rw [if_neg hlK']
        by_cases hK'0 : K' = 0
        · rw [if_pos hK'0]
          have h2 : (2 : O) ≤ (n : O) + 1 := by
            have : (1 : O) ≤ (n : O) := by exact_mod_cast hn
            have h11 : (2 : O) = 1 + 1 := by norm_num
            rw [h11]; exact add_le_add this le_rfl
          have hpow : p ≤ ω ^ Ordinal.pred β' := by
            have := hp_le_prev
            rwa [hK'0, veblen_zero_apply] at this
          calc p < p + p := lt_add_of_pos_right p (pos_iff_ne_zero.2 hp0)
            _ = p * 2 := (mul_two_eq_add p).symm
            _ ≤ ω ^ Ordinal.pred β' * 2 := mul_le_mul_left hpow 2
            _ ≤ ω ^ Ordinal.pred β' * ((n : O) + 1) := mul_le_mul_right h2 _
        · rw [if_neg hK'0]
          have hge : prev K' β' + 1 ≤ (veblen (Ordinal.pred K'))^[n] (prev K' β' + 1) := by
            clear * -
            induction n with
            | zero => exact le_rfl
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact ihm.trans (right_le_veblen _ _)
          refine lt_of_lt_of_le ?_ hge
          unfold prev; rw [if_neg hβ'0]
          exact lt_of_le_of_lt hp_le_prev (lt_add_one _)

theorem pvΓ_limit {K β : O} (h : IsSuccLimit β) (n : ℕ) :
    pvΓ K β n = veblen K (fsΓ β n) := by unfold pvΓ; rw [if_pos h]

theorem pvΓ_zero_succ (d : O) (n : ℕ) :
    pvΓ 0 (d + 1) n = ω ^ d * ((n : O) + 1) := by
  unfold pvΓ
  rw [if_neg (by rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ d),
    if_neg (by exact not_isSuccLimit_zero), if_pos rfl, Ordinal.pred_add_one]

theorem pvΓ_limK {K β : O} (hK : IsSuccLimit K) (hβ : ¬ IsSuccLimit β) (n : ℕ) :
    pvΓ K β n = veblen (fsΓ K n) (if β = 0 then 0 else veblen K (Ordinal.pred β) + 1) := by
  unfold pvΓ; rw [if_neg hβ, if_pos hK]

theorem pvΓ_succK {K₁ β : O} (hβ : ¬ IsSuccLimit β) (n : ℕ) :
    pvΓ (K₁ + 1) β n = (veblen K₁)^[n] (prev (K₁ + 1) β + 1) := by
  unfold pvΓ
  have h1 : ¬ IsSuccLimit (K₁ + 1) := by
    rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ K₁
  have h2 : K₁ + 1 ≠ 0 := add_one_ne_zero' K₁
  rw [if_neg hβ, if_neg h1, if_neg h2, Ordinal.pred_add_one]

theorem pvΓ_succ_gt (K γ : O) {n : ℕ} (hn : 1 ≤ n) : veblen K γ < pvΓ K (γ + 1) n := by
  have hnl : ¬ IsSuccLimit (γ + 1) := by
    rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ γ
  rcases zero_or_succ_or_isSuccLimit K with rfl | ⟨K₁, rfl⟩ | hK
  · rw [pvΓ_zero_succ, veblen_zero_apply]
    have h2 : (2 : O) ≤ (n : O) + 1 := by
      have : (1 : O) ≤ (n : O) := by exact_mod_cast hn
      have h11 : (2 : O) = 1 + 1 := by norm_num
      rw [h11]; exact add_le_add this le_rfl
    calc ω ^ γ < ω ^ γ + ω ^ γ := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      _ = ω ^ γ * 2 := (mul_two_eq_add (ω ^ γ)).symm
      _ ≤ ω ^ γ * ((n : O) + 1) := mul_le_mul_right h2 _
  · rw [Order.succ_eq_add_one, pvΓ_succK hnl]
    have hge : prev (K₁ + 1) (γ + 1) + 1 ≤
        (veblen K₁)^[n] (prev (K₁ + 1) (γ + 1) + 1) := by
      clear * -
      induction n with
      | zero => exact le_rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']; exact ihm.trans (right_le_veblen _ _)
    refine lt_of_lt_of_le ?_ hge
    unfold prev; rw [if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
    exact lt_add_one _
  · rw [pvΓ_limK hK hnl, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
    exact lt_of_lt_of_le (lt_add_one _) (right_le_veblen _ _)

/-- Helper: `φ(K₁ + 1, β)[n]` is fixed by `φ(K', ·)` for `K' < K₁` and `n ≥ 1`. -/
theorem veblen_iter_fix {K₁ K' x : O} (hlt : K' < K₁) {n : ℕ} (hn : 1 ≤ n) :
    veblen K' ((veblen K₁)^[n] x) = (veblen K₁)^[n] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Function.iterate_succ_apply']
  exact veblen_veblen_of_lt hlt _

/-- Helper: tower Bachmann step for `φ(K₁ + 1, β)` below `Γ₀`. -/
theorem towerΓ {K₁ β₀ : O} (hKβ : veblen (K₁ + 1) β₀ < Γ₀) (hnl : ¬ IsSuccLimit β₀)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ∀ μ, IsSuccLimit μ →
      (veblen K₁)^[k] (prev (K₁ + 1) β₀ + 1) < μ → μ < veblen (K₁ + 1) β₀ →
      (veblen K₁)^[k] (prev (K₁ + 1) β₀ + 1) ≤ fsΓ μ n := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ihk =>
    intro _ μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hμl h1 h2
      have hμΓ : μ < Γ₀ := h2.trans hKβ
      obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
      have hc0' := canon_ne_zero_of_limit hcan hμl
      rw [fsΓ_canon hcan hc0' hμΓ n]
      set L := (veblen K₁)^[k + 1] (prev (K₁ + 1) β₀ + 1) with hL
      by_cases hζ : L ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      obtain ⟨e, he⟩ := veblen_eq_opow K₁ ((veblen K₁)^[k] (prev (K₁ + 1) β₀ + 1))
      rw [← Function.iterate_succ_apply' (veblen K₁) k, ← hL] at he
      have hec : e < c' := exp_gt (he ▸ hζ) (by rw [← he, ← hcan.1]; exact h1)
      have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c' ≤ μ := canon_le hcan
      have hQP : ω ^ c' < veblen (K₁ + 1) β₀ := lt_of_le_of_lt hQμ h2
      unfold prinΓ
      obtain ⟨f1, f2⟩ := nf c'
      set K' := invVeblen₁ c'
      set β' := invVeblen₂ c'
      have hK'_le : K' ≤ K₁ := by
        by_contra hgt
        have h1' : K₁ + 1 ≤ K' := Order.add_one_le_of_lt (not_le.1 hgt)
        have hp_le : prev (K₁ + 1) β₀ < ω ^ c' := by
          have hp_lt_L : prev (K₁ + 1) β₀ < L := by
            have hiter_ge : ∀ m : ℕ, prev (K₁ + 1) β₀ + 1 ≤
                (veblen K₁)^[m] (prev (K₁ + 1) β₀ + 1) := by
              intro m
              induction m with
              | zero => exact le_rfl
              | succ m ihm =>
                rw [Function.iterate_succ_apply']; exact ihm.trans (right_le_veblen _ _)
            exact (lt_add_one _).trans_le (hL ▸ hiter_ge (k + 1))
          exact hp_lt_L.trans hQ
        rcases h1'.lt_or_eq with hlt' | heq'
        · have hfix : veblen (K₁ + 1) (ω ^ c') = ω ^ c' := by
            rw [← f1]; exact veblen_veblen_of_lt hlt' _
          rcases zero_or_succ_or_isSuccLimit β₀ with rfl | ⟨γ, rfl⟩ | h'
          · exact not_lt.2 (veblen_le_veblen_iff_right.2 zero_le) (hfix.symm ▸ hQP)
          · unfold prev at hp_le
            rw [Order.succ_eq_add_one, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hp_le
            have hγ : γ < ω ^ c' := veblen_lt_veblen_iff_right.1 (hfix ▸ hp_le)
            have : veblen (K₁ + 1) (γ + 1) ≤ veblen (K₁ + 1) (ω ^ c') :=
              veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt hγ)
            rw [hfix] at this; exact not_lt.2 this (by rw [Order.succ_eq_add_one] at hQP; exact hQP)
          · exact absurd h' hnl
        · rw [← heq'] at f1
          rcases zero_or_succ_or_isSuccLimit β₀ with rfl | ⟨γ, rfl⟩ | h'
          · exact not_lt.2 (veblen_le_veblen_iff_right.2 zero_le) (f1.symm ▸ hQP)
          · unfold prev at hp_le
            rw [Order.succ_eq_add_one, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hp_le
            have hγ1 : γ < β' := veblen_lt_veblen_iff_right.1 (f1 ▸ hp_le)
            have hγ2 : β' < γ + 1 := veblen_lt_veblen_iff_right.1
              (by rw [Order.succ_eq_add_one] at hQP; exact f1.trans_lt hQP)
            exact not_lt.2 (Order.add_one_le_of_lt hγ1) hγ2
          · exact absurd h' hnl
      rcases hK'_le.lt_or_eq with hlt | hK'eq
      · have hfix : veblen K' L = L := veblen_iter_fix hlt (Nat.succ_pos k)
        have hLβ : L < β' := veblen_lt_veblen_iff_right.1 (hfix.trans_lt (hQ.trans_eq f1.symm))
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hLβ; exact absurd hLβ (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hLβ ⊢
          have hLγ : L ≤ γ := Order.lt_add_one_iff.1 hLβ
          exact (hLγ.trans (right_le_veblen K' γ)).trans (pvΓ_succ_gt K' γ hn).le
        · rw [pvΓ_limit hβl]
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          exact (ihμ β' hβμ hβl hLβ (hβμ.trans h2)).trans (right_le_veblen _ _)
      · -- `K' = K₁`
        set r := (veblen K₁)^[k] (prev (K₁ + 1) β₀ + 1)
        have hLr : L = veblen K₁ r := by rw [hL, Function.iterate_succ_apply']
        have f1' : veblen K₁ β' = ω ^ c' := by rw [← hK'eq]; exact f1
        have hrβ : r < β' := veblen_lt_veblen_iff_right.1 (hLr ▸ hQ.trans_eq f1'.symm)
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hrβ; exact absurd hrβ (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hrβ ⊢
          have hrγ : r ≤ γ := Order.lt_add_one_iff.1 hrβ
          rw [hLr, hK'eq]
          exact (veblen_le_veblen_iff_right.2 hrγ).trans (pvΓ_succ_gt K₁ γ hn).le
        · rw [pvΓ_limit hβl, hLr, hK'eq]
          apply veblen_le_veblen_iff_right.2
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          cases k with
          | zero =>
            change prev (K₁ + 1) β₀ + 1 ≤ fsΓ β' n
            have hβ'Γ : β' < Γ₀ := (hβμ.trans h2).trans hKβ
            by_cases hβ0 : β₀ = 0
            · unfold prev; rw [if_pos hβ0, zero_add]
              exact Order.one_le_iff_pos.2 (fsΓ_pos hβ'Γ hβl n)
            · have hp_fix : ∀ j < K₁ + 1, veblen j (prev (K₁ + 1) β₀) = prev (K₁ + 1) β₀ := by
                intro j hj; unfold prev; rw [if_neg hβ0]; exact veblen_veblen_of_lt hj _
              have hnotfix : ¬ (∀ j < K₁ + 1, veblen j β' = β') := by
                intro hfix
                have := hfix K₁ (lt_add_one K₁)
                exact f2.ne (this.symm.trans f1')
              exact Order.add_one_le_of_lt (above_fix_lt (lt_of_le_of_lt (zero_le : 0 ≤ K₁) (lt_add_one K₁))
                hp_fix β' hβ'Γ ((lt_add_one _).trans hrβ) hβl hnotfix n hn)
          | succ k' =>
            exact ihk (Nat.succ_pos k') β' hβl hrβ (hβμ.trans h2)

/-- Core Bachmann property on principal ordinals `ω ^ c < Γ₀` for `n ≥ 1`. -/
theorem bach_coreΓ {c : O} (hc0 : c ≠ 0) (hcΓ : ω ^ c < Γ₀) {n : ℕ} (hn : 1 ≤ n)
    (ihβ : IsSuccLimit (invVeblen₂ c) → ∀ β, fsΓ (invVeblen₂ c) n < β → β < invVeblen₂ c →
      IsSuccLimit β → fsΓ (invVeblen₂ c) n ≤ fsΓ β n)
    (ihK : IsSuccLimit (invVeblen₁ c) → ∀ β, fsΓ (invVeblen₁ c) n < β → β < invVeblen₁ c →
      IsSuccLimit β → fsΓ (invVeblen₁ c) n ≤ fsΓ β n) :
    ∀ μ, IsSuccLimit μ → prinΓ c n < μ → μ < ω ^ c → prinΓ c n ≤ fsΓ μ n := by
  unfold prinΓ
  obtain ⟨e1, e2⟩ := nf c
  set K := invVeblen₁ c
  set β₀ := invVeblen₂ c
  by_cases hlβ : IsSuccLimit β₀
  · rw [pvΓ_limit hlβ]
    set L := veblen K (fsΓ β₀ n) with hL
    intro μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hμl h1 h2
      have hμΓ : μ < Γ₀ := h2.trans hcΓ
      obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
      have hc0' := canon_ne_zero_of_limit hcan hμl
      rw [fsΓ_canon hcan hc0' hμΓ n]
      by_cases hζ : L ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      obtain ⟨e, he⟩ := veblen_eq_opow K (fsΓ β₀ n)
      rw [← hL] at he
      have hec : e < c' := exp_gt (he ▸ hζ) (by rw [← he, ← hcan.1]; exact h1)
      have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c' ≤ μ := canon_le hcan
      have hQP : ω ^ c' < ω ^ c := lt_of_le_of_lt hQμ h2
      unfold prinΓ
      obtain ⟨f1, f2⟩ := nf c'
      set K' := invVeblen₁ c'
      set β' := invVeblen₂ c'
      rcases lt_trichotomy K' K with hlt | heq | hgt
      · have hfix : veblen K' L = L := veblen_veblen_of_lt hlt _
        have hLβ : L < β' := veblen_lt_veblen_iff_right.1 (hfix.trans_lt (hQ.trans_eq f1.symm))
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hLβ; exact absurd hLβ (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hLβ ⊢
          have hLγ : L ≤ γ := Order.lt_add_one_iff.1 hLβ
          exact (hLγ.trans (right_le_veblen K' γ)).trans (pvΓ_succ_gt K' γ hn).le
        · rw [pvΓ_limit hβl]
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          exact (ihμ β' hβμ hβl hLβ (hβμ.trans h2)).trans (right_le_veblen _ _)
      · have f1' : veblen K β' = ω ^ c' := by rw [← heq]; exact f1
        have hlow : fsΓ β₀ n < β' := veblen_lt_veblen_iff_right.1 (hQ.trans_eq f1'.symm)
        have hup : β' < β₀ := veblen_lt_veblen_iff_right.1 (f1'.trans_lt (hQP.trans_eq e1.symm))
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hlow; exact absurd hlow (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hlow ⊢
          have hlγ : fsΓ β₀ n ≤ γ := Order.lt_add_one_iff.1 hlow
          rw [heq]
          exact (veblen_le_veblen_iff_right.2 hlγ).trans (pvΓ_succ_gt K γ hn).le
        · rw [pvΓ_limit hβl, heq]
          exact veblen_le_veblen_iff_right.2 (ihβ hlβ β' hlow hup hβl)
      · exfalso
        have hfix : ∀ j < K + 1, veblen j (ω ^ c') = ω ^ c' := by
          intro j hj; rw [← f1]
          exact veblen_veblen_of_lt (lt_of_lt_of_le hj (Order.add_one_le_of_lt hgt)) _
        have hfixK : veblen K (ω ^ c') = ω ^ c' := hfix K (lt_add_one K)
        have hQβ : ω ^ c' < β₀ := by
          have : veblen K (ω ^ c') < veblen K β₀ := by rw [hfixK, e1]; exact hQP
          exact veblen_lt_veblen_iff_right.1 this
        have hlowQ : fsΓ β₀ n < ω ^ c' := by
          have : veblen K (fsΓ β₀ n) < veblen K (ω ^ c') := by rw [hfixK]; exact hQ
          exact veblen_lt_veblen_iff_right.1 this
        have hnotfix : ¬ (∀ j < K + 1, veblen j β₀ = β₀) := by
          intro h; exact e2.ne ((h K (lt_add_one K)).symm.trans e1)
        have := above_fix_lt (lt_of_le_of_lt (zero_le : 0 ≤ K) (lt_add_one K)) hfix β₀
          (e2.trans hcΓ) hQβ hlβ hnotfix n hn
        exact absurd hlowQ (not_lt.2 this.le)
  -- Non-limit `β₀`: split on `K = 0`, `K = K₁ + 1`, `IsSuccLimit K`
  rcases zero_or_succ_or_isSuccLimit K with hK0 | ⟨K₁, hK1⟩ | hlK
  · have hβc : β₀ = c := by
      have := e1; rw [hK0, veblen_zero_apply] at this
      exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 this.le)
        ((opow_le_opow_iff_right one_lt_omega0).1 this.ge)
    rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨d, hd⟩ | h'
    · exact absurd (hβc ▸ h0) hc0
    · rw [Order.succ_eq_add_one] at hd
      rw [hK0, ← hd, pvΓ_zero_succ]
      have hcd : c = d + 1 := hβc ▸ hd.symm
      intro μ hμl h1 h2
      obtain ⟨ζ'', c'', hcan''⟩ := exists_canon μ hμl.ne_bot
      have hc''0 := canon_ne_zero_of_limit hcan'' hμl
      rw [fsΓ_canon hcan'' hc''0 (h2.trans hcΓ)]
      refine le_trans ?_ le_self_add
      have hc''c : c'' < c := (opow_lt_opow_iff_right one_lt_omega0).1
        (lt_of_le_of_lt (canon_le hcan'') h2)
      rw [hcd] at hc''c
      have hdd : c'' ≤ d := Order.lt_add_one_iff.1 hc''c
      rcases hdd.lt_or_eq with hlt | rfl
      · by_contra hcon
        rw [not_le] at hcon
        have hM : ω ^ (c'' + 1) ∣ ω ^ d * ((n : O) + 1) :=
          dvd_mul_of_dvd_left (opow_dvd (Order.add_one_le_of_lt hlt)) _
        have := gap hM hcon
        rw [← hcan''.1] at this
        exact absurd h1 (not_lt.2 this.le)
      · obtain ⟨q, hq, hμq⟩ := canon_mul hcan''
        rw [hq]
        have : ω ^ c'' * ((n : O) + 1) < ω ^ c'' * (q + 1) := by rw [← hμq]; exact h1
        have hlt := lt_of_mul_lt_mul_left' this
        exact mul_le_mul_right (Order.lt_add_one_iff.1 hlt) _
    · exact absurd h' hlβ
  · rw [Order.succ_eq_add_one] at hK1
    rw [← hK1, pvΓ_succK hlβ]
    intro μ hμl h1 h2
    exact towerΓ (hK1 ▸ e1 ▸ hcΓ) hlβ hn n hn μ hμl h1 (hK1 ▸ e1.symm ▸ h2)
  · -- `IsSuccLimit K`, `¬ IsSuccLimit β₀`
    rw [pvΓ_limK hlK hlβ]
    set arg := if β₀ = 0 then 0 else veblen K (Ordinal.pred β₀) + 1 with harg
    set L := veblen (fsΓ K n) arg with hL
    have hKΓ : K < Γ₀ := (invVeblen₁_lt_of_lt_gamma0 hcΓ).trans hcΓ
    have hfsK_lt : fsΓ K n < K := fsΓ_lt hKΓ hlK n
    intro μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hμl h1 h2
      have hμΓ : μ < Γ₀ := h2.trans hcΓ
      obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
      have hc0' := canon_ne_zero_of_limit hcan hμl
      rw [fsΓ_canon hcan hc0' hμΓ n]
      by_cases hζ : L ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      obtain ⟨e, he⟩ := veblen_eq_opow (fsΓ K n) arg
      rw [← hL] at he
      have hec : e < c' := exp_gt (he ▸ hζ) (by rw [← he, ← hcan.1]; exact h1)
      have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c' ≤ μ := canon_le hcan
      have hQP : ω ^ c' < ω ^ c := lt_of_le_of_lt hQμ h2
      unfold prinΓ
      obtain ⟨f1, f2⟩ := nf c'
      set K' := invVeblen₁ c'
      set β' := invVeblen₂ c'
      -- First prove `K' < K`
      have hK'_lt_K : K' < K := by
        by_contra hge
        have hKK' : K ≤ K' := not_lt.1 hge
        have hprev_lt : prev K β₀ < ω ^ c' := by
          unfold prev
          split_ifs with hβ0
          · exact opow_pos c' omega0_pos
          · have : veblen K (Ordinal.pred β₀) < L := by
              rw [hL, harg, if_neg hβ0]
              exact lt_of_lt_of_le (lt_add_one _) (right_le_veblen _ _)
            exact this.trans hQ
        rcases hKK'.lt_or_eq with hlt' | heq'
        · have hfix : veblen K (ω ^ c') = ω ^ c' := by rw [← f1]; exact veblen_veblen_of_lt hlt' _
          rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
          · rw [h0] at e1; exact not_lt.2 (veblen_le_veblen_iff_right.2 zero_le) (hfix.symm ▸ e1 ▸ hQP)
          · rw [Order.succ_eq_add_one] at hγ
            unfold prev at hprev_lt
            rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt
            have hγlt : γ < ω ^ c' := veblen_lt_veblen_iff_right.1 (hfix ▸ hprev_lt)
            have : veblen K (γ + 1) ≤ veblen K (ω ^ c') :=
              veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt hγlt)
            rw [hfix] at this
            rw [← hγ] at e1; exact not_lt.2 this (e1 ▸ hQP)
          · exact absurd h' hlβ
        · rw [← heq'] at f1
          rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
          · rw [h0] at e1; exact not_lt.2 (veblen_le_veblen_iff_right.2 zero_le) (f1.symm ▸ e1 ▸ hQP)
          · rw [Order.succ_eq_add_one] at hγ
            unfold prev at hprev_lt
            rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt
            have hγ1 : γ < β' := veblen_lt_veblen_iff_right.1 (f1 ▸ hprev_lt)
            rw [← hγ] at e1
            have hγ2 : β' < γ + 1 := veblen_lt_veblen_iff_right.1 (f1.trans_lt (e1 ▸ hQP))
            exact not_lt.2 (Order.add_one_le_of_lt hγ1) hγ2
          · exact absurd h' hlβ
      -- Also note `arg ≤ fsΓ β' n` whenever `arg < β'`, `IsSuccLimit β'`, `β' < ω^c`
      have harg_le_fs : ∀ δ, IsSuccLimit δ → arg < δ → δ < ω ^ c → arg ≤ fsΓ δ n := by
        intro δ hδl hargδ hδω
        dsimp [arg]
        split_ifs with hβ0
        · exact zero_le
        · have hp_fix : ∀ j < K, veblen j (veblen K (Ordinal.pred β₀)) = veblen K (Ordinal.pred β₀) :=
            fun j hj => veblen_veblen_of_lt hj _
          have hnotfix : ¬ (∀ j < K, veblen j δ = δ) := by
            intro hfix
            have hpred : Ordinal.pred β₀ + 1 = β₀ := by
              rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
              · exact absurd h0 hβ0
              · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
              · exact absurd h' hlβ
            have hδ_gt : veblen K (Ordinal.pred β₀) < δ := (lt_add_one _).trans (by
              rw [harg, if_neg hβ0] at hargδ; exact hargδ)
            have hge : veblen K β₀ ≤ δ := by
              rw [← hpred]
              exact veblen_succ_le_of_fix (pos_iff_ne_zero.2 hlK.ne_bot) hfix hδ_gt
            exact not_lt.2 hge (e1 ▸ hδω)
          exact Order.add_one_le_of_lt (above_fix_lt (pos_iff_ne_zero.2 hlK.ne_bot) hp_fix δ
            (hδω.trans hcΓ) ((lt_add_one _).trans (by rw [harg, if_neg hβ0] at hargδ; exact hargδ))
            hδl hnotfix n hn)
      -- Now trichotomy between `K'` and `fsΓ K n`
      rcases lt_trichotomy K' (fsΓ K n) with hlt | heq | hgt
      · have hfix : veblen K' L = L := veblen_veblen_of_lt hlt _
        have hLβ : L < β' := veblen_lt_veblen_iff_right.1 (hfix.trans_lt (hQ.trans_eq f1.symm))
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hLβ; exact absurd hLβ (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hLβ ⊢
          have hLγ : L ≤ γ := Order.lt_add_one_iff.1 hLβ
          exact (hLγ.trans (right_le_veblen K' γ)).trans (pvΓ_succ_gt K' γ hn).le
        · rw [pvΓ_limit hβl]
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          exact (ihμ β' hβμ hβl hLβ (hβμ.trans h2)).trans (right_le_veblen _ _)
      · have f1' : veblen (fsΓ K n) β' = ω ^ c' := by rw [← heq]; exact f1
        have hargβ : arg < β' := veblen_lt_veblen_iff_right.1 (hQ.trans_eq f1'.symm)
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hargβ; exact absurd hargβ (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hargβ ⊢
          have hargγ : arg ≤ γ := Order.lt_add_one_iff.1 hargβ
          rw [heq]
          exact (veblen_le_veblen_iff_right.2 hargγ).trans (pvΓ_succ_gt (fsΓ K n) γ hn).le
        · rw [pvΓ_limit hβl, heq]
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          exact veblen_le_veblen_iff_right.2 (harg_le_fs β' hβl hargβ (hβμ.trans h2))
      · -- `fsΓ K n < K' < K`
        have hprev_lt_β' : prev K β₀ < β' ∨ β₀ = 0 := by
          by_cases hβ0 : β₀ = 0
          · exact Or.inr hβ0
          · left
            have hp_fixK' : veblen K' (prev K β₀) = prev K β₀ := by
              unfold prev; rw [if_neg hβ0]; exact veblen_veblen_of_lt hK'_lt_K _
            have hp_lt_Q : prev K β₀ < ω ^ c' := by
              have : prev K β₀ < L := by
                unfold prev; rw [if_neg hβ0, hL, harg, if_neg hβ0]
                exact lt_of_lt_of_le (lt_add_one _) (right_le_veblen _ _)
              exact this.trans hQ
            exact veblen_lt_veblen_iff_right.1 (hp_fixK'.trans_lt (hp_lt_Q.trans_eq f1.symm))
        rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
        · -- `β' = 0`: can only happen when `β₀ = 0` (since `prev K β₀ < 0` is impossible)
          have hβ0 : β₀ = 0 := by
            rcases hprev_lt_β' with h | h
            · rw [hβ'0] at h; exact absurd h (not_lt.2 zero_le)
            · exact h
          have hL0 : L = veblen (fsΓ K n) 0 := by rw [hL, harg, if_pos hβ0]
          rw [hL0]
          rcases zero_or_succ_or_isSuccLimit K' with hK'0 | ⟨K₁, hK1⟩ | hK'l
          · rw [hK'0] at hgt; exact absurd hgt (not_lt.2 zero_le)
          · rw [Order.succ_eq_add_one] at hK1
            have hle1 : fsΓ K n ≤ K₁ := Order.lt_add_one_iff.1 (hK1 ▸ hgt)
            rw [← hK1, pvΓ_succK (by rw [hβ'0]; exact not_isSuccLimit_zero)]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            rw [Function.iterate_succ_apply']
            have hge1 : (0 : O) ≤ (veblen K₁)^[m] (prev (K₁ + 1) β' + 1) := zero_le
            exact (veblen_le_left hle1 0).trans (veblen_le_veblen_iff_right.2 hge1)
          · rw [pvΓ_limK hK'l (by rw [hβ'0]; exact not_isSuccLimit_zero), if_pos hβ'0]
            exact veblen_le_left (ihK hlK K' hgt hK'_lt_K hK'l) 0
        · -- `β' = γ + 1`
          rw [Order.succ_eq_add_one] at hγ
          have harg_le_prev' : arg ≤ prev K' β' + 1 := by
            dsimp [arg]
            split_ifs with hβ0
            · exact zero_le
            · have hp_lt_β' : veblen K (Ordinal.pred β₀) < γ + 1 := by
                rcases hprev_lt_β' with h | h
                · unfold prev at h; rw [if_neg hβ0, ← hγ] at h; exact h
                · exact absurd h hβ0
              have hp_le_γ : veblen K (Ordinal.pred β₀) ≤ γ := Order.lt_add_one_iff.1 hp_lt_β'
              have : veblen K (Ordinal.pred β₀) ≤ prev K' β' := by
                unfold prev; rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
                exact hp_le_γ.trans (right_le_veblen K' γ)
              exact add_le_add this le_rfl
          rcases zero_or_succ_or_isSuccLimit K' with hK'0 | ⟨K₁, hK1⟩ | hK'l
          · rw [hK'0] at hgt; exact absurd hgt (not_lt.2 zero_le)
          · rw [Order.succ_eq_add_one] at hK1
            have hle1 : fsΓ K n ≤ K₁ := Order.lt_add_one_iff.1 (hK1 ▸ hgt)
            rw [← hK1, pvΓ_succK (by rw [← hγ, ← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ γ)]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            rw [Function.iterate_succ_apply']
            have hge : prev (K₁ + 1) β' + 1 ≤ (veblen K₁)^[m] (prev (K₁ + 1) β' + 1) := by
              clear * -
              induction m with
              | zero => exact le_rfl
              | succ j ihj => rw [Function.iterate_succ_apply']; exact ihj.trans (right_le_veblen _ _)
            exact (veblen_le_left hle1 arg).trans
              (veblen_le_veblen_iff_right.2 ((hK1 ▸ harg_le_prev').trans hge))
          · rw [pvΓ_limK hK'l (by rw [← hγ, ← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ γ),
              if_neg (by rw [← hγ]; exact add_one_ne_zero' γ)]
            have hprev_eq : veblen K' (Ordinal.pred β') + 1 = prev K' β' + 1 := by
              unfold prev; rw [if_neg (by rw [← hγ]; exact add_one_ne_zero' γ)]
            rw [hprev_eq]
            exact (veblen_le_left (ihK hlK K' hgt hK'_lt_K hK'l) arg).trans
              (veblen_le_veblen_iff_right.2 harg_le_prev')
        · -- `IsSuccLimit β'`
          rw [pvΓ_limit hβl]
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          have harg_le_fs' : arg ≤ fsΓ β' n := by
            by_cases hβ0 : β₀ = 0
            · dsimp [arg]; rw [if_pos hβ0]; exact zero_le
            · have hp_lt_β' : veblen K (Ordinal.pred β₀) < β' := by
                rcases hprev_lt_β' with h | h
                · unfold prev at h; rwa [if_neg hβ0] at h
                · exact absurd h hβ0
              have harg_lt_β' : arg < β' := by
                dsimp [arg]; rw [if_neg hβ0]; exact hβl.add_one_lt hp_lt_β'
              exact harg_le_fs β' hβl harg_lt_β' (hβμ.trans h2)
          exact (veblen_le_left hgt.le arg).trans (veblen_le_veblen_iff_right.2 harg_le_fs')

/-- **The Bachmann property on `Γ₀`, for every `n ≥ 1`.** -/
theorem bachmannΓ : ∀ α : O, α < Γ₀ → IsSuccLimit α → ∀ n, 1 ≤ n →
    ∀ β, fsΓ α n < β → β < α → IsSuccLimit β → fsΓ α n ≤ fsΓ β n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl n hn β h1 h2 hβ
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : ω ^ c ≤ α := canon_le hcan
    have hcΓ : ω ^ c < Γ₀ := lt_of_le_of_lt hcα hα
    rw [fsΓ_canon hcan hc0 hα] at h1 ⊢
    have hζβ : ζ ≤ β := le_self_add.trans h1.le
    set β' := β - ζ
    have eβ : ζ + β' = β := Ordinal.add_sub_cancel_of_le hζβ
    have hγβ : prinΓ c n < β' := by rw [← eβ] at h1; exact (add_lt_add_iff_left ζ).1 h1
    have hβc : β' < ω ^ c := by
      rw [← eβ, hcan.1] at h2; exact (add_lt_add_iff_left ζ).1 h2
    have hβl : IsSuccLimit β' :=
      isSuccLimit_sub hβ hζβ (fun h => by rw [h] at h1; exact absurd h1 (not_lt.2 le_self_add))
    obtain ⟨ζ'', c'', hcan''⟩ := exists_canon β' hβl.ne_bot
    have hc''0 := canon_ne_zero_of_limit hcan'' hβl
    have hcanβ := canon_add hcan hβc hcan''
    rw [eβ] at hcanβ
    rw [fsΓ_canon hcanβ hc''0 (h2.trans hα), add_assoc, ← fsΓ_canon hcan'' hc''0 (hβc.trans hcΓ)]
    have hβ₀α : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) hcα
    have hKα : invVeblen₁ c < α := lt_of_lt_of_le (invVeblen₁_lt_of_lt_gamma0 hcΓ) hcα
    exact add_le_add_right (bach_coreΓ hc0 hcΓ hn
      (fun hβ₀ => ih _ hβ₀α (hβ₀α.trans hα) hβ₀ n hn)
      (fun hK => ih _ hKα (hKα.trans hα) hK n hn)
      β' hβl hγβ hβc) ζ

/-- **Convergence of `fsΓ` on `Γ₀`**: `⨆ n, fsΓ α n = α` for every limit `α < Γ₀`. -/
theorem iSup_fsΓ : ∀ α < Γ₀, IsSuccLimit α → ⨆ n : ℕ, fsΓ α n = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim
    apply le_antisymm
    · exact Ordinal.iSup_le fun n => (fsΓ_lt hα hlim n).le
    · obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
      have hc0 := canon_ne_zero_of_limit hcan hlim
      have hcα : ω ^ c ≤ α := canon_le hcan
      have hcΓ : ω ^ c < Γ₀ := lt_of_le_of_lt hcα hα
      have hfs : ∀ n, fsΓ α n = ζ + prinΓ c n := fun n => fsΓ_canon hcan hc0 hα n
      simp_rw [hfs]
      rw [hcan.1]
      suffices hprin : ω ^ c ≤ ⨆ n : ℕ, prinΓ c n by
        refine le_trans (add_le_add le_rfl hprin) ?_
        rw [← (isNormal_add_right ζ).map_iSup Ordinal.bddAbove_of_small]
      unfold prinΓ
      obtain ⟨e1, e2⟩ := nf c
      set K := invVeblen₁ c
      set β₀ := invVeblen₂ c
      rw [← e1]
      by_cases hlβ : IsSuccLimit β₀
      · simp_rw [pvΓ_limit hlβ]
        have hβ_lt : β₀ < α := lt_of_lt_of_le e2 hcα
        conv_lhs => rw [← ih β₀ hβ_lt (hβ_lt.trans hα) hlβ]
        rw [(isNormal_veblen K).map_iSup Ordinal.bddAbove_of_small]
      · rcases zero_or_succ_or_isSuccLimit K with hK0 | ⟨K₁, hK1⟩ | hlK
        · have hβc : β₀ = c := by
            have := e1; rw [hK0, veblen_zero_apply] at this
            exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 this.le)
              ((opow_le_opow_iff_right one_lt_omega0).1 this.ge)
          rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨d, hd⟩ | h'
          · exact absurd (hβc ▸ h0) hc0
          · rw [Order.succ_eq_add_one] at hd
            simp_rw [hK0, ← hd, pvΓ_zero_succ]
            rw [veblen_zero_apply, opow_add, opow_one]
            apply le_of_forall_lt
            intro μ hμ
            have hmul : ω ^ d * ω = ⨆ n : ℕ, ω ^ d * (n : O) := by
              rw [← (isNormal_mul_right (opow_pos d omega0_pos)).map_iSup Ordinal.bddAbove_of_small,
                Ordinal.iSup_natCast]
            rw [hmul] at hμ
            obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hμ
            exact lt_of_lt_of_le hn (le_trans (mul_le_mul_right le_self_add _)
              (Ordinal.le_iSup (fun n : ℕ => ω ^ d * ((n : O) + 1)) n))
          · exact absurd h' hlβ
        · rw [Order.succ_eq_add_one] at hK1
          simp_rw [← hK1, pvΓ_succK hlβ]
          set S := ⨆ n : ℕ, (veblen K₁)^[n] (prev (K₁ + 1) β₀ + 1)
          have hfix1 : veblen K₁ S = S := by
            apply le_antisymm
            · rw [(isNormal_veblen K₁).map_iSup Ordinal.bddAbove_of_small]
              exact Ordinal.iSup_le fun n => by
                rw [← Function.iterate_succ_apply' (veblen K₁) n]
                exact Ordinal.le_iSup (fun n : ℕ => (veblen K₁)^[n] (prev (K₁ + 1) β₀ + 1)) (n + 1)
            · exact right_le_veblen K₁ S
          have hfix : ∀ j < K₁ + 1, veblen j S = S := by
            intro j hj
            rcases (Order.lt_add_one_iff.1 hj).lt_or_eq with hlt | rfl
            · rw [← hfix1, veblen_veblen_of_lt hlt]
            · exact hfix1
          have hKpos : 0 < K₁ + 1 := lt_of_le_of_lt (zero_le : 0 ≤ K₁) (lt_add_one K₁)
          have hprev_lt : prev (K₁ + 1) β₀ < S :=
            lt_of_lt_of_le (lt_add_one _) (Ordinal.le_iSup (fun n : ℕ => (veblen K₁)^[n] (prev (K₁ + 1) β₀ + 1)) 0)
          rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
          · rw [h0]; exact veblen_zero_le_of_fix hKpos hfix
          · rw [Order.succ_eq_add_one] at hγ
            unfold prev at hprev_lt
            rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt
            rw [← hγ]
            exact veblen_succ_le_of_fix hKpos hfix hprev_lt
          · exact absurd h' hlβ
        · simp_rw [pvΓ_limK hlK hlβ]
          set arg := if β₀ = 0 then 0 else veblen K (Ordinal.pred β₀) + 1
          set S := ⨆ n : ℕ, veblen (fsΓ K n) arg
          have hK_lt : K < α := lt_of_lt_of_le (invVeblen₁_lt_of_lt_gamma0 hcΓ) hcα
          have hsupK : ⨆ n : ℕ, fsΓ K n = K := ih K hK_lt (hK_lt.trans hα) hlK
          have hfix : ∀ j < K, veblen j S = S := by
            intro j hj
            rw [← hsupK] at hj
            obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hj
            apply le_antisymm
            · rw [(isNormal_veblen j).map_iSup Ordinal.bddAbove_of_small]
              apply Ordinal.iSup_le
              intro n
              have hmn : j < fsΓ K (max m n) :=
                lt_of_lt_of_le hm (fsΓ_mono (hK_lt.trans hα) hlK (le_max_left m n))
              calc veblen j (veblen (fsΓ K n) arg)
                  ≤ veblen j (veblen (fsΓ K (max m n)) arg) :=
                    veblen_le_veblen_iff_right.2 (veblen_le_left
                      (fsΓ_mono (hK_lt.trans hα) hlK (le_max_right m n)) arg)
                _ = veblen (fsΓ K (max m n)) arg := veblen_veblen_of_lt hmn arg
                _ ≤ S := Ordinal.le_iSup (fun n : ℕ => veblen (fsΓ K n) arg) (max m n)
            · exact right_le_veblen j S
          rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
          · rw [h0]
            exact veblen_zero_le_of_fix (pos_iff_ne_zero.2 hlK.ne_bot) hfix
          · rw [Order.succ_eq_add_one] at hγ
            have hprev_lt : veblen K γ < S := by
              have : veblen K γ + 1 ≤ veblen (fsΓ K 0) arg := by
                dsimp [arg]
                rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
                exact right_le_veblen _ _
              exact lt_of_lt_of_le (lt_add_one _)
                (this.trans (Ordinal.le_iSup (fun n : ℕ => veblen (fsΓ K n) arg) 0))
            rw [← hγ]
            exact veblen_succ_le_of_fix (pos_iff_ne_zero.2 hlK.ne_bot) hfix hprev_lt
          · exact absurd h' hlβ

/-- **Exact agreement with A-R1097's Veblen system below `φ(ω, 0)`.** -/
theorem fsΓ_eq_veblen : ∀ α < veblen ω 0, ∀ n, fsΓ α n = HardyVisibility.Veblen.fs α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα n
    by_cases h0 : α = 0
    · subst h0
      have e1 := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepΓ 0) n
      have e2 := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) HardyVisibility.Veblen.step 0) n
      change fsΓ 0 n = _ at e1
      change HardyVisibility.Veblen.fs 0 n = _ at e2
      rw [e1, e2]; unfold stepΓ HardyVisibility.Veblen.step stepAuxΓ HardyVisibility.Veblen.stepAux
      have hex0 : ex 0 = 0 := by
        unfold ex; simp
      rw [hex0, if_pos rfl, if_pos rfl]
    · obtain ⟨ζ, c, hcan⟩ := exists_canon α h0
      by_cases hc0 : c = 0
      · have e1 := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepΓ α) n
        have e2 := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) HardyVisibility.Veblen.step α) n
        change fsΓ α n = _ at e1
        change HardyVisibility.Veblen.fs α n = _ at e2
        rw [e1, e2]; unfold stepΓ HardyVisibility.Veblen.step stepAuxΓ HardyVisibility.Veblen.stepAux
        rw [(pre_ex_eq hcan).2, hc0, if_pos rfl, if_pos rfl]
      · have hαΓ : α < Γ₀ := hα.trans (by
          have h1 : (1 : O) < Γ₀ := by
            have := DeepTermCompare3.natC_lt 1
            rwa [(DeepTermCompare3.natC_spec 1).2, Nat.cast_one] at this
          have h0 : (0 : O) < Γ₀ := lt_trans zero_lt_one h1
          have hω : (ω : O) < Γ₀ := by
            have := DeepTermCompare3.power_lt (DeepTermCompare3.natC_spec 1).1 (DeepTermCompare3.natC_lt 1)
            rwa [(FiniteArityVeblenCode.power_spec (DeepTermCompare3.natC_spec 1).1).2,
              (DeepTermCompare3.natC_spec 1).2, Nat.cast_one, opow_one] at this
          exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 h0)
            (by
              have hfix : veblen Γ₀ 0 = Γ₀ := by simp
              rw [← hfix, veblen_veblen_of_lt hω 0]))
        rw [fsΓ_canon hcan hc0 hαΓ n, HardyVisibility.Veblen.fs_canon hcan hc0 n]
        congr 1
        unfold prinΓ HardyVisibility.Veblen.prin pvΓ HardyVisibility.Veblen.pv
        have hβlt : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) (canon_le hcan)
        by_cases hlβ : IsSuccLimit (invVeblen₂ c)
        · rw [if_pos hlβ, if_pos hlβ, ih _ hβlt (hβlt.trans hα) n]
        · rw [if_neg hlβ, if_neg hlβ]
          have hKω : invVeblen₁ c < ω := by
            have hwc : ω ^ c < veblen ω 0 := lt_of_le_of_lt (canon_le hcan) hα
            rw [← (nf c).1] at hwc
            by_contra hge
            have hle := veblen_le_left (not_lt.1 hge) 0
            exact not_lt.2 (hle.trans (veblen_le_veblen_iff_right.2 zero_le)) hwc
          have hKnl : ¬ IsSuccLimit (invVeblen₁ c) := by
            intro h
            have : ω ≤ invVeblen₁ c := omega0_le_of_isSuccLimit h
            exact not_lt.2 this hKω
          rw [if_neg hKnl]
          rfl

/-! ### The clamped `FundSys` on `Γ₀` -/

/-- `fsΓ` clamped to `0` at `n < 2` (since domination requires `m ≥ 2` and Bachmann requires `n ≥ 1`). -/
def fsΓC (α : O) (n : ℕ) : O := if n < 2 then 0 else fsΓ α n

theorem fsΓC_of_ge {α : O} {n : ℕ} (h : 2 ≤ n) : fsΓC α n = fsΓ α n := by
  unfold fsΓC; rw [if_neg (by omega)]

/-- The binary Veblen `FundSys` on `Γ₀`. -/
def sysΓ : FundSys where
  fs := fsΓC
  B := Γ₀
  lt l hl hlim n := by
    unfold fsΓC; split_ifs with h
    · exact pos_iff_ne_zero.2 hlim.ne_bot
    · exact fsΓ_lt hl hlim n
  mono l hl hlim n := by
    unfold fsΓC; split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le
    · omega
    · exact (lt_mono_posΓ l hl hlim n).2.2
  bach l hl hlim n β h1 h2 hβ := by
    unfold fsΓC at h1 ⊢
    by_cases h : n < 2
    · simp [h]
    · simp only [h, ↓reduceIte] at h1 ⊢
      exact bachmannΓ l hl hlim n (by omega) β h1 h2 hβ

/-- The Hardy functions of `sysΓ` and `fsΓ` agree from input `2` on. -/
theorem hardy_sysΓ : ∀ α < Γ₀, ∀ m, 2 ≤ m → hardy sysΓ.fs α m = hardy fsΓ α m := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα m hm
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · rw [hardy_zero, hardy_zero]
    · rw [Order.succ_eq_add_one, hardy_succ, hardy_succ]
      exact ih β (lt_add_one β) ((lt_add_one β).trans hα) (m + 1) (by omega)
    · have hlt1 : sysΓ.fs α m < α := sysΓ.lt α hα hlim m
      have hlt2 : fsΓ α m < α := fsΓ_lt hα hlim m
      rw [hardy_limit sysΓ.fs hlim hlt1, hardy_limit fsΓ hlim hlt2]
      have heq : sysΓ.fs α m = fsΓ α m := fsΓC_of_ge hm
      rw [heq]
      exact ih _ hlt2 (hlt2.trans hα) m hm

/-! ## Section 2: General `DeepItems` Hardy visibility and BLP validity -/

open QiEvaluator RawBLPWellFormed RawOrderedCopy LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)
open LogicUnity.CrossRepo.DeepItems (Cursor Placed)

/-- Stepping a `Computes` derivation along a finite sequence of `M`-moves. -/
theorem computes_of_moves : ∀ {n : ℕ} {p q : Pat} {m v : ℕ},
    moves n p = some q → Computes p m v → Computes q m v
  | 0, p, q, _, _, hm, run => by
    simp only [moves, Option.some.injEq] at hm
    rwa [← hm]
  | n + 1, p, q, m, v, hm, run => by
    simp only [moves] at hm
    split at hm
    · rename_i hcase
      cases hM : M p with
      | none => simp [hM] at hm
      | some p' =>
        simp only [hM, Option.bind_some] at hm
        cases run with
        | zero tag _ => rw [hcase] at tag; cases tag
        | del tag _ => rw [hcase] at tag; cases tag
        | succ tag _ _ _ _ => rw [hcase] at tag; cases tag
        | lim tag _ _ => rw [hcase] at tag; cases tag
        | trans _ hM' sub =>
          rw [hM] at hM'
          cases Option.some.inj hM'
          exact computes_of_moves hm sub
    · cases hm

private theorem trace_mono_deep {g : ℕ → ℕ} {N : ℕ} (step : ∀ i < N, g i < g (i + 1))
    {i j : ℕ} (ij : i ≤ j) (jN : j ≤ N) : g i ≤ g j := by
  induction j with
  | zero => rw [Nat.le_zero.1 ij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (step j (by omega)).le
    · rw [le_antisymm ij h]

private theorem isSuccLimit_of_lt_iSup {α : O} {g : ℕ → O}
    (hlt : ∀ m, g m < α) (hsup : ⨆ m, g m = α) : IsSuccLimit α := by
  rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
  · exact absurd (hlt 0) (not_lt.2 zero_le)
  · exfalso
    have hltβ : β < ⨆ m, g m := by rw [hsup, Order.succ_eq_add_one]; exact lt_add_one β
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hltβ
    exact not_lt.2 (Order.add_one_le_of_lt hm) (by rw [Order.succ_eq_add_one] at hlt; exact hlt m)
  · exact hlim

/-- **General `DeepItems` Hardy visibility.** For any Bachmann system `S` and any fragment
`Frag : Roots → Prop` closed under leaf-peeling, `Move`, and `Lim` on which `S` is dominated
by the term rule, Qi's numeric evaluator on `t.rows` dominates `hardy S.fs t.eval.val`. -/
theorem hardy_le_output_deep (S : FundSys) (Frag : Roots → Prop)
    (hnode : ∀ i : Roots, Frag (.node i .nil) → Frag i)
    (hmove : ∀ {t u : Roots}, Frag t → Term.Move .nil t u → Frag u)
    (hlimF : ∀ {t : Roots} {f : ℕ → Roots}, Frag t → Term.Lim t f → ∀ m, Frag (f m))
    (hdom : ∀ {t : Roots} {f : ℕ → Roots}, Frag t → Term.Lim t f → t.eval.val < S.B →
      ∀ m, 0 < m → S.fs t.eval.val m ≤ (f m).eval.val) :
    ∀ {t : Roots} {m v : ℕ}, Frag t → t.eval.val < S.B → Computes t.rows m v →
      hardy S.fs t.eval.val m ≤ v := by
  let c : Cursor := ⟨[], emptyRegs⟩
  have hc : Placed .roots .nil c := by
    refine ⟨?_, by simp, by simp, by simp, by simp⟩
    have h3 := c.start_ge
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  have hs : Stable c.front := stable_of_local (by decide)
  have plain : Term.Plain .roots := by
    simp [Term.Plain, LogicUnity.Lanes.AstraA3.Term.Plain]
  have hread : ∀ x : Roots, c.read x = x.rows := fun x => by
    simp [c, Term.rows, Cursor.read, Cursor.extra, Cursor.start, Cursor.front, base]
  suffices H : ∀ α : O, ∀ d : ℕ, ∀ t : Roots, t.eval.val = α → t.delay 0 = d →
      Frag t → t.eval.val < S.B → ∀ m v, Computes t.rows m v → hardy S.fs t.eval.val m ≤ v from
    fun {t m v} hF hB run => H _ _ t rfl rfl hF hB m v run
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro t hv hd hF hB m v run
      rcases Term.classify .nil t with rfl | ⟨i, rfl⟩ | ⟨u, hM⟩ | ⟨f, hL⟩
      · have hbase : (Term.nil : Roots).rows = base := by
          simp [Term.rows, Term.word, Word.empty]
        rw [hbase] at run
        cases run with
        | zero _ _ =>
          show hardy S.fs 0 m ≤ m * 2 ^ m
          rw [hardy_zero]
          exact Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)
        | del tag _ => simp [base, Raw.case] at tag
        | succ tag _ _ _ _ => simp [base, Raw.case] at tag
        | lim tag _ _ => simp [base, Raw.case] at tag
        | trans tag _ _ => simp [base, Raw.case] at tag
      · have hval := Term.node_leaf_val i
        have hlt : i.eval.val < α := hv ▸ hval ▸ lt_add_one _
        have hiB : i.eval.val < S.B := lt_of_lt_of_le (hval ▸ lt_add_one _) hB.le
        have hrows : (Term.node i .nil : Roots).rows =
            i.rows ++ [nodeRow 0 (c.addr i.word)] := by
          rw [← hread, Cursor.read_leaf, hread]
          rfl
        have hcase : Raw.case (Term.node i .nil : Roots).rows = .successor := by
          rw [← hread, Cursor.read_leaf]
          change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
          rw [case_node, if_pos rfl]
        cases run with
        | zero tag _ => rw [hcase] at tag; cases tag
        | del tag _ => rw [hcase] at tag; cases tag
        | lim tag _ _ => rw [hcase] at tag; cases tag
        | trans tag _ _ => rw [hcase] at tag; cases tag
        | succ _ g start step finish =>
          have hm : 0 < m := (step 0 (Nat.two_pow_pos m)).positive.1 |> fun h => start ▸ h
          have hdrop : (Term.node i .nil : Roots).rows.dropLast = i.rows := by
            rw [hrows, List.dropLast_concat]
          rw [hval, hardy_succ]
          have two : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          have inc : ∀ j < 2 ^ m, g j < g (j + 1) := fun j hj => (step j hj).input_lt_output
          have g1 : m + 1 ≤ g 1 := by
            have := inc 0 (by omega); rw [start, zero_add] at this; omega
          have hstep1 : Computes i.rows (g 1) (g 2) := by
            have := step 1 (by omega); rwa [hdrop] at this
          have h1 : hardy S.fs i.eval.val (g 1) ≤ g 2 :=
            ihα _ hlt _ i rfl rfl (hnode i hF) hiB (g 1) (g 2) hstep1
          calc hardy S.fs i.eval.val (m + 1) ≤ hardy S.fs i.eval.val (g 1) := S.hardy_mono hiB g1
            _ ≤ g 2 := h1
            _ ≤ g (2 ^ m) := trace_mono_deep inc two le_rfl
            _ = v := finish
      · obtain ⟨k, _, hmoves⟩ := hM.raw hc hs
        rw [hread, hread] at hmoves
        have run' : Computes u.rows m v := computes_of_moves hmoves run
        have heq : u.eval.val = t.eval.val := (hM.agree.1 plain).symm
        have hless : u.delay 0 < d := by
          have e := hM.decreases; change u.delay 0 + 1 = t.delay 0 at e; omega
        have hres := ihd _ hless u (heq.trans hv) rfl (hmove hF hM) (heq ▸ hB) m v run'
        rwa [heq] at hres
      · obtain ⟨k, Q, hmoves, hQcase, hQE⟩ := hL.raw c hc hs
        rw [hread] at hmoves
        have runQ : Computes Q m v := computes_of_moves hmoves run
        cases runQ with
        | zero tag _ => rw [hQcase] at tag; cases tag
        | del tag _ => rw [hQcase] at tag; cases tag
        | succ tag _ _ _ _ => rw [hQcase] at tag; cases tag
        | trans tag _ _ => rw [hQcase] at tag; cases tag
        | lim _ hopen sub =>
          have hm : 0 < m := sub.positive.1
          have hEm := hQE m
          rw [hread] at hEm
          rw [hEm] at hopen
          cases Option.some.inj hopen
          have conv := hL.converges.1 plain
          have hlt : (f m).eval.val < t.eval.val := conv.1 m
          have hlim : IsSuccLimit t.eval.val :=
            isSuccLimit_of_lt_iSup (fun k => conv.1 (k + 1)) conv.2
          have hIH : hardy S.fs (f m).eval.val m ≤ v :=
            ihα _ (hv ▸ hlt) _ (f m) rfl rfl (hlimF hF hL m) (hlt.trans hB) m v sub
          exact (S.hardy_limit_le hB hlim (hdom hF hL hB m hm) hlt).trans hIH

/-! ### BLP validity for `InF3` terms -/

/-- Register invariant ensuring every row emitted by an `InF3` term is a valid BLP row. -/
def RegOk : Zone → Regs → ℕ → Prop
  | .roots, e, j => 3 ≤ j ∧ e.p = 0
  | .items, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.q < e.p ∧ e.p < j
  | .kids, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.p < j
  | .forest, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.r < e.q ∧ e.q < e.p ∧ e.p < j
  | .body, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.p < j

theorem regOk_mono : ∀ {z : Zone} {e : Regs} {j j' : ℕ}, RegOk z e j → j ≤ j' → RegOk z e j'
  | .roots, _, _, _, ⟨h1, h2⟩, hle => ⟨h1.trans hle, h2⟩
  | .items, _, _, _, ⟨h1, h2, h3, h4⟩, hle => ⟨h1.trans hle, h2, h3, lt_of_lt_of_le h4 hle⟩
  | .kids, _, _, _, ⟨h1, h2, h3⟩, hle => ⟨h1.trans hle, h2, lt_of_lt_of_le h3 hle⟩
  | .forest, _, _, _, ⟨h1, h2, h3, h4, h5⟩, hle => ⟨h1.trans hle, h2, h3, h4, lt_of_lt_of_le h5 hle⟩
  | .body, _, _, _, ⟨h1, h2, h3⟩, hle => ⟨h1.trans hle, h2, lt_of_lt_of_le h3 hle⟩

theorem allRows_inF3 : ∀ {z : Zone} (t : Term z), InF3 t = true →
    ∀ (e : Regs) (j : ℕ), RegOk z e j → AllRows j (t.word.emit e j) := by
  intro z t
  induction t with
  | nil =>
    intro _ e j _
    simpa [Term.word, Word.empty, Word.emit] using allRows_nil j
  | @node z i k ihi ihk =>
    intro h e j hok
    simp only [InF3, Bool.and_eq_true] at h
    simp only [Term.word, Word.join, Word.headed]
    refine allRows_append (ihi h.1 e j hok) ?_
    rw [Word.len]
    set j' := j + i.word.size
    have hj : j ≤ j' := Nat.le_add_right _ _
    have hok' : RegOk z e j' := regOk_mono hok hj
    refine allRows_cons ?_ ?_
    · cases z with
      | roots =>
        obtain ⟨h3, hp0⟩ := hok'
        simpa [Tag.row, hp0] using rowAt_root (by omega : 2 < j')
      | items =>
        obtain ⟨_, h2p, _, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
      | kids =>
        obtain ⟨_, h2p, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
      | forest =>
        obtain ⟨_, h2p, _, _, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
      | body =>
        obtain ⟨_, h2p, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
    · apply ihk h.2 (Tag.node.down e j') (j' + 1)
      cases z with
      | roots => obtain ⟨h3, hp0⟩ := hok'; simp [Zone.under, RegOk, Tag.down, hp0]; omega
      | items => obtain ⟨h3, _, _, hpj⟩ := hok'; simp [Zone.under, RegOk, Tag.down]; omega
      | kids => obtain ⟨h3, _, hpj⟩ := hok'; simp [Zone.under, RegOk, Tag.down]; omega
      | forest => obtain ⟨h3, _, _, _, hpj⟩ := hok'; simp [Zone.under, RegOk, Tag.down]; omega
      | body => obtain ⟨h3, _, hpj⟩ := hok'; simp [Zone.under, RegOk, Tag.down]; omega
  | unit i l ihi ihl =>
    intro h e j hok
    simp only [InF3, Bool.and_eq_true] at h
    simp only [Term.word, Word.join, Word.headed]
    refine allRows_append (ihi h.1 e j hok) ?_
    rw [Word.len]
    set j' := j + i.word.size
    have hok' : RegOk .items e j' := regOk_mono hok (Nat.le_add_right _ _)
    obtain ⟨h3, h2p, hqp, hpj⟩ := hok'
    refine allRows_cons ?_ ?_
    · simpa [Tag.row] using rowAt_unit hqp hpj
    · apply ihl h.2 (Tag.unit.down e j') (j' + 1)
      exact ⟨by omega, by simp [Tag.down]; omega, by simp [Tag.down]; omega,
        by simp [Tag.down]; omega, by simp [Tag.down]⟩
  | mark l b ihl ihb =>
    intro h e j hok
    simp only [InF3, Bool.and_eq_true] at h
    simp only [Term.word, Word.join, Word.headed]
    refine allRows_append (ihl h.1 e j hok) ?_
    rw [Word.len]
    set j' := j + l.word.size
    have hok' : RegOk .forest e j' := regOk_mono hok (Nat.le_add_right _ _)
    obtain ⟨h3, h2p, hrq, hqp, hpj⟩ := hok'
    refine allRows_cons ?_ ?_
    · simpa [Tag.row] using rowAt_tr hrq hqp hpj
    · apply ihb h.2 (Tag.mark.down e j') (j' + 1)
      exact ⟨by omega, by simp [Tag.down]; omega, by simp [Tag.down]⟩
  | copy _ _ => intro h; simp [InF3] at h
  | omega => intro h; simp [InF3] at h
  | om _ => intro h; simp [InF3] at h
  | kf => intro h; simp [InF3] at h

/-- **Every `InF3` root tape is a valid BLP.** -/
theorem valid_rows_inF3 {t : Roots} (ht : InF3 t = true) : Valid t.rows := by
  have hrows := allRows_inF3 t ht emptyRegs 3 ⟨le_rfl, rfl⟩
  refine ⟨List.prefix_append _ _, fun p hp => ?_⟩
  unfold Term.rows at hp ⊢
  by_cases h2 : p < base.length
  · rw [List.getElem_append_left h2]
    have : p < 2 := h2
    interval_cases p
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
  · rw [List.getElem_append_right (by omega)]
    have hb : base.length = 2 := rfl
    have hp' : p - base.length < (t.word.emit emptyRegs 3).length := by simp at hp; omega
    have := hrows (p - base.length) hp'
    rwa [show 3 + (p - base.length) = p + 1 by omega] at this

/-! ## Section 3: Domination of `fsΓ` by `InF3` limit terms for `m ≥ 2` -/

private theorem two_pow_ge_add_two {m : ℕ} (hm : 2 ≤ m) : m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> omega
    · have := ih (by omega)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega

private theorem two_pow_ge_add_one (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- `fsΓ (a + b) m ≤ a + fsΓ b m` whenever `b` is a limit and `a + b < Γ₀`. -/
theorem fsΓ_add_le {a b : O} (hb : IsSuccLimit b) (hab : a + b < Γ₀) (m : ℕ) :
    fsΓ (a + b) m ≤ a + fsΓ b m := by
  obtain ⟨ζ, c, hcan⟩ := exists_canon b hb.ne_bot
  have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hb
  have hbΓ : b < Γ₀ := lt_of_le_of_lt le_add_self hab
  rw [fsΓ_canon hcan hc0 hbΓ m]
  set q := ω ^ c * ((a + ζ) / ω ^ c)
  set r := (a + ζ) % ω ^ c
  have hqr : q + r = a + ζ := Ordinal.div_add_mod (a + ζ) (ω ^ c)
  have hrlt : r < ω ^ c := Ordinal.mod_lt (a + ζ) (ne_of_gt (opow_pos c omega0_pos))
  have hradd : r + ω ^ c = ω ^ c :=
    Ordinal.isPrincipal_add_iff_add_left_eq_self.1 (isPrincipal_add_omega0_opow c) r hrlt
  have hcan' : Canon (a + b) q c := by
    refine ⟨?_, dvd_mul_right _ _⟩
    calc a + b = a + (ζ + ω ^ c) := by rw [hcan.1]
      _ = (a + ζ) + ω ^ c := (add_assoc a ζ _).symm
      _ = q + r + ω ^ c := by rw [hqr]
      _ = q + (r + ω ^ c) := add_assoc q r _
      _ = q + ω ^ c := by rw [hradd]
  rw [fsΓ_canon hcan' hc0 hab m, ← add_assoc, ← hqr, add_assoc]
  exact add_le_add le_rfl le_add_self

/-- `fsΓ (ω ^ b) m ≤ ω ^ b'` whenever `b` is a limit, `ω ^ b < Γ₀`, and `fsΓ b m ≤ b'`. -/
theorem fsΓ_opow_le {b b' : O} (hb : IsSuccLimit b) (hΓ : ω ^ b < Γ₀) {m : ℕ}
    (hbb' : fsΓ b m ≤ b') : fsΓ (ω ^ b) m ≤ ω ^ b' := by
  have hb0 : b ≠ 0 := hb.ne_bot
  have hcan : Canon (ω ^ b) 0 b := ⟨(zero_add _).symm, dvd_zero _⟩
  rw [fsΓ_canon hcan hb0 hΓ m, zero_add]
  unfold prinΓ
  obtain ⟨e1, e2⟩ := nf b
  set K := invVeblen₁ b
  set β := invVeblen₂ b
  by_cases hK0 : K = 0
  · have hβb : β = b := by
      have := e1; rw [hK0, veblen_zero_apply] at this
      exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 this.le)
        ((opow_le_opow_iff_right one_lt_omega0).1 this.ge)
    rw [hK0, hβb, pvΓ_limit hb, veblen_zero_apply]
    exact opow_le_opow_right omega0_pos hbb'
  · have hfix : ω ^ (ω ^ b) = ω ^ b := by rw [← e1]; exact opow_veblen hK0 β
    have hwb : ω ^ b = b := le_antisymm
      ((opow_le_opow_iff_right one_lt_omega0).1 hfix.le)
      ((opow_le_opow_iff_right one_lt_omega0).1 hfix.ge)
    have hfs : prinΓ b m = fsΓ b m := by
      have := fsΓ_canon hcan hb0 hΓ m
      rw [zero_add, hwb] at this
      exact this.symm
    change prinΓ b m ≤ ω ^ b'
    rw [hfs]
    exact hbb'.trans (right_le_opow b' one_lt_omega0)

/-- `fsΓ (ω ^ (k + 1)) m = ω ^ k * (m + 1)`. -/
theorem fsΓ_opow_succ {k : O} (hΓ : ω ^ (k + 1) < Γ₀) (m : ℕ) :
    fsΓ (ω ^ (k + 1)) m = ω ^ k * ((m : O) + 1) := by
  have hlt : k + 1 < ω ^ (k + 1) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [zero_add, opow_one]; exact one_lt_omega0
    · have hk : k ≤ ω ^ k := right_le_opow k one_lt_omega0
      calc k + 1 ≤ ω ^ k + 1 := add_le_add hk le_rfl
        _ < ω ^ k + ω ^ k := (isNormal_add_right (ω ^ k)).strictMono (by
            rw [← opow_zero (a := ω)]
            exact (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hk0))
        _ = ω ^ k * 2 := (mul_two_eq_add _).symm
        _ < ω ^ k * ω := mul_lt_mul_of_pos_left (by exact_mod_cast (natCast_lt_omega0 2)) (opow_pos k omega0_pos)
        _ = ω ^ (k + 1) := by rw [opow_add, opow_one]
  rw [← veblen_zero_apply (k + 1)] at hΓ hlt ⊢
  rw [fsΓ_veblen_of_nf hlt hΓ (Or.inr (add_one_ne_zero' k)) m, pvΓ_zero_succ]

/-- `fsΓ (veblen o b) m ≤ veblen o b'` whenever `b` is a limit, `veblen o b < Γ₀`, and `fsΓ b m ≤ b'`. -/
theorem fsΓ_veblen_limit_le {o b b' : O} (hb : IsSuccLimit b) (hΓ : veblen o b < Γ₀) {m : ℕ}
    (hbb' : fsΓ b m ≤ b') : fsΓ (veblen o b) m ≤ veblen o b' := by
  rcases (right_le_veblen o b).lt_or_eq with hlt | heq
  · rw [fsΓ_veblen_of_nf hlt hΓ (Or.inr hb.ne_bot) m, pvΓ_limit hb]
    exact veblen_le_veblen_iff_right.2 hbb'
  · rw [← heq]
    exact hbb'.trans (right_le_veblen o b')

/-- Every `G o x` (`o ≠ 0`) is `veblen o ι` for a non-limit `ι` with `prev o ι ≤ x`. -/
theorem iota_of_G {o : O} (ho : o ≠ 0) (x : O) :
    ∃ ι : O, ¬ IsSuccLimit ι ∧ G o x = veblen o ι ∧ prev o ι ≤ x ∧
      (∀ c, 1 ≤ c → Hier (G o) c x = veblen o (ι + ω ^ c)) := by
  have hne : {β : O | x < veblen o β}.Nonempty :=
    ⟨x + 1, lt_of_lt_of_le (lt_add_one x) (right_le_veblen o _)⟩
  set ι := sInf {β : O | x < veblen o β}
  have hι : IsLeast {β : O | x < veblen o β} ι := ⟨csInf_mem hne, fun _ h => csInf_le' h⟩
  have hnl : ¬ IsSuccLimit ι := by
    intro hlim
    have hlt : x < veblen o ι := hι.1
    rw [(isNormal_veblen o).apply_of_isSuccLimit hlim] at hlt
    obtain ⟨⟨γ, hγlt⟩, hxγ⟩ := Ordinal.lt_iSup_iff.1 hlt
    exact not_lt.2 (hι.2 hxγ) hγlt
  obtain ⟨hGx, hHier⟩ := DeepTermCompare2.least_form ho (G_least o) hι
  have hprev : prev o ι ≤ x := by
    unfold prev
    split_ifs with h0
    · exact zero_le
    · have hpred : Ordinal.pred ι + 1 = ι := by
        rcases zero_or_succ_or_isSuccLimit ι with h | ⟨γ, hγ⟩ | h
        · exact absurd h h0
        · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
        · exact absurd h hnl
      by_contra hgt
      exact not_lt.2 (hι.2 (not_le.1 hgt)) (lt_of_lt_of_eq (lt_add_one _) hpred)
  exact ⟨ι, hnl, hGx, hprev, hHier⟩

/-- `fsΓ (G (o + 1) x) m ≤ (veblen o)^[m] (x + 1)` when `G (o + 1) x < Γ₀`. -/
theorem fsΓ_G_succ_le_iter {o x : O} (hΓ : G (o + 1) x < Γ₀) (m : ℕ) :
    fsΓ (G (o + 1) x) m ≤ (veblen o)^[m] (x + 1) := by
  obtain ⟨ι, hnl, hG, hprev, -⟩ := iota_of_G (add_one_ne_zero' o) x
  rw [hG] at hΓ ⊢
  have hιlt : ι < veblen (o + 1) ι := by
    rcases (right_le_veblen (o + 1) ι).lt_or_eq with h | h
    · exact h
    · exfalso
      have hl := isSuccLimit_veblen (Or.inl (add_one_ne_zero' o) : o + 1 ≠ 0 ∨ ι ≠ 0)
      exact hnl (h ▸ hl)
  rw [fsΓ_veblen_of_nf hιlt hΓ (Or.inl (add_one_ne_zero' o)) m, pvΓ_succK hnl]
  have hmono : ∀ n : ℕ, ∀ a b : O, a ≤ b → (veblen o)^[n] a ≤ (veblen o)^[n] b := by
    intro n
    induction n with
    | zero => intro _ _ h; exact h
    | succ n ih =>
      intro a b h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact veblen_le_veblen_iff_right.2 (ih a b h)
  exact hmono m _ _ (add_le_add hprev le_rfl)

/-- `fsΓ (G (o₀ + L) z) m ≤ G (o₀ + L') z` for limit `L`, `0 < L' < L`, and `fsΓ L m ≤ L'`. -/
theorem fsΓ_G_limit_le {o₀ L L' z : O} (hL : IsSuccLimit L) (hΓ : G (o₀ + L) z < Γ₀)
    (hL'0 : 0 < L') (hL'lt : L' < L) {m : ℕ} (hfsL : fsΓ L m ≤ L') :
    fsΓ (G (o₀ + L) z) m ≤ G (o₀ + L') z := by
  have hKL : IsSuccLimit (o₀ + L) := (isNormal_add_right o₀).map_isSuccLimit hL
  have hK0 : o₀ + L ≠ 0 := hKL.ne_bot
  have hK'0 : o₀ + L' ≠ 0 := ne_of_gt (lt_of_lt_of_le hL'0 le_add_self)
  obtain ⟨ι, hnl, hG, hprev, -⟩ := iota_of_G hK0 z
  obtain ⟨ι', -, hG', -, -⟩ := iota_of_G hK'0 z
  have hzlt' : z < veblen (o₀ + L') ι' := by rw [← hG']; exact G_exp _ z
  rw [hG] at hΓ ⊢
  rw [hG']
  have hιlt : ι < veblen (o₀ + L) ι := by
    rcases (right_le_veblen (o₀ + L) ι).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ isSuccLimit_veblen (Or.inl hK0)) hnl
  rw [fsΓ_veblen_of_nf hιlt hΓ (Or.inl hK0) m, pvΓ_limK hKL hnl]
  have hKΓ : o₀ + L < Γ₀ := lt_of_le_of_lt (left_le_veblen (o₀ + L) ι) hΓ
  have hfsK : fsΓ (o₀ + L) m ≤ o₀ + L' :=
    (fsΓ_add_le hL hKΓ m).trans (add_le_add le_rfl hfsL)
  refine (veblen_le_left hfsK _).trans (veblen_le_veblen_iff_right.2 ?_)
  split_ifs with hι0
  · exact zero_le
  · unfold prev at hprev; rw [if_neg hι0] at hprev
    have hlt_K : o₀ + L' < o₀ + L := (isNormal_add_right o₀).strictMono hL'lt
    have hfix : veblen (o₀ + L') (veblen (o₀ + L) (Ordinal.pred ι)) =
        veblen (o₀ + L) (Ordinal.pred ι) := veblen_veblen_of_lt hlt_K _
    have hlt' : veblen (o₀ + L) (Ordinal.pred ι) < ι' :=
      veblen_lt_veblen_iff_right.1 (hfix.trans_lt (lt_of_le_of_lt hprev hzlt'))
    exact Order.add_one_le_of_lt hlt'

/-- Iteration comparison helper: if `g` dominates `veblen o` on an upward-closed region `P`
containing `z₀` and `a ≤ z₀`, then `(veblen o)^[m] a ≤ g^[m] z₀`. -/
private theorem iter_veblen_le {o : O} {g : O → O} {P : O → Prop}
    (hPmono : ∀ x y, P x → x ≤ y → P y)
    (hgexp : ∀ x, x ≤ g x)
    (hdom : ∀ x, P x → veblen o x ≤ g x)
    {a z₀ : O} (hP0 : P z₀) (haz : a ≤ z₀) :
    ∀ m : ℕ, (veblen o)^[m] a ≤ g^[m] z₀ := by
  intro m
  induction m with
  | zero => exact haz
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hPm : P (g^[m] z₀) := by
      have hge : z₀ ≤ g^[m] z₀ := by
        clear * - hgexp
        induction m with
        | zero => exact le_rfl
        | succ k ihk => rw [Function.iterate_succ_apply']; exact ihk.trans (hgexp _)
      exact hPmono z₀ _ hP0 hge
    exact (veblen_le_veblen_iff_right.2 ih).trans (hdom _ hPm)

/-- `veblen (1 + κ) y ≤ MH (action 0) (κ + 1) y` for every ordinal `κ` and `y`. -/
theorem veblen_le_MH_a0 (κ y : O) : veblen (1 + κ) y ≤ MH (action 0) (κ + 1) y := by
  rw [MH_add_one]
  change veblen (1 + κ) y ≤ Hier (MH (action 0) κ) (ω ^ y) y
  have hexp : ∀ z, z < MH (action 0) κ z := lt_MH DeepTermCompare2.a0_exp κ
  by_cases hlκ : IsSuccLimit κ
  · have hG : MH (action 0) κ = G (1 + κ) := (U_main κ).2 hlκ
    rw [hG]
    obtain ⟨ι, -, -, -, hHier⟩ := iota_of_G (DeepTermCompare3.one_add_ne_zero' κ) y
    have h1 : (1 : O) ≤ ω ^ y := Order.one_le_iff_pos.2 (opow_pos y omega0_pos)
    rw [hHier (ω ^ y) h1]
    exact veblen_le_veblen_iff_right.2
      ((right_le_opow y one_lt_omega0).trans ((right_le_opow (ω ^ y) one_lt_omega0).trans le_add_self))
  · have hG : Hier (MH (action 0) κ) 1 = G (1 + κ) := (U_main κ).1 hlκ
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [opow_zero, hG]
      obtain ⟨ι, -, hG0, -, -⟩ := iota_of_G (DeepTermCompare3.one_add_ne_zero' κ) 0
      rw [hG0]
      exact veblen_le_veblen_iff_right.2 zero_le
    · have h1y : (1 : O) + y ≤ ω ^ y := by
        have hω : (ω : O) ≤ ω ^ y := by
          simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 hy0)
        rcases (right_le_opow y one_lt_omega0).lt_or_eq with hlt | heq
        · by_cases hfin : y < ω
          · have hltω : (1 : O) + y < ω := by
              simpa only [opow_one] using isPrincipal_add_omega0_opow 1
                (by rw [opow_one]; exact one_lt_omega0) (by rw [opow_one]; exact hfin)
            exact hltω.le.trans hω
          · rw [Ordinal.one_add_of_omega0_le (not_lt.1 hfin)]
            exact hlt.le
        · have hωy : (ω : O) ≤ y := heq.symm ▸ hω
          rw [Ordinal.one_add_of_omega0_le hωy, ← heq]
      have hle := Hier_idx_mono hexp y h1y
      rw [← Hier_add hexp 1 y, hG] at hle
      obtain ⟨ι, -, -, -, hHier⟩ := iota_of_G (DeepTermCompare3.one_add_ne_zero' κ) y
      have h1 : (1 : O) ≤ y := Order.one_le_iff_ne_zero.2 hy0
      rw [hHier y h1] at hle
      exact (veblen_le_veblen_iff_right.2 ((right_le_opow y one_lt_omega0).trans le_add_self)).trans hle

/-- `Tf o τ c` iterated `n ≥ 1` times on `x`. -/
theorem Tf_iter_ge {o : O} (ho : o ≠ 0) (τ c x : O) :
    ∀ n : ℕ, 1 ≤ n →
      let y := max x τ
      let ι := sInf {β : O | y < veblen o β}
      (c = 0 → veblen o (ι + ((n - 1 : ℕ) : O)) ≤ (Tf o τ 0)^[n] x) ∧
      (1 ≤ c → veblen o (ι + ω ^ c * (n : O)) ≤ (Tf o τ c)^[n] x) := by
  intro n hn
  set y := max x τ
  set ι := sInf {β : O | y < veblen o β}
  have hne : {β : O | y < veblen o β}.Nonempty :=
    ⟨y + 1, lt_of_lt_of_le (lt_add_one y) (right_le_veblen o _)⟩
  have hι : IsLeast {β : O | y < veblen o β} ι := ⟨csInf_mem hne, fun _ h => csInf_le' h⟩
  obtain ⟨hGy, hHiery⟩ := DeepTermCompare2.least_form ho (G_least o) hι
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun _ => ?_, fun hc1 => ?_⟩
      · simp only [Nat.zero_add, Function.iterate_one, Nat.sub_self, Nat.cast_zero, add_zero, Tf, Hier_zero]
        exact hGy.ge
      · simp only [Nat.zero_add, Function.iterate_one, Nat.cast_one, mul_one, Tf]
        exact (hHiery c hc1).ge
    · obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hτle : ∀ z, y ≤ z → max z τ = z := fun z hz => max_eq_left ((le_max_right x τ).trans hz)
      refine ⟨fun hc0 => ?_, fun hc1 => ?_⟩
      · subst hc0
        have hstep := ih0 rfl
        have hy_le : y ≤ (Tf o τ 0)^[k] x :=
          (hι.1.le.trans (veblen_le_veblen_iff_right.2 le_self_add)).trans hstep
        rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
        simp only [Tf, Hier_zero]
        rw [hτle _ hy_le]
        have hGstep : veblen o (ι + ((k - 1 : ℕ) : O) + 1) ≤ G o (veblen o (ι + ((k - 1 : ℕ) : O))) := by
          have hl : IsLeast {β : O | veblen o (ι + ((k - 1 : ℕ) : O)) < veblen o β}
              (ι + ((k - 1 : ℕ) : O) + 1) :=
            ⟨veblen_lt_veblen_iff_right.2 (lt_add_one _),
              fun _ hβ => Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hβ)⟩
          rw [(DeepTermCompare2.least_form ho (G_least o) hl).1]
        have heq : ((k - 1 : ℕ) : O) + 1 = (k : O) := by
          have : k - 1 + 1 = k := by omega
          exact_mod_cast this
        rw [add_assoc, heq] at hGstep
        exact hGstep.trans (G_mono o hstep)
      · have hstep := ih1 hc1
        have hy_le : y ≤ (Tf o τ c)^[k] x :=
          (hι.1.le.trans (veblen_le_veblen_iff_right.2 le_self_add)).trans hstep
        rw [Function.iterate_succ_apply']
        change veblen o (ι + ω ^ c * ((k + 1 : ℕ) : O)) ≤ Hier (G o) c (max ((Tf o τ c)^[k] x) τ)
        rw [hτle _ hy_le]
        have hHier_mono : Hier (G o) c (veblen o (ι + ω ^ c * (k : O))) ≤
            Hier (G o) c ((Tf o τ c)^[k] x) :=
          Hier_mono (G_mono o) c hstep
        have hl : IsLeast {β : O | veblen o (ι + ω ^ c * (k : O)) < veblen o β}
            (ι + ω ^ c * (k : O) + 1) :=
          ⟨veblen_lt_veblen_iff_right.2 (lt_add_one _),
            fun _ hβ => Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hβ)⟩
        have hH := (DeepTermCompare2.least_form ho (G_least o) hl).2 c hc1
        rw [hH] at hHier_mono
        refine (veblen_le_veblen_iff_right.2 ?_).trans hHier_mono
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        exact add_le_add le_self_add le_rfl

local notation "cv" => FiniteArityVeblenCode.eval

/-- Every `FOp3` operator is strictly expanding and monotone. -/
theorem fop3_sem_exp (f : FOp3) : ∀ x, x < f.sem x := by
  cases f with
  | Q n => exact lt_MH DeepTermCompare2.a0_exp _
  | T o τ c => exact Tf_exp _ _ _
  | P o τ c k => exact lt_MH (Tf_exp _ _ _) _

theorem fop3_sem_mono (f : FOp3) : Monotone f.sem := by
  cases f with
  | Q n => exact MH_mono DeepTermCompare2.a0_exp DeepTermCompare3.a0_mono _
  | T o τ c => exact Tf_mono _ _ _
  | P o τ c k => exact MH_mono (Tf_exp _ _ _) (Tf_mono _ _ _) _

/-- For every good `f : FOp3`, `Hier f.sem 1` is `Tf o τ c` for some `o ≠ 0`. -/
theorem fop3_hier_one_is_Tf {f : FOp3} (hf : f.Good) :
    ∃ o τ c : O, o ≠ 0 ∧ Hier f.sem 1 = Tf o τ c := by
  cases f with
  | Q n =>
    refine ⟨((n + 1 : ℕ) : O), 0, 0, by exact_mod_cast Nat.succ_ne_zero n, ?_⟩
    funext x
    simp only [FOp3.sem, Tf, Hier_zero, max_zero]
    have h1n : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by
      have : 1 + n = n + 1 := by omega
      exact_mod_cast this
    rw [← h1n]
    exact congrFun (U_nat n) x
  | T o τ c =>
    obtain ⟨go, o0, -, -⟩ := hf
    refine ⟨cv o, cv τ, cv c + 1, (FiniteArityVeblenCode.eval_pos_good go o0).ne', ?_⟩
    funext x
    simp only [FOp3.sem, hier_Tf, Tf]
  | P o τ c k =>
    obtain ⟨go, o0, -, -⟩ := hf
    have ho : cv o ≠ 0 := (FiniteArityVeblenCode.eval_pos_good go o0).ne'
    refine ⟨cv o + ((k + 1 : ℕ) : O), max (cv τ) (cv c), 0,
      ne_of_gt (lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) le_add_self), ?_⟩
    exact pending_row ho (cv τ) (cv c) k

/-- Domination for `unitLeaf`: `fsΓ (Hier f.sem 1 x) m ≤ (f.sem)^[2 ^ m] x` for `m ≥ 2`. -/
theorem fop3_unitLeaf_dom {f : FOp3} (hf : f.Good) {x : O} (hΓ : Hier f.sem 1 x < Γ₀)
    {m : ℕ} (hm : 2 ≤ m) : fsΓ (Hier f.sem 1 x) m ≤ (f.sem)^[2 ^ m] x := by
  have hiter_mono : ∀ {a b : ℕ}, a ≤ b → (f.sem)^[a] x ≤ (f.sem)^[b] x := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (fop3_sem_exp f _).le
  cases f with
  | Q n =>
    simp only [FOp3.sem] at hΓ ⊢
    have hU : Hier (MH (action 0) (n : O)) 1 x = G ((n : O) + 1) x := by
      have h1n : (1 : O) + (n : O) = (n : O) + 1 := by
        have : 1 + n = n + 1 := by omega
        exact_mod_cast this
      rw [← h1n]
      exact congrFun (U_nat n) x
    rw [hU] at hΓ ⊢
    have h1 := fsΓ_G_succ_le_iter hΓ m
    have hstep1 : x + 1 ≤ MH (action 0) (n : O) x := Order.add_one_le_of_lt (lt_MH DeepTermCompare2.a0_exp _ x)
    have hdom : ∀ y, veblen (n : O) y ≤ MH (action 0) (n : O) y := by
      intro y
      cases n with
      | zero =>
        rw [Nat.cast_zero, MH_zero, veblen_zero_apply]
        exact le_add_self
      | succ k =>
        rw [Nat.cast_succ]
        have h1k : (1 : O) + (k : O) = (k : O) + 1 := by
          have : (1 + k : ℕ) = k + 1 := by omega
          exact_mod_cast this
        rw [← h1k]
        have h := veblen_le_MH_a0 (k : O) y
        rwa [← h1k] at h
    have h2 : (veblen (n : O))^[m] (x + 1) ≤ (MH (action 0) (n : O))^[m] (MH (action 0) (n : O) x) :=
      iter_veblen_le (P := fun _ => True) (fun _ _ _ _ => trivial)
        (fun y => (lt_MH DeepTermCompare2.a0_exp _ y).le) (fun y _ => hdom y) trivial hstep1 m
    rw [← Function.iterate_succ_apply] at h2
    exact (h1.trans h2).trans (hiter_mono (two_pow_ge_add_one m))
  | T o τ c =>
    obtain ⟨go, o0, -, -⟩ := hf
    have ho : cv o ≠ 0 := (FiniteArityVeblenCode.eval_pos_good go o0).ne'
    simp only [FOp3.sem, hier_Tf] at hΓ ⊢
    set y := max x (cv τ)
    set ι := sInf {β : O | y < veblen (cv o) β}
    have hne : {β : O | y < veblen (cv o) β}.Nonempty :=
      ⟨y + 1, lt_of_lt_of_le (lt_add_one y) (right_le_veblen _ _)⟩
    have hι : IsLeast {β : O | y < veblen (cv o) β} ι := ⟨csInf_mem hne, fun _ h => csInf_le' h⟩
    have hHier := (DeepTermCompare2.least_form ho (G_least (cv o)) hι).2
    have hge := Tf_iter_ge ho (cv τ) (cv c) x (2 ^ m) Nat.one_le_two_pow
    change fsΓ (Hier (G (cv o)) (cv c + 1) y) m ≤ _
    rw [hHier (cv c + 1) (Order.one_le_iff_ne_zero.2 (add_one_ne_zero' _))] at hΓ ⊢
    have hlim : IsSuccLimit (ι + ω ^ (cv c + 1)) :=
      (isNormal_add_right ι).map_isSuccLimit (isSuccLimit_opow (add_one_ne_zero' _))
    have hsumΓ : ι + ω ^ (cv c + 1) < Γ₀ := lt_of_le_of_lt (right_le_veblen _ _) hΓ
    have hpowΓ : ω ^ (cv c + 1) < Γ₀ := lt_of_le_of_lt le_add_self hsumΓ
    have hfs : fsΓ (ι + ω ^ (cv c + 1)) m ≤ ι + ω ^ cv c * ((m : O) + 1) := by
      calc fsΓ (ι + ω ^ (cv c + 1)) m
          ≤ ι + fsΓ (ω ^ (cv c + 1)) m :=
            fsΓ_add_le (isSuccLimit_opow (add_one_ne_zero' _)) hsumΓ m
        _ = ι + ω ^ cv c * ((m : O) + 1) := by rw [fsΓ_opow_succ hpowΓ m]
    refine (fsΓ_veblen_limit_le hlim hΓ hfs).trans ?_
    rcases eq_or_ne (cv c) 0 with hc0 | hcne
    · rw [hc0, opow_zero, one_mul]
      refine (veblen_le_veblen_iff_right.2 (add_le_add le_rfl ?_)).trans (hge.1 hc0)
      have hm2 : m + 1 ≤ 2 ^ m - 1 := by have := two_pow_ge_add_two hm; omega
      exact_mod_cast hm2
    · have hc1 : (1 : O) ≤ cv c := Order.one_le_iff_ne_zero.2 hcne
      refine (veblen_le_veblen_iff_right.2 (add_le_add le_rfl (mul_le_mul_right ?_ _))).trans (hge.2 hc1)
      exact_mod_cast two_pow_ge_add_one m
  | P o τ c k =>
    obtain ⟨go, o0, -, -⟩ := hf
    have ho : cv o ≠ 0 := (FiniteArityVeblenCode.eval_pos_good go o0).ne'
    obtain ⟨i, hi⟩ := exists_one_add ho
    simp only [FOp3.sem] at hΓ ⊢
    rw [pending_row ho (cv τ) (cv c) k] at hΓ ⊢
    simp only [Tf, Hier_zero] at hΓ ⊢
    set z := max x (max (cv τ) (cv c))
    have hko : cv o + ((k + 1 : ℕ) : O) = (cv o + (k : O)) + 1 := by
      rw [Nat.cast_succ, add_assoc]
    rw [hko] at hΓ ⊢
    have h1 := fsΓ_G_succ_le_iter hΓ m
    have hpos : max (cv τ) (cv c) < MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O) x :=
      DeepTermCompare3.mh_pos (cv o) (cv τ) (cv c) (by exact_mod_cast Nat.succ_pos k) x
    have hxlt : x < MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O) x :=
      lt_MH (Tf_exp _ _ _) _ x
    have hz1 : z + 1 ≤ MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O) x :=
      Order.add_one_le_of_lt (max_lt hxlt hpos)
    have hdom : ∀ y, max (cv τ) (cv c) < y →
        veblen (cv o + (k : O)) y ≤ MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O) y := by
      intro y hy
      rw [hi, DeepTermCompare3.mh_Tf_agree i (cv τ) (cv c) (by exact_mod_cast Nat.succ_pos k) y hy]
      rw [Nat.cast_succ, ← add_assoc, add_assoc 1 i (k : O)]
      exact veblen_le_MH_a0 (i + (k : O)) y
    have h2 : (veblen (cv o + (k : O)))^[m] (z + 1) ≤
        (MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O))^[m]
          (MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O) x) :=
      iter_veblen_le (P := fun y => max (cv τ) (cv c) < y)
        (fun _ _ ha hab => lt_of_lt_of_le ha hab)
        (fun y => (lt_MH (Tf_exp _ _ _) _ y).le) hdom hpos hz1 m
    rw [← Function.iterate_succ_apply] at h2
    exact (h1.trans h2).trans (hiter_mono (two_pow_ge_add_one m))

/-- Domination for `.forest` `node` (limit child). -/
theorem fop3_node_dom {f : FOp3} (hf : f.Good) {k k' x : O}
    (hk : IsSuccLimit k) (hΓ : Hier f.sem (ω ^ k) x < Γ₀) {m : ℕ}
    (hk'0 : 0 < k') (hfs : fsΓ k m ≤ k') :
    fsΓ (Hier f.sem (ω ^ k) x) m ≤ Hier f.sem (ω ^ k') x := by
  obtain ⟨o, τ, c, ho, h1⟩ := fop3_hier_one_is_Tf hf
  have hωk : (1 : O) + ω ^ k = ω ^ k :=
    Ordinal.one_add_of_omega0_le (by
      simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 hk.ne_bot))
  have hωk' : (1 : O) + ω ^ k' = ω ^ k' :=
    Ordinal.one_add_of_omega0_le (by
      simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hk'0))
  have hrewrite : ∀ e : O, (1 : O) + e = e →
      Hier f.sem e x = Hier (G o) (c + e) (max x τ) := fun e he => by
    calc Hier f.sem e x = Hier f.sem (1 + e) x := by rw [he]
      _ = Hier (Hier f.sem 1) e x := (Hier_add (fop3_sem_exp f) 1 e x).symm
      _ = Hier (G o) (c + e) (max x τ) := by rw [h1, hier_Tf]
  rw [hrewrite (ω ^ k) hωk] at hΓ ⊢
  rw [hrewrite (ω ^ k') hωk']
  obtain ⟨ι, -, -, -, hHier⟩ := iota_of_G ho (max x τ)
  have h1c : (1 : O) ≤ c + ω ^ k :=
    (Order.one_le_iff_pos.2 (opow_pos k omega0_pos)).trans le_add_self
  have h1c' : (1 : O) ≤ c + ω ^ k' :=
    (Order.one_le_iff_pos.2 (opow_pos k' omega0_pos)).trans le_add_self
  rw [hHier (c + ω ^ k) h1c] at hΓ ⊢
  rw [hHier (c + ω ^ k') h1c']
  have hlim1 : IsSuccLimit (ω ^ k) := isSuccLimit_opow hk.ne_bot
  have hlim2 : IsSuccLimit (c + ω ^ k) := (isNormal_add_right c).map_isSuccLimit hlim1
  have hlim3 : IsSuccLimit (ω ^ (c + ω ^ k)) := isSuccLimit_opow hlim2.ne_bot
  have hlim4 : IsSuccLimit (ι + ω ^ (c + ω ^ k)) := (isNormal_add_right ι).map_isSuccLimit hlim3
  have hΓ4 : ι + ω ^ (c + ω ^ k) < Γ₀ := lt_of_le_of_lt (right_le_veblen _ _) hΓ
  have hΓ3 : ω ^ (c + ω ^ k) < Γ₀ := lt_of_le_of_lt le_add_self hΓ4
  have hΓ2 : c + ω ^ k < Γ₀ := lt_of_le_of_lt (right_le_opow _ one_lt_omega0) hΓ3
  have hΓ1 : ω ^ k < Γ₀ := lt_of_le_of_lt le_add_self hΓ2
  have hle1 : fsΓ (ω ^ k) m ≤ ω ^ k' := fsΓ_opow_le hk hΓ1 hfs
  have hle2 : fsΓ (c + ω ^ k) m ≤ c + ω ^ k' :=
    (fsΓ_add_le hlim1 hΓ2 m).trans (add_le_add le_rfl hle1)
  have hle3 : fsΓ (ω ^ (c + ω ^ k)) m ≤ ω ^ (c + ω ^ k') := fsΓ_opow_le hlim2 hΓ3 hle2
  have hle4 : fsΓ (ι + ω ^ (c + ω ^ k)) m ≤ ι + ω ^ (c + ω ^ k') :=
    (fsΓ_add_le hlim3 hΓ4 m).trans (add_le_add le_rfl hle3)
  exact fsΓ_veblen_limit_le hlim4 hΓ hle4

/-- Domination for `.forest` `nodeLeaf` (`m ≥ 2`). -/
theorem fop3_nodeLeaf_dom {f : FOp3} (hf : f.Good) {k x : O}
    (hΓ : Hier f.sem (ω ^ (k + 1)) x < Γ₀) {m : ℕ} (hm : 2 ≤ m) :
    fsΓ (Hier f.sem (ω ^ (k + 1)) x) m ≤ Hier f.sem (ω ^ k * ((2 ^ m : ℕ) : O)) x := by
  obtain ⟨o, τ, c, ho, h1⟩ := fop3_hier_one_is_Tf hf
  have hωk : (1 : O) + ω ^ (k + 1) = ω ^ (k + 1) :=
    Ordinal.one_add_of_omega0_le (by
      simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 (add_one_ne_zero' k)))
  have hrew : Hier f.sem (ω ^ (k + 1)) x = Hier (G o) (c + ω ^ (k + 1)) (max x τ) := by
    calc Hier f.sem (ω ^ (k + 1)) x = Hier f.sem (1 + ω ^ (k + 1)) x := by rw [hωk]
      _ = Hier (Hier f.sem 1) (ω ^ (k + 1)) x := (Hier_add (fop3_sem_exp f) 1 _ x).symm
      _ = Hier (G o) (c + ω ^ (k + 1)) (max x τ) := by rw [h1, hier_Tf]
  rw [hrew] at hΓ ⊢
  obtain ⟨ι, -, -, -, hHier⟩ := iota_of_G ho (max x τ)
  have h1c : (1 : O) ≤ c + ω ^ (k + 1) :=
    (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)).trans le_add_self
  rw [hHier (c + ω ^ (k + 1)) h1c] at hΓ ⊢
  have hlim1 : IsSuccLimit (ω ^ (k + 1)) := isSuccLimit_opow (add_one_ne_zero' k)
  have hlim2 : IsSuccLimit (c + ω ^ (k + 1)) := (isNormal_add_right c).map_isSuccLimit hlim1
  have hlim3 : IsSuccLimit (ω ^ (c + ω ^ (k + 1))) := isSuccLimit_opow hlim2.ne_bot
  have hlim4 : IsSuccLimit (ι + ω ^ (c + ω ^ (k + 1))) := (isNormal_add_right ι).map_isSuccLimit hlim3
  have hΓ4 : ι + ω ^ (c + ω ^ (k + 1)) < Γ₀ := lt_of_le_of_lt (right_le_veblen _ _) hΓ
  have hΓ3 : ω ^ (c + ω ^ (k + 1)) < Γ₀ := lt_of_le_of_lt le_add_self hΓ4
  have hΓ2 : c + ω ^ (k + 1) < Γ₀ := lt_of_le_of_lt (right_le_opow _ one_lt_omega0) hΓ3
  have hΓ1 : ω ^ (k + 1) < Γ₀ := lt_of_le_of_lt le_add_self hΓ2
  have hle2 : fsΓ (c + ω ^ (k + 1)) m ≤ c + ω ^ k * ((m : O) + 1) := by
    calc fsΓ (c + ω ^ (k + 1)) m
        ≤ c + fsΓ (ω ^ (k + 1)) m := fsΓ_add_le hlim1 hΓ2 m
      _ = c + ω ^ k * ((m : O) + 1) := by rw [fsΓ_opow_succ hΓ1 m]
  have hle3 : fsΓ (ω ^ (c + ω ^ (k + 1))) m ≤ ω ^ (c + ω ^ k * ((m : O) + 1)) :=
    fsΓ_opow_le hlim2 hΓ3 hle2
  have hle4 : fsΓ (ι + ω ^ (c + ω ^ (k + 1))) m ≤ ι + ω ^ (c + ω ^ k * ((m : O) + 1)) :=
    (fsΓ_add_le hlim3 hΓ4 m).trans (add_le_add le_rfl hle3)
  refine (fsΓ_veblen_limit_le hlim4 hΓ hle4).trans ?_
  have htarget : (1 : O) + ω ^ k * ((m : O) + 1) ≤ ω ^ k * ((2 ^ m : ℕ) : O) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [opow_zero, one_mul, one_mul]
      have h2m : 1 + (m + 1) ≤ 2 ^ m := by have := two_pow_ge_add_two hm; omega
      exact_mod_cast h2m
    · have hω : (ω : O) ≤ ω ^ k * ((m : O) + 1) := by
        calc (ω : O) = ω ^ (1 : O) := (opow_one _).symm
          _ ≤ ω ^ k := opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 hk0)
          _ ≤ ω ^ k * ((m : O) + 1) := le_mul_of_one_le_right zero_le
                (Order.one_le_iff_ne_zero.2 (add_one_ne_zero' _))
      rw [Ordinal.one_add_of_omega0_le hω]
      exact mul_le_mul_right (by exact_mod_cast two_pow_ge_add_one m) _
  have hstep : Hier (G o) (c + ω ^ k * ((m : O) + 1)) (max x τ) ≤
      Hier f.sem (ω ^ k * ((2 ^ m : ℕ) : O)) x := by
    calc Hier (G o) (c + ω ^ k * ((m : O) + 1)) (max x τ)
        = Hier (Tf o τ c) (ω ^ k * ((m : O) + 1)) x := (hier_Tf o τ c _ x).symm
      _ = Hier f.sem (1 + ω ^ k * ((m : O) + 1)) x := by rw [← h1, Hier_add (fop3_sem_exp f)]
      _ ≤ Hier f.sem (ω ^ k * ((2 ^ m : ℕ) : O)) x := Hier_idx_mono (fop3_sem_exp f) x htarget
  have h1c' : (1 : O) ≤ c + ω ^ k * ((m : O) + 1) := by
    have : (1 : O) ≤ ω ^ k * ((m : O) + 1) :=
      (Order.one_le_iff_pos.2 (opow_pos k omega0_pos)).trans
        (le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.2 (add_one_ne_zero' _)))
    exact this.trans le_add_self
  rwa [hHier _ h1c'] at hstep

/-- Unified marker-hierarchy characterization for `mark` and `markLeaf` over any good `f : FOp3`. -/
theorem fop3_mh_char {f : FOp3} (hf : f.Good) (x : O) :
    ∃ o₀ z : O,
      (∀ L : O, IsSuccLimit L → MH f.sem L x = G (o₀ + L) z) ∧
      (∀ m : ℕ, 2 ≤ m → G (o₀ + ((m + 1 : ℕ) : O)) z ≤ MH f.sem ((2 ^ m : ℕ) : O) x) := by
  cases f with
  | Q n =>
    refine ⟨(1 : O) + (n : O), x, fun L hL => ?_, fun m hm => ?_⟩
    · simp only [FOp3.sem]
      rw [MH_add DeepTermCompare2.a0_exp, (U_main ((n : O) + L)).2 ((isNormal_add_right _).map_isSuccLimit hL),
        add_assoc]
    · simp only [FOp3.sem]
      rw [MH_add DeepTermCompare2.a0_exp]
      have hge : ((n : O) + ((m + 1 : ℕ) : O)) + 1 ≤ (n : O) + ((2 ^ m : ℕ) : O) := by
        have h2m : n + (m + 1) + 1 ≤ n + 2 ^ m := by have := two_pow_ge_add_two hm; omega
        exact_mod_cast h2m
      have hstep := MH_idx_mono DeepTermCompare2.a0_exp x hge
      rw [MH_add_one] at hstep
      have h1 : Hier (MH (action 0) ((n : O) + ((m + 1 : ℕ) : O))) 1 x ≤
          Delta (MH (action 0) ((n : O) + ((m + 1 : ℕ) : O))) x :=
        Hier_idx_mono (lt_MH DeepTermCompare2.a0_exp _) x
          (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
      have hU : Hier (MH (action 0) ((n : O) + ((m + 1 : ℕ) : O))) 1 x =
          G (1 + ((n : O) + ((m + 1 : ℕ) : O))) x := by
        have hnat : (n : O) + ((m + 1 : ℕ) : O) = ((n + (m + 1) : ℕ) : O) := by exact_mod_cast rfl
        rw [hnat, congrFun (U_nat (n + (m + 1))) x]
      rw [add_assoc, ← hU]
      exact h1.trans hstep
  | T o τ c =>
    obtain ⟨go, o0, -, -⟩ := hf
    have ho : cv o ≠ 0 := (FiniteArityVeblenCode.eval_pos_good go o0).ne'
    refine ⟨cv o, max x (max (cv τ) (cv c)), fun L hL => ?_, fun m hm => ?_⟩
    · simp only [FOp3.sem]
      rw [limit_markers ho (cv τ) (cv c) hL]
      simp only [Tf, Hier_zero]
    · simp only [FOp3.sem]
      have hge : ((m + 1 : ℕ) : O) + 1 ≤ ((2 ^ m : ℕ) : O) := by
        have h2m : m + 1 + 1 ≤ 2 ^ m := two_pow_ge_add_two hm
        exact_mod_cast h2m
      have hstep := MH_idx_mono (Tf_exp (cv o) (cv τ) (cv c)) x hge
      rw [MH_add_one] at hstep
      have h1 : Hier (MH (Tf (cv o) (cv τ) (cv c)) ((m + 1 : ℕ) : O)) 1 x ≤
          Delta (MH (Tf (cv o) (cv τ) (cv c)) ((m + 1 : ℕ) : O)) x :=
        Hier_idx_mono (lt_MH (Tf_exp _ _ _) _) x
          (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
      rw [pending_row ho (cv τ) (cv c) m] at h1
      simp only [Tf, Hier_zero] at h1
      exact h1.trans hstep
  | P o τ c k =>
    obtain ⟨go, o0, -, -⟩ := hf
    have ho : cv o ≠ 0 := (FiniteArityVeblenCode.eval_pos_good go o0).ne'
    refine ⟨cv o + ((k + 1 : ℕ) : O), max x (max (cv τ) (cv c)), fun L hL => ?_, fun m hm => ?_⟩
    · simp only [FOp3.sem]
      rw [MH_add (Tf_exp _ _ _),
        limit_markers ho (cv τ) (cv c) ((isNormal_add_right _).map_isSuccLimit hL), add_assoc]
      simp only [Tf, Hier_zero]
    · simp only [FOp3.sem]
      rw [MH_add (Tf_exp _ _ _)]
      have hge : (((k + 1 : ℕ) : O) + ((m + 1 : ℕ) : O)) + 1 ≤
          ((k + 1 : ℕ) : O) + ((2 ^ m : ℕ) : O) := by
        have h2m : (k + 1) + (m + 1) + 1 ≤ (k + 1) + 2 ^ m := by
          have := two_pow_ge_add_two hm; omega
        exact_mod_cast h2m
      have hstep := MH_idx_mono (Tf_exp (cv o) (cv τ) (cv c)) x hge
      rw [MH_add_one] at hstep
      have h1 : Hier (MH (Tf (cv o) (cv τ) (cv c)) (((k + 1) + (m + 1) : ℕ) : O)) 1 x ≤
          Delta (MH (Tf (cv o) (cv τ) (cv c)) (((k + 1 : ℕ) : O) + ((m + 1 : ℕ) : O))) x := by
        have hcast : (((k + 1) + (m + 1) : ℕ) : O) = ((k + 1 : ℕ) : O) + ((m + 1 : ℕ) : O) := by
          exact_mod_cast rfl
        rw [hcast]
        exact Hier_idx_mono (lt_MH (Tf_exp _ _ _) _) x
          (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
      have hP := congrFun (pending_row ho (cv τ) (cv c) (k + m + 1)) x
      simp only [Tf, Hier_zero] at hP
      have hidx : ((k + m + 1 + 1 : ℕ) : O) = ((k + 1 : ℕ) : O) + ((m + 1 : ℕ) : O) := by
        have : k + m + 1 + 1 = (k + 1) + (m + 1) := by omega
        exact_mod_cast this
      rw [add_assoc, ← hidx, ← hP]
      have hidx2 : (((k + 1) + (m + 1) : ℕ) : O) = ((k + m + 1 + 1 : ℕ) : O) := by
        have : (k + 1) + (m + 1) = k + m + 1 + 1 := by omega
        exact_mod_cast this
      rw [← hidx2]
      exact h1.trans hstep

/-- Helper: repeating `node · k` / `unit · l` / `mark · b` in `eval`. -/
private theorem eval_rep_node_val {z : Zone} (i : Term z) (k : Term z.under) :
    ∀ n : ℕ, (Term.rep (fun j => .node j k) n i).eval.val = i.eval.val + ω ^ k.eval.val * (n : O) := by
  intro n
  induction n with
  | zero => simp [Term.rep]
  | succ n ih =>
    simp only [Term.rep, Function.iterate_succ_apply'] at ih ⊢
    change (Term.eval ((fun j => j.node k)^[n] i)).val + ω ^ k.eval.val = _
    rw [ih, add_assoc, Nat.cast_succ, mul_add, mul_one]

private theorem eval_rep_node_op (i : Forest) (hi : InF3 i = true) (k : Items) :
    ∀ n : ℕ, (Term.rep (fun (j : Forest) => j.node k) n i).eval.op =
      Hier i.eval.op (ω ^ k.eval.val * (n : O)) := by
  obtain ⟨-, -, -, hf⟩ := nfp3_spec i hi
  obtain ⟨-, hop⟩ := hf rfl
  have hexp : ∀ x, x < i.eval.op x := hop ▸ fop3_sem_exp (nfp3 i).2
  intro n
  induction n with
  | zero => simp [Term.rep, Hier_zero]
  | succ n ih =>
    simp only [Term.rep, Function.iterate_succ_apply'] at ih ⊢
    change Hier ((fun (j : Forest) => j.node k)^[n] i).eval.op (ω ^ k.eval.val) = _
    funext x
    rw [ih, Hier_add hexp, Nat.cast_succ, mul_add, mul_one]

private theorem eval_rep_unit_val (i : Items) (l : Forest) :
    ∀ n : ℕ, (Term.rep (fun j => .unit j l) n i).eval.val = (l.eval.op)^[n] i.eval.val := by
  intro n
  induction n with
  | zero => simp [Term.rep]
  | succ n ih =>
    simp only [Term.rep, Function.iterate_succ_apply'] at ih ⊢
    change l.eval.op ((fun j => j.unit l)^[n] i).eval.val = _
    rw [ih]

private theorem eval_rep_mark_op (l : Forest) (hl : InF3 l = true) (b : Body) (hb : InF3 b = true) :
    ∀ n : ℕ, (Term.rep (fun j => .mark j b) n l).eval.op =
      MH l.eval.op (ω ^ b.eval.val * (n : O)) := by
  obtain ⟨-, -, -, hf⟩ := nfp3_spec l hl
  obtain ⟨-, hop⟩ := hf rfl
  obtain ⟨-, -, hbstem, -⟩ := nfp3_spec b hb
  have hexp : ∀ x, x < l.eval.op x := hop ▸ fop3_sem_exp (nfp3 l).2
  intro n
  induction n with
  | zero => simp [Term.rep, MH_zero]
  | succ n ih =>
    simp only [Term.rep, Function.iterate_succ_apply'] at ih ⊢
    have hstep : (Term.mark ((fun j => j.mark b)^[n] l) b).eval.op =
        MH ((fun j => j.mark b)^[n] l).eval.op (ω ^ b.eval.val) := by
      change it b.eval.stem (ω ^ b.eval.val) _ = _
      rw [hbstem]; rfl
    rw [hstep, ih, MH_add hexp, Nat.cast_succ, mul_add, mul_one]

/-- **Main domination induction on all `InF3` limit terms for `m ≥ 2`.** -/
theorem dom_inF3 : ∀ {z : Zone} {t : Term z} {f : ℕ → Term z},
    Term.Lim t f → InF3 t = true →
    (z ≠ .forest → ∀ m, 2 ≤ m → fsΓ t.eval.val m ≤ (f m).eval.val) ∧
    (z = .forest → ∀ x, t.eval.op x < Γ₀ → ∀ m, 2 ≤ m → fsΓ (t.eval.op x) m ≤ (f m).eval.op x) := by
  intro z t f hlim
  induction hlim with
  | @node z i k f hk ih =>
    intro hF
    simp only [InF3, Bool.and_eq_true] at hF
    have hplain : Term.Plain z.under := by
      cases z <;> simp [Zone.under, Term.Plain, LogicUnity.Lanes.AstraA3.Term.Plain]
    have hconv := hk.converges.1 hplain
    have hklim : IsSuccLimit k.eval.val := isSuccLimit_of_lt_iSup (fun n => hconv.1 (n + 1)) hconv.2
    have hne : z.under ≠ .forest := by cases z <;> decide
    have ihk := (ih hF.2).1 hne
    refine ⟨fun _ m hm => ?_, fun hz x hΓ m hm => ?_⟩
    · have hΓ : (Term.node i k).eval.val < Γ₀ := InF3_lt_gamma0 (by simp [InF3, hF.1, hF.2])
      change fsΓ (i.eval.val + ω ^ k.eval.val) m ≤ i.eval.val + ω ^ (f m).eval.val
      have hpowΓ : ω ^ k.eval.val < Γ₀ := lt_of_le_of_lt le_add_self hΓ
      calc fsΓ (i.eval.val + ω ^ k.eval.val) m
          ≤ i.eval.val + fsΓ (ω ^ k.eval.val) m := fsΓ_add_le (isSuccLimit_opow hklim.ne_bot) hΓ m
        _ ≤ i.eval.val + ω ^ (f m).eval.val :=
            add_le_add le_rfl (fsΓ_opow_le hklim hpowΓ (ihk m hm))
    · subst hz
      obtain ⟨-, -, -, hspec⟩ := nfp3_spec i hF.1
      obtain ⟨fg, fop⟩ := hspec rfl
      change Hier i.eval.op (ω ^ k.eval.val) x < Γ₀ at hΓ
      change fsΓ (Hier i.eval.op (ω ^ k.eval.val) x) m ≤ Hier i.eval.op (ω ^ (f m).eval.val) x
      rw [fop] at hΓ ⊢
      have hkΓ : k.eval.val < Γ₀ := InF3_lt_gamma0 hF.2
      have hfm0 : 0 < (f m).eval.val := lt_of_lt_of_le (fsΓ_pos hkΓ hklim m) (ihk m hm)
      exact fop3_node_dom fg hklim hΓ hfm0 (ihk m hm)
  | @nodeLeaf z i k =>
    intro hF
    simp only [InF3, Bool.and_eq_true] at hF
    refine ⟨fun _ m hm => ?_, fun hz x hΓ m hm => ?_⟩
    · have hΓ : (Term.node i (.node k .nil)).eval.val < Γ₀ :=
        InF3_lt_gamma0 (by simp [InF3, hF.1, hF.2])
      rw [eval_rep_node_val i k (2 ^ m)]
      have hval : (Term.node i (.node k .nil)).eval.val = i.eval.val + ω ^ (k.eval.val + 1) := by
        simp [Term.eval]
      rw [hval] at hΓ ⊢
      have hpowΓ : ω ^ (k.eval.val + 1) < Γ₀ := lt_of_le_of_lt le_add_self hΓ
      calc fsΓ (i.eval.val + ω ^ (k.eval.val + 1)) m
          ≤ i.eval.val + fsΓ (ω ^ (k.eval.val + 1)) m :=
            fsΓ_add_le (isSuccLimit_opow (add_one_ne_zero' _)) hΓ m
        _ = i.eval.val + ω ^ k.eval.val * ((m : O) + 1) := by rw [fsΓ_opow_succ hpowΓ m]
        _ ≤ i.eval.val + ω ^ k.eval.val * ((2 ^ m : ℕ) : O) :=
            add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast two_pow_ge_add_one m) _)
    · subst hz
      obtain ⟨-, -, -, hspec⟩ := nfp3_spec i hF.1
      obtain ⟨fg, fop⟩ := hspec rfl
      rw [eval_rep_node_op i hF.1 k (2 ^ m)]
      have hop : (Term.node i (.node k .nil)).eval.op x = Hier i.eval.op (ω ^ (k.eval.val + 1)) x := by
        simp [Term.eval]
      rw [hop, fop] at hΓ ⊢
      exact fop3_nodeLeaf_dom fg hΓ hm
  | @unit i l f hl ih =>
    intro hF
    simp only [InF3, Bool.and_eq_true] at hF
    refine ⟨fun _ m hm => ?_, fun h => absurd h (by decide)⟩
    have hΓ : (Term.unit i l).eval.val < Γ₀ := InF3_lt_gamma0 (by simp [InF3, hF.1, hF.2])
    exact (ih hF.2).2 rfl i.eval.val hΓ m hm
  | @unitLeaf i l =>
    intro hF
    simp only [InF3, Bool.and_eq_true] at hF
    refine ⟨fun _ m hm => ?_, fun h => absurd h (by decide)⟩
    have hΓ : (Term.unit i (.node l .nil)).eval.val < Γ₀ :=
      InF3_lt_gamma0 (by simp [InF3, hF.1, hF.2])
    obtain ⟨-, -, -, hspec⟩ := nfp3_spec l hF.2.1
    obtain ⟨fg, fop⟩ := hspec rfl
    rw [eval_rep_unit_val i l (2 ^ m)]
    have hval : (Term.unit i (.node l .nil)).eval.val = Hier l.eval.op 1 i.eval.val := by
      simp [Term.eval]
    rw [hval, fop] at hΓ ⊢
    exact fop3_unitLeaf_dom fg hΓ hm
  | @mark l b f hb ih =>
    intro hF
    simp only [InF3, Bool.and_eq_true] at hF
    refine ⟨fun h => absurd rfl h, fun _ x hΓ m hm => ?_⟩
    have hblim_lt : IsSuccLimit b.eval.val ∧ (f m).eval.val < b.eval.val := by
      cases hb with
      | @node _ i k g hk =>
        have hplain : Term.Plain Zone.body.under := by
          simp [Zone.under, Term.Plain, LogicUnity.Lanes.AstraA3.Term.Plain]
        have hconv := hk.converges.1 hplain
        have hklim : IsSuccLimit k.eval.val :=
          isSuccLimit_of_lt_iSup (fun n => hconv.1 (n + 1)) hconv.2
        exact ⟨(isNormal_add_right i.eval.val).map_isSuccLimit (isSuccLimit_opow hklim.ne_bot),
          (isNormal_add_right i.eval.val).strictMono
            ((opow_lt_opow_iff_right one_lt_omega0).2 (hconv.1 m))⟩
      | @nodeLeaf _ i k =>
        have hval : (Term.node i (.node k .nil)).eval.val = i.eval.val + ω ^ (k.eval.val + 1) := by
          simp [Term.eval]
        rw [hval, eval_rep_node_val i k (2 ^ m)]
        refine ⟨(isNormal_add_right i.eval.val).map_isSuccLimit (isSuccLimit_opow (add_one_ne_zero' _)),
          (isNormal_add_right i.eval.val).strictMono ?_⟩
        rw [opow_add, opow_one]
        exact mul_lt_mul_of_pos_left (natCast_lt_omega0 (2 ^ m)) (opow_pos _ omega0_pos)
      | deep _ => simp [InF3] at hF
      | copyLeaf _ _ => simp [InF3] at hF
    obtain ⟨hblim, hlt_bm⟩ := hblim_lt
    have ihb := (ih hF.2).1 (by decide) m hm
    obtain ⟨-, -, -, hspec⟩ := nfp3_spec l hF.1
    obtain ⟨fg, fop⟩ := hspec rfl
    have hstep : ∀ u : Body, InF3 u = true → (Term.mark l u).eval.op x = MH l.eval.op (ω ^ u.eval.val) x := by
      intro u hu
      obtain ⟨-, -, hstem, -⟩ := nfp3_spec u hu
      change it u.eval.stem (ω ^ u.eval.val) l.eval.op x = _
      rw [hstem]; rfl
    have hfmF : InF3 (f m) = true := lim_inF3 hb hF.2 m
    rw [hstep b hF.2] at hΓ ⊢
    dsimp only
    rw [hstep (f m) hfmF]
    rw [fop] at hΓ ⊢
    obtain ⟨o₀, z, hlimM, -⟩ := fop3_mh_char fg x
    have hbΓ : b.eval.val < Γ₀ := InF3_lt_gamma0 hF.2
    have hfm0 : 0 < (f m).eval.val := lt_of_lt_of_le (fsΓ_pos hbΓ hblim m) ihb
    have hL : IsSuccLimit (ω ^ b.eval.val) := isSuccLimit_opow hblim.ne_bot
    have hL' : IsSuccLimit (ω ^ (f m).eval.val) := isSuccLimit_opow (ne_of_gt hfm0)
    rw [hlimM _ hL] at hΓ ⊢
    rw [hlimM _ hL']
    have hLΓ : ω ^ b.eval.val < Γ₀ := by
      obtain ⟨ι, -, hG, -, -⟩ := iota_of_G ((isNormal_add_right o₀).map_isSuccLimit hL).ne_bot z
      exact lt_of_le_of_lt (le_add_self.trans (left_le_veblen _ ι)) (hG ▸ hΓ)
    exact fsΓ_G_limit_le hL hΓ (opow_pos _ omega0_pos)
      ((opow_lt_opow_iff_right one_lt_omega0).2 hlt_bm) (fsΓ_opow_le hblim hLΓ ihb)
  | @markLeaf l b =>
    intro hF
    simp only [InF3, Bool.and_eq_true] at hF
    refine ⟨fun h => absurd rfl h, fun _ x hΓ m hm => ?_⟩
    obtain ⟨-, -, -, hspec⟩ := nfp3_spec l hF.1
    obtain ⟨fg, fop⟩ := hspec rfl
    obtain ⟨-, -, hbstem, -⟩ := nfp3_spec b hF.2.1
    have hstep : (Term.mark l (.node b .nil)).eval.op x =
        MH l.eval.op (ω ^ (b.eval.val + 1)) x := by
      change it (Term.node b .nil).eval.stem (ω ^ (Term.node b .nil).eval.val) l.eval.op x = _
      have hstem' : (Term.node b .nil).eval.stem = Delta := hbstem
      have hval' : (Term.node b .nil).eval.val = b.eval.val + 1 := by simp [Term.eval]
      rw [hstem', hval']; rfl
    rw [hstep] at hΓ ⊢
    dsimp only
    rw [eval_rep_mark_op l hF.1 b hF.2.1 (2 ^ m)]
    rw [fop] at hΓ ⊢
    obtain ⟨o₀, z, hlimM, hfinM⟩ := fop3_mh_char fg x
    have hL : IsSuccLimit (ω ^ (b.eval.val + 1)) := isSuccLimit_opow (add_one_ne_zero' _)
    rw [hlimM _ hL] at hΓ ⊢
    have hLΓ : ω ^ (b.eval.val + 1) < Γ₀ := by
      obtain ⟨ι, -, hG, -, -⟩ := iota_of_G ((isNormal_add_right o₀).map_isSuccLimit hL).ne_bot z
      exact lt_of_le_of_lt (le_add_self.trans (left_le_veblen _ ι)) (hG ▸ hΓ)
    rcases eq_or_ne b.eval.val 0 with hb0 | hbne
    · rw [hb0, zero_add, opow_one] at hΓ hL hLΓ ⊢
      rw [opow_zero, one_mul]
      have hfsω : fsΓ ω m ≤ ((m + 1 : ℕ) : O) := by
        have h1 : (ω : O) = ω ^ ((0 : O) + 1) := by rw [zero_add, opow_one]
        rw [h1, fsΓ_opow_succ (h1 ▸ hLΓ) m, opow_zero, one_mul, Nat.cast_succ]
      have h1 := fsΓ_G_limit_le hL hΓ (by exact_mod_cast Nat.succ_pos m)
        (natCast_lt_omega0 (m + 1)) hfsω
      exact h1.trans (hfinM m hm)
    · have hL' : IsSuccLimit (ω ^ b.eval.val * ((2 ^ m : ℕ) : O)) :=
        isSuccLimit_mul_left (isSuccLimit_opow hbne) (by exact_mod_cast Nat.two_pow_pos m)
      rw [hlimM _ hL']
      have hlt' : ω ^ b.eval.val * ((2 ^ m : ℕ) : O) < ω ^ (b.eval.val + 1) := by
        rw [opow_add, opow_one]
        exact mul_lt_mul_of_pos_left (natCast_lt_omega0 (2 ^ m)) (opow_pos _ omega0_pos)
      have hfs' : fsΓ (ω ^ (b.eval.val + 1)) m ≤ ω ^ b.eval.val * ((2 ^ m : ℕ) : O) := by
        rw [fsΓ_opow_succ hLΓ m]
        exact mul_le_mul_right (by exact_mod_cast two_pow_ge_add_one m) _
      exact fsΓ_G_limit_le hL hΓ
        (mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.two_pow_pos m)) hlt' hfs'
  | deep _ => intro h; simp [InF3] at h
  | copyLeaf _ _ => intro h; simp [InF3] at h
  | omega => intro h; simp [InF3] at h

/-- **Domination of `sysΓ` by `InF3` limit terms** (for all `m > 0`, since `sysΓ` clamps `m < 2` to `0`). -/
theorem dom_gamma0 {t : Roots} {f : ℕ → Roots} (ht : InF3 t = true) (hlim : Term.Lim t f)
    (m : ℕ) (_ : 0 < m) : sysΓ.fs t.eval.val m ≤ (f m).eval.val := by
  unfold sysΓ fsΓC
  dsimp only
  split_ifs with h
  · exact zero_le
  · exact (dom_inF3 hlim ht).1 (by decide) m (by omega)

/-! ## Section 4: Exact surjectivity of `InF3` onto `Iio Γ₀` -/

private theorem body_of_items_below {α : O}
    (hItems : ∀ β < α, ∃ u : Items, InF3 u = true ∧ u.eval.val = β) :
    ∀ γ < α, ∃ b : Body, InF3 b = true ∧ b.eval.val = γ := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hγα
    rcases eq_or_ne γ 0 with rfl | hγ0
    · exact ⟨.nil, rfl, rfl⟩
    · obtain ⟨ζ, c, hcan_eq, -⟩ := exists_canon γ hγ0
      have hζlt : ζ < γ := by
        rw [hcan_eq]
        simpa only [add_zero] using (isNormal_add_right ζ).strictMono (opow_pos c omega0_pos)
      have hcα : c < α :=
        ((right_le_opow c one_lt_omega0).trans (le_add_self.trans hcan_eq.ge)).trans_lt hγα
      obtain ⟨b₀, hb₀F, hb₀v⟩ := ih ζ hζlt (hζlt.trans hγα)
      obtain ⟨u, huF, huv⟩ := hItems c hcα
      refine ⟨.node b₀ u, ?_, ?_⟩
      · simp [InF3, hb₀F]; exact huF
      · change b₀.eval.val + ω ^ u.eval.val = γ
        rw [hb₀v, huv, ← hcan_eq]

private theorem kids_of_items_below {α : O}
    (hItems : ∀ β < α, ∃ u : Items, InF3 u = true ∧ u.eval.val = β) :
    ∀ γ < α, ∃ k : Term .kids, InF3 k = true ∧ k.eval.val = γ := by
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hγα
    rcases eq_or_ne γ 0 with rfl | hγ0
    · exact ⟨.nil, rfl, rfl⟩
    · obtain ⟨ζ, c, hcan_eq, -⟩ := exists_canon γ hγ0
      have hζlt : ζ < γ := by
        rw [hcan_eq]
        simpa only [add_zero] using (isNormal_add_right ζ).strictMono (opow_pos c omega0_pos)
      have hcα : c < α :=
        ((right_le_opow c one_lt_omega0).trans (le_add_self.trans hcan_eq.ge)).trans_lt hγα
      obtain ⟨k₀, hk₀F, hk₀v⟩ := ih ζ hζlt (hζlt.trans hγα)
      obtain ⟨u, huF, huv⟩ := hItems c hcα
      refine ⟨.node k₀ u, ?_, ?_⟩
      · simp [InF3, hk₀F]; exact huF
      · change k₀.eval.val + ω ^ u.eval.val = γ
        rw [hk₀v, huv, ← hcan_eq]

private theorem roots_of_items_below {α : O}
    (hItems : ∀ β < α, ∃ u : Items, InF3 u = true ∧ u.eval.val = β) :
    ∀ γ < α, ∃ t : Roots, InF3 t = true ∧ t.eval.val = γ := by
  have hKids := kids_of_items_below hItems
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hγα
    rcases eq_or_ne γ 0 with rfl | hγ0
    · exact ⟨.nil, rfl, rfl⟩
    · obtain ⟨ζ, c, hcan_eq, -⟩ := exists_canon γ hγ0
      have hζlt : ζ < γ := by
        rw [hcan_eq]
        simpa only [add_zero] using (isNormal_add_right ζ).strictMono (opow_pos c omega0_pos)
      have hcα : c < α :=
        ((right_le_opow c one_lt_omega0).trans (le_add_self.trans hcan_eq.ge)).trans_lt hγα
      obtain ⟨t₀, ht₀F, ht₀v⟩ := ih ζ hζlt (hζlt.trans hγα)
      obtain ⟨k, hkF, hkv⟩ := hKids c hcα
      refine ⟨.node t₀ k, ?_, ?_⟩
      · simp [InF3, ht₀F]; exact hkF
      · change t₀.eval.val + ω ^ k.eval.val = γ
        rw [ht₀v, hkv, ← hcan_eq]

/-- Exact operator builder: for every `0 < K < α`, build `l : Forest` in `InF3` with `l.eval.op = G K`. -/
private theorem forest_G_of_below {α : O}
    (hItems : ∀ β < α, ∃ u : Items, InF3 u = true ∧ u.eval.val = β) :
    ∀ K, 0 < K → K < α → ∃ l : Forest, InF3 l = true ∧ l.eval.op = G K := by
  have hBody := body_of_items_below hItems
  intro K
  induction K using WellFoundedLT.induction with
  | ind K ih =>
    intro hK0 hKα
    obtain ⟨ζ, c, hcan_eq, -⟩ := exists_canon K (ne_of_gt hK0)
    have hcα : c < α :=
      ((right_le_opow c one_lt_omega0).trans (le_add_self.trans hcan_eq.ge)).trans_lt hKα
    rcases eq_or_ne ζ 0 with hζ0 | hζne
    · rw [hζ0, zero_add] at hcan_eq
      rcases eq_or_ne c 0 with hc0 | hcne
      · rw [hc0, opow_zero] at hcan_eq
        refine ⟨.node .nil .nil, rfl, ?_⟩
        change Hier (action 0) (ω ^ (0 : O)) = G K
        rw [opow_zero, hcan_eq]
        simpa only [Nat.cast_zero, MH_zero, add_zero] using U_nat 0
      · obtain ⟨b, hbF, hbv⟩ := hBody c hcα
        obtain ⟨-, -, hbstem, -⟩ := nfp3_spec b hbF
        refine ⟨.mark .nil b, by simp [InF3, hbF], ?_⟩
        change it b.eval.stem (ω ^ b.eval.val) (action 0) = G K
        rw [hbstem, hbv]
        change MH (action 0) (ω ^ c) = G K
        rw [(U_main (ω ^ c)).2 (isSuccLimit_opow hcne),
          Ordinal.one_add_of_omega0_le (by
            simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.2 hcne)),
          ← hcan_eq]
    · have hζlt : ζ < K := by
        rw [hcan_eq]
        simpa only [add_zero] using (isNormal_add_right ζ).strictMono (opow_pos c omega0_pos)
      obtain ⟨l₀, hl₀F, hl₀op⟩ := ih ζ hζlt (pos_iff_ne_zero.2 hζne) (hζlt.trans hKα)
      have hTf : G ζ = Tf ζ 0 0 := by funext x; simp [Tf, Hier_zero]
      rcases eq_or_ne c 0 with hc0 | hcne
      · rw [hc0, opow_zero] at hcan_eq
        refine ⟨.node (.mark l₀ .nil) .nil, by simp [InF3, hl₀F], ?_⟩
        change Hier (it Delta (ω ^ (0 : O)) l₀.eval.op) (ω ^ (0 : O)) = G K
        rw [opow_zero, hl₀op, hTf]
        change Hier (MH (Tf ζ 0 0) 1) 1 = G K
        have hP := pending_row hζne 0 0 0
        simp only [Nat.zero_add, Nat.cast_one, max_self] at hP
        rw [hP, ← hcan_eq]
        funext x; simp [Tf, Hier_zero]
      · obtain ⟨b, hbF, hbv⟩ := hBody c hcα
        obtain ⟨-, -, hbstem, -⟩ := nfp3_spec b hbF
        refine ⟨.mark l₀ b, by simp [InF3, hl₀F, hbF], ?_⟩
        change it b.eval.stem (ω ^ b.eval.val) l₀.eval.op = G K
        rw [hbstem, hbv, hl₀op, hTf]
        change MH (Tf ζ 0 0) (ω ^ c) = G K
        rw [limit_markers hζne 0 0 (isSuccLimit_opow hcne), max_self, ← hcan_eq]
        funext x; simp [Tf, Hier_zero]

/-- Exact hierarchy builder: given `l₀.eval.op = G K` (`K ≠ 0`), build `Hier (G K) d` for every `d < α`. -/
private theorem forest_hier_G_of_below {α K : O}
    (hItems : ∀ β < α, ∃ u : Items, InF3 u = true ∧ u.eval.val = β)
    (l₀ : Forest) (hl₀F : InF3 l₀ = true) (hl₀op : l₀.eval.op = G K) :
    ∀ d < α, ∃ l : Forest, InF3 l = true ∧ l.eval.op = Hier (G K) d := by
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro hdα
    rcases eq_or_ne d 0 with rfl | hd0
    · exact ⟨l₀, hl₀F, by rw [hl₀op]; funext x; simp [Hier_zero]⟩
    · obtain ⟨ζ, c, hcan_eq, -⟩ := exists_canon d hd0
      have hζlt : ζ < d := by
        rw [hcan_eq]
        simpa only [add_zero] using (isNormal_add_right ζ).strictMono (opow_pos c omega0_pos)
      have hcα : c < α :=
        ((right_le_opow c one_lt_omega0).trans (le_add_self.trans hcan_eq.ge)).trans_lt hdα
      obtain ⟨l₁, hl₁F, hl₁op⟩ := ih ζ hζlt (hζlt.trans hdα)
      obtain ⟨u, huF, huv⟩ := hItems c hcα
      refine ⟨.node l₁ u, by simp [InF3, hl₁F]; exact huF, ?_⟩
      change Hier l₁.eval.op (ω ^ u.eval.val) = Hier (G K) d
      rw [hl₁op, huv, hcan_eq]
      funext x
      exact Hier_add (G_exp K) ζ (ω ^ c) x

/-- Every ordinal `< Γ₀` is the value of an `InF3` `Items` term. -/
theorem inF3_items_surj : ∀ α < Γ₀, ∃ u : Items, InF3 u = true ∧ u.eval.val = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hαΓ
    rcases eq_or_ne α 0 with rfl | hα0
    · exact ⟨.nil, rfl, rfl⟩
    · obtain ⟨ζ, c, hcan_eq, hcan_dvd⟩ := exists_canon α hα0
      rcases eq_or_ne ζ 0 with hζ0 | hζne
      · rw [hζ0, zero_add] at hcan_eq
        rcases (right_le_opow c one_lt_omega0).lt_or_eq with hclt | hceq
        · have hcα : c < α := hcan_eq.symm ▸ hclt
          obtain ⟨u, huF, huv⟩ := ih c hcα (hcα.trans hαΓ)
          refine ⟨.node .nil u, by simp [InF3]; exact huF, ?_⟩
          change 0 + ω ^ u.eval.val = α
          rw [zero_add, huv, ← hcan_eq]
        · have hα_fix : ω ^ α = α := by rw [hcan_eq, ← hceq]; exact hceq.symm
          have hItems_below : ∀ β < α, ∃ u : Items, InF3 u = true ∧ u.eval.val = β :=
            fun β hβ => ih β hβ (hβ.trans hαΓ)
          obtain ⟨e1, e2⟩ := nf α
          set K := invVeblen₁ α
          set β := invVeblen₂ α
          have hαeq : veblen K β = α := by rw [e1, hα_fix]
          have hKlt : K < α := hα_fix ▸ invVeblen₁_lt_of_lt_gamma0 (hα_fix.symm ▸ hαΓ)
          have hβlt : β < α := by
            rcases (right_le_veblen K β).lt_or_eq with h | h
            · exact hαeq ▸ h
            · exfalso
              have hβα : β = α := h.trans hαeq
              have hlt' : β < α := by rw [← hα_fix]; exact e2
              exact lt_irrefl α (hβα ▸ hlt')
          have hK0 : K ≠ 0 := by
            intro hKz
            rw [hKz, veblen_zero_apply] at hαeq
            have hβα : β = α := le_antisymm hβlt.le (by
              rw [← hα_fix] at hαeq
              exact (opow_le_opow_iff_right one_lt_omega0).1 hαeq.ge)
            exact lt_irrefl α (hβα ▸ hβlt)
          obtain ⟨lK, hlKF, hlKop⟩ := forest_G_of_below hItems_below K (pos_iff_ne_zero.2 hK0) hKlt
          rcases eq_or_ne β 0 with hβ0 | hβne
          · refine ⟨.unit .nil lK, by simp [InF3, hlKF], ?_⟩
            change lK.eval.op 0 = α
            rw [hlKop, ← hαeq, hβ0]
            have h0lt : (0 : O) < veblen K 0 :=
              lt_of_lt_of_le zero_lt_one (by
                rw [← opow_zero (a := ω), ← veblen_zero_apply]
                exact veblen_le_left zero_le 0)
            have hl0 : IsLeast {γ : O | 0 < veblen K γ} 0 := ⟨h0lt, fun _ _ => zero_le⟩
            exact (DeepTermCompare2.least_form hK0 (G_least K) hl0).1
          · obtain ⟨η, d, hcanβ_eq, -⟩ := exists_canon β hβne
            have hηlt : η < β := by
              rw [hcanβ_eq]
              simpa only [add_zero] using (isNormal_add_right η).strictMono (opow_pos d omega0_pos)
            rcases eq_or_ne d 0 with hd0 | hdne
            · rw [hd0, opow_zero] at hcanβ_eq
              have hlt_v : veblen K η < α := hαeq ▸ veblen_lt_veblen_iff_right.2 hηlt
              obtain ⟨u, huF, huv⟩ := ih (veblen K η) hlt_v (hlt_v.trans hαΓ)
              refine ⟨.unit u lK, by simp [InF3, huF, hlKF], ?_⟩
              change lK.eval.op u.eval.val = α
              rw [hlKop, huv, ← hαeq, hcanβ_eq]
              have hl : IsLeast {γ : O | veblen K η < veblen K γ} (η + 1) :=
                ⟨veblen_lt_veblen_iff_right.2 (lt_add_one η),
                  fun _ hγ => Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hγ)⟩
              exact (DeepTermCompare2.least_form hK0 (G_least K) hl).1
            · have hdα : d < α :=
                ((right_le_opow d one_lt_omega0).trans (le_add_self.trans hcanβ_eq.ge)).trans_lt hβlt
              obtain ⟨ld, hldF, hldop⟩ :=
                forest_hier_G_of_below hItems_below lK hlKF hlKop d hdα
              have hd1 : (1 : O) ≤ d := Order.one_le_iff_ne_zero.2 hdne
              rcases eq_or_ne η 0 with hη0 | hηne
              · rw [hη0, zero_add] at hcanβ_eq
                refine ⟨.unit .nil ld, by simp [InF3, hldF], ?_⟩
                change ld.eval.op 0 = α
                rw [hldop, ← hαeq, hcanβ_eq]
                have h0lt : (0 : O) < veblen K 0 :=
                  lt_of_lt_of_le zero_lt_one (by
                    rw [← opow_zero (a := ω), ← veblen_zero_apply]
                    exact veblen_le_left zero_le 0)
                have hl0 : IsLeast {γ : O | 0 < veblen K γ} 0 := ⟨h0lt, fun _ _ => zero_le⟩
                rw [(DeepTermCompare2.least_form hK0 (G_least K) hl0).2 d hd1, zero_add]
              · have hlt_v : veblen K η < α := hαeq ▸ veblen_lt_veblen_iff_right.2 hηlt
                obtain ⟨u, huF, huv⟩ := ih (veblen K η) hlt_v (hlt_v.trans hαΓ)
                refine ⟨.unit u ld, by simp [InF3, huF, hldF], ?_⟩
                change ld.eval.op u.eval.val = α
                rw [hldop, huv, ← hαeq, hcanβ_eq]
                have hl : IsLeast {γ : O | veblen K η < veblen K γ} (η + 1) :=
                  ⟨veblen_lt_veblen_iff_right.2 (lt_add_one η),
                    fun _ hγ => Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 hγ)⟩
                rw [(DeepTermCompare2.least_form hK0 (G_least K) hl).2 d hd1, add_assoc,
                  Ordinal.one_add_of_omega0_le (by
                    simpa only [opow_one] using opow_le_opow_right omega0_pos hd1)]
      · have hζlt : ζ < α := by
          rw [hcan_eq]
          simpa only [add_zero] using (isNormal_add_right ζ).strictMono (opow_pos c omega0_pos)
        obtain ⟨q, hq⟩ := hcan_dvd
        have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hζne hq
        have hpow_le : ω ^ c ≤ ζ := by
          rw [hq]
          exact le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.2 hq0)
        have hcα : c < α := by
          calc c ≤ ω ^ c := right_le_opow c one_lt_omega0
            _ ≤ ζ := hpow_le
            _ < α := hζlt
        obtain ⟨u₁, hu₁F, hu₁v⟩ := ih ζ hζlt (hζlt.trans hαΓ)
        obtain ⟨u₂, hu₂F, hu₂v⟩ := ih c hcα (hcα.trans hαΓ)
        refine ⟨.node u₁ u₂, by simp [InF3, hu₁F]; exact hu₂F, ?_⟩
        change u₁.eval.val + ω ^ u₂.eval.val = α
        rw [hu₁v, hu₂v, ← hcan_eq]

/-- **Exact surjectivity of `InF3` roots onto `Iio Γ₀`.** Every ordinal below `Γ₀` is the
value (and hence exact raw rank) of a copy-head-free `DeepItems` root. -/
theorem inF3_surjective : ∀ α < Γ₀, ∃ t : Roots, InF3 t = true ∧ t.eval.val = α :=
  roots_of_items_below inF3_items_surj

/-! ## Section 5: Main Theorems — Hardy Visibility and Laver-`F` Lower Bound up to `Γ₀` -/

/-- **Hardy visibility up to `Γ₀` for all `InF3` roots (`m ≥ 2`).**
For every copy-head-free `DeepItems` root `t` (`InF3 t = true`) and every `m ≥ 2`, if Qi's
numeric evaluator terminates on `t.rows` at input `m` with output `v`, then `v` dominates the
binary-Veblen Hardy function `hardy fsΓ t.eval.val m`. -/
theorem hardy_visibility_gamma0 {t : Roots} (ht : InF3 t = true) {m v : ℕ} (hm : 2 ≤ m)
    (hc : Computes t.rows m v) : hardy fsΓ t.eval.val m ≤ v := by
  have hΓ : t.eval.val < Γ₀ := InF3_lt_gamma0 ht
  rw [← hardy_sysΓ t.eval.val hΓ m hm]
  exact hardy_le_output_deep sysΓ (fun r => InF3 r = true)
    (fun i hi => by simp only [InF3, Bool.and_eq_true] at hi; exact hi.1)
    (fun hF hM => move_inF3 hM rfl hF)
    (fun hF hL k => lim_inF3 hL hF k)
    (fun hF hL _ m' hm' => dom_gamma0 hF hL m' hm')
    ht hΓ hc

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **Hardy visibility in the dyadic algebra up to `Γ₀`.** For every leveled table system `H`,
every `InF3` root `t`, and every `m ≥ 2`, `2 ^ hardy fsΓ t.eval.val m` sits below one entry
of Laver's `F`. -/
theorem hardy_pow_le_F_gamma0 (H : Leveled) {t : Roots} (ht : InF3 t = true)
    {m v : ℕ} (hm : 2 ≤ m) (hc : Computes t.rows m v) :
    2 ^ hardy fsΓ t.eval.val m ≤ sig H (uL (m + t.rows.length)) :=
  (Nat.pow_le_pow_right (by norm_num) (hardy_visibility_gamma0 ht hm hc)).trans
    (pow_output_le_F H (valid_rows_inF3 ht) (by omega) hc)

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **Conditional Laver-`F` lower bound up to `Γ₀`.** Assuming Laver's `F` is total, every
ordinal `α < Γ₀` is the exact raw rank of a valid BLP tape `P` such that for every `m ≥ 2`,
`2 ^ hardy fsΓ α m ≤ sig (leveled_of_F h) (uL (m + P.length))`. -/
theorem hardy_F_of_rank_gamma0 (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n)
    {α : O} (hα : α < Γ₀) :
    ∃ P : Pat, Valid P ∧ HasRankRaw P α ∧
      ∀ m, 2 ≤ m → 2 ^ hardy fsΓ α m ≤ sig (leveled_of_F h) (uL (m + P.length)) := by
  obtain ⟨t, ht, hval⟩ := inF3_surjective α hα
  refine ⟨t.rows, valid_rows_inF3 ht, hval ▸ t.rank, fun m hm => ?_⟩
  obtain ⟨v, run, _⟩ := total_of_F h (valid_rows_inF3 ht) (m := m) (by omega)
  have := hardy_pow_le_F_gamma0 (leveled_of_F h) ht hm run
  rwa [hval] at this

end
end LogicUnity.CrossRepo.HardyVisibilityGamma0

#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.bachmannΓ
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.iSup_fsΓ
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.fsΓ_eq_veblen
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.hardy_le_output_deep
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.valid_rows_inF3
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.dom_gamma0
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.inF3_surjective
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.hardy_visibility_gamma0
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.hardy_pow_le_F_gamma0
#print axioms LogicUnity.CrossRepo.HardyVisibilityGamma0.hardy_F_of_rank_gamma0
