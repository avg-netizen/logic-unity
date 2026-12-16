import LogicUnity.CrossRepo.HardyVisibilityStd

/-! # Hardy visibility to `φ(ω, 0)`, part V1: a Veblen system of fundamental sequences

The fundamental sequences are read off the last Cantor term `ω^c` of `α = ζ + ω^c` and the
Veblen normal form `ω^c = φ(K, β)` with `β < φ(K, β)` (Mathlib's `invVeblen₁/₂`):

* `β` a limit: `φ(K, β)[n] = φ(K, β[n])` (for `K = 0`: `(ω^c)[n] = ω^(c[n])`);
* `K = 0`, `β = d + 1`: `(ω^(d+1))[n] = ω^d·(n+1)`;
* `K = K₁ + 1`, `β = 0` or `β = γ + 1`: `φ(K, β)[n] = φ(K₁, ·)^n (p + 1)` with `p = 0`,
  resp. `p = φ(K, γ)` — `n` iterates from the previous fixed point plus one.

For `ε₀ = φ(1, 0)` this gives `ω↑↑(n+1)`; below `ε₁` the system is the one of
`HardyVisibilityStd.lean` (`fs_eq_std`, in `HardyVeblenCheck.lean`).

* `lt_mono` — on limits below `Φ = φ(ω, 0)`: `α[n] < α`, `α[n] ≤ α[n+1]`.
* `above_fix` — a limit that is not a fixed point of `φ(K, ·)` has all its terms (`n ≥ 1`)
  above every smaller fixed point of `φ(K, ·)` (the general form of `above_eps0`).
* `tower` — between `φ(K₁+1, β)[0..]` and `φ(K₁+1, β)` the `φ(K₁, ·)`-tower is passed
  (the general form of `eps_case`).
* `bachmann` — the Bachmann property below `Φ` for every `n ≥ 1`.
* `fs_veblen_le` — `φ(K, γ)[m] ≤ φ(K, γ[m])` for limit `γ`, `K ≠ 0`.
* `iSup_fs` (in `HardyVeblenCheck.lean`) — the sequences converge: `⨆ n, α[n] = α`.
* `sys` — the system clamped to `0` at `n < 2` is a `FundSys` on `Φ`; `hardy_sys`: its Hardy
  functions equal those of `fs` from input `2` on.

At `n = 0` the Bachmann property fails for this system (`ε₁[0] = ε₀ + 1` against
`ω^(ε₀+1)[0] = ε₀`); see the draft for the `n = 1` failure of domination.
-/

namespace LogicUnity.CrossRepo.HardyVisibility.Veblen

open Ordinal Order
open LogicUnity.TrackA
open LogicUnity.CrossRepo.HardyVisibility.Std (Canon exists_canon canon_mul canon_unique pre ex
  canon_pre_ex pre_ex_eq canon_ne_zero_of_limit canon_le exp_gt gap canon_add isSuccLimit_sub
  opow_dvd natSucc_lt_omega0)

noncomputable section
open Classical

/-! ### The system -/

/-- The previous fixed point below `φ(K, β)` (or `0`). -/
def prev (K β : Ordinal.{0}) : Ordinal.{0} := if β = 0 then 0 else veblen K (Ordinal.pred β)

/-- The term for a non-limit Veblen argument. -/
def tail (K β : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if K = 0 then ω ^ Ordinal.pred β * ((n : Ordinal.{0}) + 1)
  else (veblen (Ordinal.pred K))^[n] (prev K β + 1)

/-- The principal part of one step of the recursion, for the last exponent `c`. -/
def stepAux (α c : Ordinal.{0}) (rec : ∀ β, β < α → ℕ → Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if c = 0 then 0 else
    if h : IsSuccLimit (invVeblen₂ c) ∧ invVeblen₂ c < α then
      veblen (invVeblen₁ c) (rec (invVeblen₂ c) h.2 n)
    else tail (invVeblen₁ c) (invVeblen₂ c) n

/-- One step of the recursion. -/
def step (α : Ordinal.{0}) (rec : ∀ β, β < α → ℕ → Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  pre α + stepAux α (ex α) rec n

/-- The Veblen system of fundamental sequences. -/
def fs : Ordinal.{0} → ℕ → Ordinal.{0} := wellFounded_lt.fix step

/-- The fundamental term of the principal number `φ(K, β)`. -/
def pv (K β : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if IsSuccLimit β then veblen K (fs β n) else tail K β n

/-- The fundamental term of the last term `ω^c`. -/
def prin (c : Ordinal.{0}) (n : ℕ) : Ordinal.{0} := pv (invVeblen₁ c) (invVeblen₂ c) n

theorem nf (c : Ordinal.{0}) : veblen (invVeblen₁ c) (invVeblen₂ c) = ω ^ c ∧ invVeblen₂ c < ω ^ c :=
  ⟨veblen_invVeblen₁_invVeblen₂ c, invVeblen₂_lt c⟩

/-- **Characterization.** -/
theorem fs_canon {α ζ c : Ordinal.{0}} (h : Canon α ζ c) (hc : c ≠ 0) (n : ℕ) :
    fs α n = ζ + prin c n := by
  obtain ⟨hp, he⟩ := pre_ex_eq h
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → Ordinal.{0}) step α) n
  change fs α n = _ at e
  rw [e]
  unfold step
  rw [hp, he]
  unfold stepAux
  rw [if_neg hc]
  unfold prin pv
  have hlt : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) (canon_le h)
  by_cases hl : IsSuccLimit (invVeblen₂ c)
  · rw [dif_pos ⟨hl, hlt⟩, if_pos hl]; rfl
  · rw [dif_neg (fun h => hl h.1), if_neg hl]

/-! ### Normal forms -/

theorem nf_unique {K₁ β₁ K β : Ordinal.{0}} (e : veblen K₁ β₁ = veblen K β)
    (h₁ : β₁ < veblen K₁ β₁) (h : β < veblen K β) : K₁ = K ∧ β₁ = β := by
  have hK : K₁ = K := by
    rw [← invVeblen₁_veblen h₁, ← invVeblen₁_veblen h, e]
  subst hK
  exact ⟨rfl, veblen_injective K₁ e⟩

theorem prin_of_nf {c K β : Ordinal.{0}} (e : ω ^ c = veblen K β) (h : β < veblen K β) (n : ℕ) :
    prin c n = pv K β n := by
  obtain ⟨e1, e2⟩ := nf c
  obtain ⟨rfl, rfl⟩ := nf_unique (e1.trans e) (by rw [e1]; exact e2) h
  rfl

theorem isSuccLimit_opow {c : Ordinal.{0}} (hc : c ≠ 0) : IsSuccLimit (ω ^ c) :=
  isSuccLimit_opow_left isSuccLimit_omega0 hc

theorem opow_veblen {K : Ordinal.{0}} (hK : K ≠ 0) (a : Ordinal.{0}) : ω ^ veblen K a = veblen K a := by
  have := veblen_veblen_of_lt (o₁ := 0) (pos_iff_ne_zero.2 hK) a
  rwa [veblen_zero_apply] at this

theorem veblen_eq_opow (K a : Ordinal.{0}) : ∃ e : Ordinal.{0}, veblen K a = ω ^ e := by
  obtain ⟨e, he⟩ := veblen_mem_range_opow K a
  exact ⟨e, he.symm⟩

/-- `φ(K, a)` is a limit unless it is `φ(0, 0) = 1`. -/
theorem isSuccLimit_veblen {K a : Ordinal.{0}} (h : K ≠ 0 ∨ a ≠ 0) : IsSuccLimit (veblen K a) := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [veblen_zero_apply]
    exact isSuccLimit_opow (h.resolve_left (not_not.2 rfl))
  · rw [← opow_veblen hK]
    exact isSuccLimit_opow veblen_pos.ne'

/-- The region `Φ = φ(ω, 0)`. -/
abbrev Φ : Ordinal.{0} := veblen ω 0

theorem lt_omega_of_lt_Phi {K a : Ordinal.{0}} (h : veblen K a < Φ) : K < ω := by
  by_contra hc
  have h1 : Φ ≤ veblen K a :=
    (veblen_zero_le_veblen_zero.2 (not_lt.1 hc)).trans (veblen_le_veblen_iff_right.2 zero_le)
  exact absurd h (not_lt.2 h1)

theorem pred_add_one_of_lt_omega {K : Ordinal.{0}} (hK : K < ω) (h0 : K ≠ 0) :
    Ordinal.pred K + 1 = K := by
  obtain ⟨k, rfl⟩ := lt_omega0.1 hK
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 from fun h => h0 (by rw [h, Nat.cast_zero]))
  rw [Nat.cast_succ, Ordinal.pred_add_one]

/-- The three shapes of a Veblen argument. -/
theorem arg_cases (β : Ordinal.{0}) : β = 0 ∨ (∃ γ, β = γ + 1) ∨ IsSuccLimit β := by
  rcases zero_or_succ_or_isSuccLimit β with h | ⟨γ, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨γ, by rw [← h, Order.succ_eq_add_one]⟩)
  · exact Or.inr (Or.inr h)

theorem add_one_ne_zero' (γ : Ordinal.{0}) : γ + 1 ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one γ))

theorem not_limit_succ (γ : Ordinal.{0}) : ¬ IsSuccLimit (γ + 1) := fun h =>
  not_isMax γ (IsSuccLimit.isMax (by rwa [← Order.succ_eq_add_one] at h))

/-! ### The principal terms -/

theorem pv_limit {K β : Ordinal.{0}} (h : IsSuccLimit β) (n : ℕ) : pv K β n = veblen K (fs β n) := by
  unfold pv; rw [if_pos h]

theorem pv_zero_succ (d : Ordinal.{0}) (n : ℕ) : pv 0 (d + 1) n = ω ^ d * ((n : Ordinal.{0}) + 1) := by
  unfold pv tail; rw [if_neg (not_limit_succ d), if_pos rfl, Ordinal.pred_add_one]

theorem pv_tail {K β : Ordinal.{0}} (hK : K ≠ 0) (hβ : ¬ IsSuccLimit β) (n : ℕ) :
    pv K β n = (veblen (Ordinal.pred K))^[n] (prev K β + 1) := by
  unfold pv tail; rw [if_neg hβ, if_neg hK]

theorem prev_zero (K : Ordinal.{0}) : prev K 0 = 0 := by unfold prev; rw [if_pos rfl]

theorem prev_succ (K γ : Ordinal.{0}) : prev K (γ + 1) = veblen K γ := by
  unfold prev; rw [if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]

theorem le_iterate_veblen (o : Ordinal.{0}) : ∀ (n : ℕ) (x : Ordinal.{0}), x ≤ (veblen o)^[n] x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact (ih x).trans (right_le_veblen _ _)

theorem iterate_veblen_mono (o x : Ordinal.{0}) (n : ℕ) :
    (veblen o)^[n] x ≤ (veblen o)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact right_le_veblen _ _

theorem pv_pos (K β : Ordinal.{0}) (n : ℕ) : 0 < pv K β n := by
  unfold pv
  split_ifs with hl
  · exact veblen_pos
  · unfold tail
    split_ifs with hK
    · exact mul_pos (opow_pos _ omega0_pos) (lt_of_lt_of_le zero_lt_one le_add_self)
    · exact lt_of_lt_of_le (lt_of_le_of_lt zero_le (lt_add_one _)) (le_iterate_veblen _ _ _)

theorem prin_pos (c : Ordinal.{0}) (n : ℕ) : 0 < prin c n := pv_pos _ _ _

/-- A successor argument: the term passes the previous value (`n ≥ 1`). -/
theorem pv_succ_gt (K γ : Ordinal.{0}) {n : ℕ} (hn : 1 ≤ n) : veblen K γ < pv K (γ + 1) n := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [pv_zero_succ, veblen_zero_apply]
    have h1 : (1 : Ordinal.{0}) < (n : Ordinal.{0}) + 1 := by
      have : ((1 : ℕ) : Ordinal.{0}) < ((n + 1 : ℕ) : Ordinal.{0}) := by exact_mod_cast (by omega)
      simpa using this
    calc ω ^ γ = ω ^ γ * 1 := (mul_one _).symm
      _ < ω ^ γ * ((n : Ordinal.{0}) + 1) := (mul_lt_mul_iff_right₀ (opow_pos γ omega0_pos)).2 h1
  · rw [pv_tail hK (not_limit_succ γ), prev_succ]
    exact lt_of_lt_of_le (lt_add_one _) (le_iterate_veblen _ _ _)

theorem fs_pos {α : Ordinal.{0}} (hl : IsSuccLimit α) (n : ℕ) : 0 < fs α n := by
  obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
  rw [fs_canon hcan (canon_ne_zero_of_limit hcan hl)]
  exact lt_of_lt_of_le (prin_pos c n) le_add_self

/-- For `c` with `ω^c ≠ c`, the normal form is `(0, c)`. -/
theorem nf_of_lt_opow {c : Ordinal.{0}} (h : c < ω ^ c) :
    invVeblen₁ c = 0 ∧ invVeblen₂ c = c :=
  ⟨invVeblen₁_of_lt_opow h, invVeblen₂_of_lt_opow h⟩

theorem prin_succ (d : Ordinal.{0}) (n : ℕ) : prin (d + 1) n = ω ^ d * ((n : Ordinal.{0}) + 1) := by
  have h : d + 1 < ω ^ (d + 1) := by
    rcases (right_le_opow (d + 1) one_lt_omega0).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ isSuccLimit_opow (add_one_ne_zero' d)) (not_limit_succ d)
  unfold prin
  rw [(nf_of_lt_opow h).1, (nf_of_lt_opow h).2, pv_zero_succ]

/-- `(a + ω^c)[n] ≤ a + (ω^c)[n]`. -/
theorem fs_add_le (a : Ordinal.{0}) {c : Ordinal.{0}} (hc : c ≠ 0) (n : ℕ) :
    fs (a + ω ^ c) n ≤ a + prin c n := by
  have hpos : (0 : Ordinal.{0}) < ω ^ c := opow_pos _ omega0_pos
  have hdm := div_add_mod a (ω ^ c)
  have hcan : Canon (a + ω ^ c) (ω ^ c * (a / ω ^ c)) c := by
    refine ⟨?_, dvd_mul_right _ _⟩
    conv_lhs => rw [← hdm]
    rw [add_assoc, add_omega0_opow (mod_lt a hpos.ne')]
  rw [fs_canon hcan hc]
  apply add_le_add_left
  conv_rhs => rw [← hdm]
  exact le_self_add

/-- For a fixed point `c = ω^c`, `fs c n = prin c n`. -/
theorem fs_fixed {c : Ordinal.{0}} (hf : ω ^ c = c) (n : ℕ) : fs c n = prin c n := by
  have hcan : Canon c 0 c := ⟨by rw [zero_add, hf], dvd_zero _⟩
  have hc : c ≠ 0 := by rintro rfl; rw [opow_zero] at hf; exact one_ne_zero hf
  rw [fs_canon hcan hc, zero_add]

theorem prin_le_opow_fs {c : Ordinal.{0}} (hl : IsSuccLimit c) (n : ℕ) : prin c n ≤ ω ^ fs c n := by
  by_cases h : c < ω ^ c
  · unfold prin
    rw [(nf_of_lt_opow h).1, (nf_of_lt_opow h).2, pv_limit hl, veblen_zero_apply]
  · have hf : ω ^ c = c := le_antisymm (not_lt.1 h) (right_le_opow _ one_lt_omega0)
    rw [← fs_fixed hf]
    exact right_le_opow _ one_lt_omega0

/-- **Veblen domination.** `φ(K, γ)[m] ≤ φ(K, γ[m])` for a limit `γ` and `K ≠ 0`. -/
theorem fs_veblen_le {K γ : Ordinal.{0}} (hK : K ≠ 0) (hγ : IsSuccLimit γ) (m : ℕ) :
    fs (veblen K γ) m ≤ veblen K (fs γ m) := by
  have hf := opow_veblen hK γ
  rcases (right_le_veblen K γ).lt_or_eq with h | h
  · rw [fs_fixed hf, prin_of_nf hf h, pv_limit hγ]
  · rw [← h]; exact right_le_veblen _ _

/-! ### Decrease and monotonicity -/

/-- The seeds `t j = φ(K₁, ·)^j (p + 1)` stay below `φ(K₁ + 1, β)`. -/
theorem iterate_lt {K₁ β : Ordinal.{0}} (hβ : ¬ IsSuccLimit β) :
    ∀ j : ℕ, (veblen K₁)^[j] (prev (K₁ + 1) β + 1) < veblen (K₁ + 1) β := by
  have hP : IsSuccLimit (veblen (K₁ + 1) β) := isSuccLimit_veblen (Or.inl (add_one_ne_zero' K₁))
  have hp : prev (K₁ + 1) β < veblen (K₁ + 1) β := by
    rcases arg_cases β with rfl | ⟨γ, rfl⟩ | hl
    · rw [prev_zero]; exact veblen_pos
    · rw [prev_succ]; exact veblen_lt_veblen_iff_right.2 (lt_add_one γ)
    · exact absurd hl hβ
  intro j
  induction j with
  | zero => exact hP.add_one_lt hp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := (veblen_lt_veblen_iff_right (o := K₁)).2 ih
    rwa [veblen_veblen_of_lt (lt_add_one K₁)] at this

/-- The principal term is below its principal number and monotone in `n`. -/
theorem prin_lt_mono {c : Ordinal.{0}} (hc0 : c ≠ 0) (hΦ : ω ^ c < Φ)
    (ih : IsSuccLimit (invVeblen₂ c) →
      (∀ n, fs (invVeblen₂ c) n < invVeblen₂ c) ∧ ∀ n, fs (invVeblen₂ c) n ≤ fs (invVeblen₂ c) (n + 1))
    (n : ℕ) : prin c n < ω ^ c ∧ prin c n ≤ prin c (n + 1) := by
  unfold prin
  obtain ⟨e1, e2⟩ := nf c
  set K := invVeblen₁ c
  set β := invVeblen₂ c
  by_cases hl : IsSuccLimit β
  · rw [pv_limit hl, pv_limit hl, ← e1]
    exact ⟨veblen_lt_veblen_iff_right.2 ((ih hl).1 n),
      veblen_le_veblen_iff_right.2 ((ih hl).2 n)⟩
  by_cases hK : K = 0
  · have hβc : β = c := by
      have := e1; rw [hK, veblen_zero_apply] at this
      exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 this.le)
        ((opow_le_opow_iff_right one_lt_omega0).1 this.ge)
    rcases arg_cases β with h0 | ⟨d, hd⟩ | h
    · exact absurd (hβc ▸ h0) hc0
    · rw [hK, hd, pv_zero_succ, pv_zero_succ, ← hβc, hd, opow_add, opow_one]
      refine ⟨(mul_lt_mul_iff_right₀ (opow_pos d omega0_pos)).2 (natSucc_lt_omega0 n), ?_⟩
      apply mul_le_mul_right
      rw [Nat.cast_succ]
      exact add_le_add_left (by exact_mod_cast Nat.le_succ n) 1
    · exact absurd h hl
  · have hKω : K < ω := lt_omega_of_lt_Phi (e1 ▸ hΦ)
    have hK1 := pred_add_one_of_lt_omega hKω hK
    rw [pv_tail hK hl, pv_tail hK hl]
    refine ⟨?_, iterate_veblen_mono _ _ _⟩
    rw [← e1]
    have := iterate_lt (K₁ := Ordinal.pred K) hl n
    rwa [hK1] at this

theorem lt_mono : ∀ α : Ordinal.{0}, α < Φ → IsSuccLimit α →
    (∀ n, fs α n < α) ∧ ∀ n, fs α n ≤ fs α (n + 1) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : ω ^ c ≤ α := canon_le hcan
    have hβα : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) hcα
    have key := prin_lt_mono hc0 (lt_of_le_of_lt hcα hα)
      (fun hβl => ih _ hβα (hβα.trans hα) hβl)
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [fs_canon hcan hc0, hcan.1]
      exact add_lt_add_right (key n).1 ζ
    · rw [fs_canon hcan hc0, fs_canon hcan hc0]
      exact add_le_add_right (key n).2 ζ

/-! ### Limits above a fixed point -/

theorem eq_zero_of_dvd_lt {a b : Ordinal.{0}} (h : a ∣ b) (hb : b < a) : b = 0 := by
  obtain ⟨q, rfl⟩ := h
  rcases eq_or_ne q 0 with rfl | hq
  · exact mul_zero _
  · exfalso
    have : a * 1 ≤ a * q := mul_le_mul_right (Order.one_le_iff_ne_zero.2 hq) a
    rw [mul_one] at this
    exact absurd hb (not_lt.2 this)

/-- **Above a fixed point.** If `F` is a fixed point of `φ(K, ·)` and the limit `μ > F` is not,
then every term `μ[n]` (`n ≥ 1`) is above `F`. -/
theorem above_fix {K F : Ordinal.{0}} (hF : veblen K F = F) :
    ∀ μ : Ordinal.{0}, IsSuccLimit μ → F < μ → veblen K μ ≠ μ → ∀ n, 1 ≤ n → F < fs μ n := by
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    intro hl hFμ hnf n hn
    obtain ⟨ζ, c, hcan⟩ := exists_canon μ hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    rw [fs_canon hcan hc0]
    rcases lt_trichotomy F ζ with h | rfl | h
    · exact lt_of_lt_of_le h le_self_add
    · exact lt_add_of_pos_right _ (prin_pos c n)
    · have hFo : ω ^ F = F := by
        have := veblen_eq_self_of_le (zero_le : (0 : Ordinal.{0}) ≤ K) hF
        rwa [veblen_zero_apply] at this
      have hζ' : ζ < ω ^ F := by rwa [hFo]
      have hFc : F < c := exp_gt hζ' (by rw [hFo, ← hcan.1]; exact hFμ)
      have hζ0 : ζ = 0 := eq_zero_of_dvd_lt hcan.2
        (h.trans (hFc.trans_le (right_le_opow c one_lt_omega0)))
      subst hζ0
      have hμ : μ = ω ^ c := by rw [hcan.1, zero_add]
      rw [zero_add]
      unfold prin
      obtain ⟨e1, e2⟩ := nf c
      set K' := invVeblen₁ c
      set β' := invVeblen₂ c
      have hK' : K' ≤ K := by
        by_contra hc
        apply hnf
        rw [hμ, ← e1, veblen_veblen_of_lt (not_le.1 hc)]
      have hF' : veblen K' F = F := veblen_eq_self_of_le hK' hF
      have hFβ : F < β' := by
        have : veblen K' F < veblen K' β' := by rw [hF', e1, ← hμ]; exact hFμ
        exact veblen_lt_veblen_iff_right.1 this
      rcases arg_cases β' with h0 | ⟨γ, hγ⟩ | hβl
      · rw [h0] at hFβ; exact absurd hFβ (not_lt.2 zero_le)
      · rw [hγ] at hFβ ⊢
        have hFγ : F ≤ γ := Order.lt_add_one_iff.1 hFβ
        exact lt_of_le_of_lt (hFγ.trans (right_le_veblen K' γ)) (pv_succ_gt K' γ hn)
      · rw [pv_limit hβl]
        have hβμ : β' < μ := by rw [hμ]; exact e2
        have hβnf : veblen K β' ≠ β' := by
          intro hfix
          have := veblen_eq_self_of_le hK' hfix
          rw [e1] at this
          exact absurd e2 (by rw [this]; exact lt_irrefl _)
        exact lt_of_lt_of_le (ih β' hβμ hβl hFβ hβnf n hn) (right_le_veblen _ _)

/-! ### Below a successor fixed point: the tower -/

theorem no_fix_between {K₁ β X : Ordinal.{0}} (hβ : ¬ IsSuccLimit β) (hX : veblen K₁ X = X)
    (h1 : prev (K₁ + 1) β < X) (h2 : X < veblen (K₁ + 1) β) : False := by
  obtain ⟨x, rfl⟩ := (mem_range_veblen (add_one_ne_zero' K₁)).2
    (fun b hb => veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) hX)
  rcases arg_cases β with rfl | ⟨γ, rfl⟩ | hl
  · exact absurd (veblen_lt_veblen_iff_right.1 h2) (not_lt.2 zero_le)
  · rw [prev_succ] at h1
    have a := veblen_lt_veblen_iff_right.1 h1
    have b := Order.lt_add_one_iff.1 (veblen_lt_veblen_iff_right.1 h2)
    exact absurd a (not_lt.2 b)
  · exact hβ hl

/-- **The tower.** Below `P = φ(K₁+1, β)` (`β` not a limit) every limit above the `j`-th seed
`φ(K₁, ·)^j (p + 1)` keeps all its terms (`n ≥ 1`) above that seed. -/
theorem tower {K₁ β : Ordinal.{0}} (hβ : ¬ IsSuccLimit β) {n : ℕ} (hn : 1 ≤ n) :
    ∀ j : ℕ, ∀ μ, IsSuccLimit μ → (veblen K₁)^[j] (prev (K₁ + 1) β + 1) < μ →
      μ < veblen (K₁ + 1) β → (veblen K₁)^[j] (prev (K₁ + 1) β + 1) ≤ fs μ n := by
  have hfixK : ∀ a, veblen K₁ (veblen (K₁ + 1) a) = veblen (K₁ + 1) a :=
    fun a => veblen_veblen_of_lt (lt_add_one K₁) a
  intro j
  induction j with
  | zero =>
    intro μ hl h1 h2
    show prev (K₁ + 1) β + 1 ≤ fs μ n
    apply Order.add_one_le_of_lt
    rcases arg_cases β with rfl | ⟨γ, rfl⟩ | hβl
    · rw [prev_zero]; exact fs_pos hl n
    · rw [prev_succ] at h1 ⊢
      have hp1 : veblen (K₁ + 1) γ < μ := (lt_add_one _).trans h1
      refine above_fix (hfixK γ) μ hl hp1 (fun hfix => ?_) n hn
      exact no_fix_between hβ hfix (by rw [prev_succ]; exact hp1) h2
    · exact absurd hβl hβ
  | succ j ihj =>
    intro μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hl h1 h2
      set t := (veblen K₁)^[j] (prev (K₁ + 1) β + 1) with ht
      rw [Function.iterate_succ_apply'] at h1 ⊢
      rw [← ht] at h1 ⊢
      have hpt : prev (K₁ + 1) β < t :=
        lt_of_lt_of_le (lt_add_one _) (le_iterate_veblen _ _ _)
      obtain ⟨ζ, c, hcan⟩ := exists_canon μ hl.ne_bot
      have hc0 := canon_ne_zero_of_limit hcan hl
      rw [fs_canon hcan hc0]
      by_cases hζ : veblen K₁ t ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      obtain ⟨e, he⟩ := veblen_eq_opow K₁ t
      rw [he] at hζ
      have hec : e < c := exp_gt hζ (by rw [← he, ← hcan.1]; exact h1)
      have hQ : veblen K₁ t < ω ^ c := by
        rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c ≤ μ := canon_le hcan
      have hQP : ω ^ c < veblen (K₁ + 1) β := lt_of_le_of_lt hQμ h2
      unfold prin
      obtain ⟨e1, e2⟩ := nf c
      set K' := invVeblen₁ c
      set β' := invVeblen₂ c
      have hK' : K' ≤ K₁ := by
        by_contra hc
        refine no_fix_between hβ (X := ω ^ c) ?_ ?_ hQP
        · rw [← e1, veblen_veblen_of_lt (not_le.1 hc)]
        · exact hpt.trans (lt_of_le_of_lt (right_le_veblen K₁ t) hQ)
      rcases hK'.lt_or_eq with hlt | heq
      · have hfix : veblen K' (veblen K₁ t) = veblen K₁ t := veblen_veblen_of_lt hlt t
        have htβ : veblen K₁ t < β' :=
          veblen_lt_veblen_iff_right.1 (hfix.trans_lt (hQ.trans_eq e1.symm))
        rcases arg_cases β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at htβ; exact absurd htβ (not_lt.2 zero_le)
        · have htγ : veblen K₁ t ≤ γ := Order.lt_add_one_iff.1 (hγ ▸ htβ)
          rw [hγ]
          exact (htγ.trans (right_le_veblen K' γ)).trans (pv_succ_gt K' γ hn).le
        · rw [pv_limit hβl]
          have hβμ : β' < μ := lt_of_lt_of_le e2 hQμ
          have := ihμ β' hβμ hβl (by rw [Function.iterate_succ_apply', ← ht]; exact htβ)
            (hβμ.trans h2)
          rw [Function.iterate_succ_apply', ← ht] at this
          exact this.trans (right_le_veblen _ _)
      · have f1' : veblen K₁ β' = ω ^ c := by rw [← heq]; exact e1
        have htβ : t < β' := veblen_lt_veblen_iff_right.1 (hQ.trans_eq f1'.symm)
        rcases arg_cases β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at htβ; exact absurd htβ (not_lt.2 zero_le)
        · have htγ : t ≤ γ := Order.lt_add_one_iff.1 (hγ ▸ htβ)
          rw [hγ, heq]
          exact (veblen_le_veblen_iff_right.2 htγ).trans (pv_succ_gt K₁ γ hn).le
        · rw [pv_limit hβl, heq]
          have hβP : β' < veblen (K₁ + 1) β := lt_of_lt_of_le e2 (hQμ.trans h2.le)
          exact veblen_le_veblen_iff_right.2 (ihj β' hβl htβ hβP)

/-! ### The Bachmann property -/

theorem bach_core {c : Ordinal.{0}} (hc0 : c ≠ 0) (hΦ : ω ^ c < Φ) {n : ℕ} (hn : 1 ≤ n)
    (ihβ : IsSuccLimit (invVeblen₂ c) → ∀ β, fs (invVeblen₂ c) n < β → β < invVeblen₂ c →
      IsSuccLimit β → fs (invVeblen₂ c) n ≤ fs β n) :
    ∀ μ, IsSuccLimit μ → prin c n < μ → μ < ω ^ c → prin c n ≤ fs μ n := by
  unfold prin
  obtain ⟨e1, e2⟩ := nf c
  set K := invVeblen₁ c
  set β₀ := invVeblen₂ c
  by_cases hl : IsSuccLimit β₀
  · rw [pv_limit hl]
    set L := veblen K (fs β₀ n) with hL
    intro μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hμl h1 h2
      obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
      have hc0' := canon_ne_zero_of_limit hcan hμl
      rw [fs_canon hcan hc0']
      by_cases hζ : L ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      obtain ⟨e, he⟩ := veblen_eq_opow K (fs β₀ n)
      rw [← hL] at he
      rw [he] at hζ
      have hec : e < c' := exp_gt hζ (by rw [← he, ← hcan.1]; exact h1)
      have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c' ≤ μ := canon_le hcan
      have hQP : ω ^ c' < ω ^ c := lt_of_le_of_lt hQμ h2
      unfold prin
      obtain ⟨f1, f2⟩ := nf c'
      set K' := invVeblen₁ c'
      set β' := invVeblen₂ c'
      rcases lt_trichotomy K' K with hlt | heq | hgt
      · have hfix : veblen K' L = L := veblen_veblen_of_lt hlt _
        have hLβ : L < β' := veblen_lt_veblen_iff_right.1 (hfix.trans_lt (hQ.trans_eq f1.symm))
        rcases arg_cases β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hLβ; exact absurd hLβ (not_lt.2 zero_le)
        · have hLγ : L ≤ γ := Order.lt_add_one_iff.1 (hγ ▸ hLβ)
          rw [hγ]
          exact (hLγ.trans (right_le_veblen K' γ)).trans (pv_succ_gt K' γ hn).le
        · rw [pv_limit hβl]
          have hβμ : β' < μ := lt_of_lt_of_le f2 hQμ
          exact (ihμ β' hβμ hβl hLβ (hβμ.trans h2)).trans (right_le_veblen _ _)
      · have f1' : veblen K β' = ω ^ c' := by rw [← heq]; exact f1
        have hlow : fs β₀ n < β' := veblen_lt_veblen_iff_right.1 (hQ.trans_eq f1'.symm)
        have hup : β' < β₀ := veblen_lt_veblen_iff_right.1 (f1'.trans_lt (hQP.trans_eq e1.symm))
        rcases arg_cases β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hlow; exact absurd hlow (not_lt.2 zero_le)
        · have hlγ : fs β₀ n ≤ γ := Order.lt_add_one_iff.1 (hγ ▸ hlow)
          rw [hγ, heq]
          exact (veblen_le_veblen_iff_right.2 hlγ).trans (pv_succ_gt K γ hn).le
        · rw [pv_limit hβl, heq]
          exact veblen_le_veblen_iff_right.2 (ihβ hl β' hlow hup hβl)
      · exfalso
        have hfix : veblen K (ω ^ c') = ω ^ c' := by rw [← f1]; exact veblen_veblen_of_lt hgt _
        have hQβ : ω ^ c' < β₀ := by
          have : veblen K (ω ^ c') < veblen K β₀ := by rw [hfix, e1]; exact hQP
          exact veblen_lt_veblen_iff_right.1 this
        have hlowQ : fs β₀ n < ω ^ c' := by
          have : veblen K (fs β₀ n) < veblen K (ω ^ c') := by rw [hfix]; exact hQ
          exact veblen_lt_veblen_iff_right.1 this
        have hβnf : veblen K β₀ ≠ β₀ := by rw [e1]; exact ne_of_gt e2
        have := above_fix hfix β₀ hl hQβ hβnf n hn
        exact absurd hlowQ (not_lt.2 this.le)
  by_cases hK : K = 0
  · have hβc : β₀ = c := by
      have := e1; rw [hK, veblen_zero_apply] at this
      exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 this.le)
        ((opow_le_opow_iff_right one_lt_omega0).1 this.ge)
    rcases arg_cases β₀ with h0 | ⟨d, hd⟩ | h
    · exact absurd (hβc ▸ h0) hc0
    · rw [hK, hd, pv_zero_succ]
      have hcd : c = d + 1 := hβc ▸ hd
      intro μ hμl h1 h2
      obtain ⟨ζ'', c'', hcan''⟩ := exists_canon μ hμl.ne_bot
      have hc''0 := canon_ne_zero_of_limit hcan'' hμl
      rw [fs_canon hcan'' hc''0]
      refine le_trans ?_ le_self_add
      have hc''c : c'' < c := by
        have : ω ^ c'' < ω ^ c := lt_of_le_of_lt (canon_le hcan'') h2
        exact (opow_lt_opow_iff_right one_lt_omega0).1 this
      rw [hcd] at hc''c
      have hdd : c'' ≤ d := Order.lt_add_one_iff.1 hc''c
      rcases hdd.lt_or_eq with hlt | rfl
      · by_contra hcon
        rw [not_le] at hcon
        have hM : ω ^ (c'' + 1) ∣ ω ^ d * ((n : Ordinal.{0}) + 1) :=
          dvd_mul_of_dvd_left (opow_dvd (Order.add_one_le_of_lt hlt)) _
        have := gap hM hcon
        rw [← hcan''.1] at this
        exact absurd h1 (not_lt.2 this.le)
      · obtain ⟨q, hq, hμq⟩ := canon_mul hcan''
        rw [hq]
        have : ω ^ c'' * ((n : Ordinal.{0}) + 1) < ω ^ c'' * (q + 1) := by rw [← hμq]; exact h1
        have hlt := lt_of_mul_lt_mul_left' this
        exact mul_le_mul_right (Order.lt_add_one_iff.1 hlt) _
    · exact absurd h hl
  · have hKω : K < ω := lt_omega_of_lt_Phi (e1 ▸ hΦ)
    have hK1 := pred_add_one_of_lt_omega hKω hK
    rw [pv_tail hK hl]
    intro μ hμl h1 h2
    have := tower (K₁ := Ordinal.pred K) hl hn n μ hμl
    rw [hK1] at this
    exact this h1 (by rw [e1]; exact h2)

/-- **The Bachmann property below `φ(ω, 0)`, for `n ≥ 1`.** -/
theorem bachmann : ∀ α : Ordinal.{0}, α < Φ → IsSuccLimit α → ∀ n, 1 ≤ n →
    ∀ β, fs α n < β → β < α → IsSuccLimit β → fs α n ≤ fs β n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl n hn β h1 h2 hβ
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : ω ^ c ≤ α := canon_le hcan
    rw [fs_canon hcan hc0] at h1 ⊢
    have hζβ : ζ ≤ β := le_self_add.trans h1.le
    set β' := β - ζ
    have eβ : ζ + β' = β := Ordinal.add_sub_cancel_of_le hζβ
    have hγβ : prin c n < β' := by rw [← eβ] at h1; exact (add_lt_add_iff_left ζ).1 h1
    have hβc : β' < ω ^ c := by
      rw [← eβ, hcan.1] at h2; exact (add_lt_add_iff_left ζ).1 h2
    have hβl : IsSuccLimit β' :=
      isSuccLimit_sub hβ hζβ (fun h => by rw [h] at h1; exact absurd h1 (not_lt.2 le_self_add))
    obtain ⟨ζ'', c'', hcan''⟩ := exists_canon β' hβl.ne_bot
    have hc''0 := canon_ne_zero_of_limit hcan'' hβl
    have hcanβ := canon_add hcan hβc hcan''
    rw [eβ] at hcanβ
    rw [fs_canon hcanβ hc''0, add_assoc, ← fs_canon hcan'' hc''0]
    have hβ₀α : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) hcα
    exact add_le_add_right (bach_core hc0 (lt_of_le_of_lt hcα hα) hn
      (fun hβ₀ => ih _ hβ₀α (hβ₀α.trans hα) hβ₀ n hn) β' hβl hγβ hβc) ζ

/-! ### The clamped system -/

/-- The system clamped to `0` at `n < 2` (the Bachmann property and domination are only
claimed from `n = 2` on; the Hardy functions agree from input `2` on). -/
def fsC (α : Ordinal.{0}) (n : ℕ) : Ordinal.{0} := if n < 2 then 0 else fs α n

theorem fsC_of_ge {α : Ordinal.{0}} {n : ℕ} (h : 2 ≤ n) : fsC α n = fs α n := by
  unfold fsC; rw [if_neg (by omega)]

/-- **The Veblen system (clamped) is a Bachmann system on `φ(ω, 0)`.** -/
def sys : FundSys where
  fs := fsC
  B := Φ
  lt := fun l hl hll n => by
    unfold fsC
    split_ifs
    · exact hll.bot_lt
    · exact (lt_mono l hl hll).1 n
  mono := fun l hl hll n => by
    unfold fsC
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le
    · omega
    · exact (lt_mono l hl hll).2 n
  bach := fun l hl hll n β h1 h2 hβ => by
    unfold fsC at h1 ⊢
    split_ifs with h
    · exact zero_le
    · rw [if_neg h] at h1
      exact bachmann l hl hll n (by omega) β h1 h2 hβ

theorem hardy_limit' (f : Ordinal.{0} → ℕ → Ordinal.{0}) {l : Ordinal.{0}} (hl : IsSuccLimit l)
    (n : ℕ) : hardy f l n = if h : f l n < l then hardy f (f l n) n else 0 := by
  unfold hardy; rw [limitRecOn_limit _ _ _ _ hl]

/-- Hardy functions agree from input `N` on when the systems agree from `N` on. -/
theorem hardy_congr {f g : Ordinal.{0} → ℕ → Ordinal.{0}} {N : ℕ}
    (h : ∀ α n, N ≤ n → f α n = g α n) : ∀ α m, N ≤ m → hardy f α m = hardy g α m := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => intro m _; rw [hardy_zero, hardy_zero]
  | add_one β ih => intro m hm; rw [hardy_succ, hardy_succ]; exact ih (m + 1) (by omega)
  | limit l hl ih =>
    intro m hm
    rw [hardy_limit' f hl, hardy_limit' g hl, h l m hm]
    split_ifs with hlt
    · exact ih _ hlt m hm
    · rfl

theorem hardy_sys {α : Ordinal.{0}} {m : ℕ} (hm : 2 ≤ m) : hardy sys.fs α m = hardy fs α m :=
  hardy_congr (fun _ _ hn => fsC_of_ge hn) α m hm

end

end LogicUnity.CrossRepo.HardyVisibility.Veblen
