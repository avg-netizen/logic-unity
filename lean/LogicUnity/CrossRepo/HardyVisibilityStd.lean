import LogicUnity.CrossRepo.HardyVisibilityValid

/-! # Hardy visibility below `ε₁`: the standard system and its domination by `E3`

The standard (Wainer-style) fundamental sequences, read off the last Cantor term:
for a limit `α = ζ + ω^c` with `ω^c ∣ ζ` (`Canon`),
`α[n] = ζ + (ω^c)[n]` where
* `(ω^(d+1))[n] = ω^d·(n+1)`,
* `(ω^c)[n] = ω^(c[n])` for a limit `c` with `c < ω^c`,
* `ε₀[n] = ω↑↑(n+1)` (`T (n+1)`; the only fixed point `c = ω^c` below `ε₁`).

* `stdSys` — this system is a `FundSys` with region `ε₁` (Bachmann property proved).
* `dom_std` — on every limit term with value `< ε₁`, `fs (t3 x) m ≤ t3 (E3 m x)` (`m > 0`).
* `hardy_visibility_eps1` — for every whole-pattern `x` with `t3 x < ε₁`:
  `Computes (pat3 x) m v → H_(t3 x)(m) ≤ v`, and `2^(H_(t3 x)(m)) ≤ F(m + |pat3 x|)`
  for every leveled table system.
-/

namespace LogicUnity.CrossRepo.HardyVisibility.Std

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.U3

noncomputable section
open Classical

/-! ### The last Cantor term -/

/-- `α = ζ + ω^c` with `ω^c ∣ ζ`: `ω^c` is the last term of the Cantor normal form. -/
def Canon (α ζ c : Ordinal.{0}) : Prop := α = ζ + ω ^ c ∧ ω ^ c ∣ ζ

theorem opow_dvd {d c : Ordinal.{0}} (h : d ≤ c) : ω ^ d ∣ ω ^ c := opow_dvd_opow ω h

theorem exists_canon : ∀ α : Ordinal.{0}, α ≠ 0 → ∃ ζ c, Canon α ζ c := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    set e := log ω α
    have hpos : (0 : Ordinal.{0}) < ω ^ e := opow_pos _ omega0_pos
    have hle : ω ^ e ≤ α := opow_log_le_self ω hα
    have hq : α / ω ^ e < ω := div_opow_log_lt α one_lt_omega0
    have hdm := div_add_mod α (ω ^ e)
    by_cases hr : α % ω ^ e = 0
    · rw [hr, add_zero] at hdm
      obtain ⟨q, hq'⟩ := lt_omega0.1 hq
      have hq0 : q ≠ 0 := by
        rintro rfl
        rw [hq', Nat.cast_zero, mul_zero] at hdm
        exact hα hdm.symm
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      refine ⟨ω ^ e * q', e, ?_, dvd_mul_right _ _⟩
      rw [← hdm, hq', Nat.cast_succ, mul_add_one]
    · have hrlt : α % ω ^ e < ω ^ e := mod_lt α hpos.ne'
      obtain ⟨ζr, cr, er, dr⟩ := ih _ (hrlt.trans_le hle) hr
      have hcr : cr < e := by
        have : ω ^ cr < ω ^ e := lt_of_le_of_lt (er ▸ le_add_self) hrlt
        exact (opow_lt_opow_iff_right one_lt_omega0).1 this
      refine ⟨ω ^ e * (α / ω ^ e) + ζr, cr, ?_, ?_⟩
      · rw [add_assoc, ← er, hdm]
      · exact (dvd_add_iff (dvd_mul_of_dvd_left (opow_dvd hcr.le) _)).2 dr

theorem canon_mul {α ζ c : Ordinal.{0}} (h : Canon α ζ c) : ∃ q, ζ = ω ^ c * q ∧ α = ω ^ c * (q + 1) := by
  obtain ⟨q, hq⟩ := h.2
  exact ⟨q, hq, by rw [h.1, hq, mul_add_one]⟩

theorem not_omega0_dvd_succ (q : Ordinal.{0}) : ¬ ω ∣ q + 1 := by
  intro h
  have := isSuccPrelimit_iff_omega0_dvd.2 h
  rw [← Order.succ_eq_add_one] at this
  exact not_isMax q this.isMax

theorem canon_unique {α ζ c ζ' c' : Ordinal.{0}} (h : Canon α ζ c) (h' : Canon α ζ' c') :
    ζ = ζ' ∧ c = c' := by
  have key : ∀ {ζ c ζ' c' : Ordinal.{0}}, Canon α ζ c → Canon α ζ' c' → ¬ c < c' := by
    intro ζ c ζ' c' h h' hlt
    obtain ⟨q, _, hα⟩ := canon_mul h
    obtain ⟨q', _, hα'⟩ := canon_mul h'
    have hd : ω ^ (c + 1) ∣ α := by
      rw [hα']; exact dvd_mul_of_dvd_left (opow_dvd (Order.add_one_le_of_lt hlt)) _
    obtain ⟨s, hs⟩ := hd
    rw [hα, opow_add, opow_one, mul_assoc] at hs
    have := mul_left_cancel₀ (opow_pos c omega0_pos).ne' hs
    exact not_omega0_dvd_succ q ⟨s, this⟩
  have hc : c = c' := le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))
  subst hc
  obtain ⟨q, hq, hα⟩ := canon_mul h
  obtain ⟨q', hq', hα'⟩ := canon_mul h'
  have := mul_left_cancel₀ (opow_pos c omega0_pos).ne' (hα.symm.trans hα')
  have hqq : q = q' := Order.succ_injective (by simpa [Order.succ_eq_add_one] using this)
  exact ⟨by rw [hq, hq', hqq], rfl⟩

/-- The canonical pair `(ζ, c)` of `α ≠ 0`. -/
def pre (α : Ordinal.{0}) : Ordinal.{0} :=
  if h : α = 0 then 0 else Classical.choose (exists_canon α h)

def ex (α : Ordinal.{0}) : Ordinal.{0} :=
  if h : α = 0 then 0 else Classical.choose (Classical.choose_spec (exists_canon α h))

theorem canon_pre_ex {α : Ordinal.{0}} (h : α ≠ 0) : Canon α (pre α) (ex α) := by
  unfold pre ex; rw [dif_neg h, dif_neg h]
  exact Classical.choose_spec (Classical.choose_spec (exists_canon α h))

theorem pre_ex_eq {α ζ c : Ordinal.{0}} (h : Canon α ζ c) : pre α = ζ ∧ ex α = c := by
  have hα : α ≠ 0 := by rw [h.1]; exact (add_pos_of_nonneg_of_pos zero_le (opow_pos c omega0_pos)).ne'
  exact canon_unique (canon_pre_ex hα) h

/-! ### The system -/

/-- `ω↑↑n`. -/
def T (n : ℕ) : Ordinal.{0} := (fun a => ω ^ a)^[n] 0

theorem T_succ (n : ℕ) : T (n + 1) = ω ^ T n := by
  unfold T; rw [Function.iterate_succ_apply']

theorem T_lt_eps0 (n : ℕ) : T n < ε₀ := iterate_omega0_opow_lt_epsilon_zero n

theorem T_mono : Monotone T := monotone_nat_of_le_succ fun n => by
  rw [T_succ]; exact right_le_opow _ one_lt_omega0

/-- The standard fundamental sequences (meaningful below `ε₁`). -/
def fs : Ordinal.{0} → ℕ → Ordinal.{0} :=
  wellFounded_lt.fix fun α rec n =>
    pre α + (if ex α = 0 then 0 else if IsSuccLimit (ex α) then
      (if ω ^ ex α = ex α then T (n + 1) else if h : ex α < α then ω ^ rec (ex α) h n else 0)
      else ω ^ Ordinal.pred (ex α) * ((n : Ordinal.{0}) + 1))

/-- The fundamental sequence of the last term `ω^c`. -/
def prin (c : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if IsSuccLimit c then (if ω ^ c = c then T (n + 1) else ω ^ fs c n)
  else ω ^ Ordinal.pred c * ((n : Ordinal.{0}) + 1)

theorem c_lt_of_canon {α ζ c : Ordinal.{0}} (h : Canon α ζ c) (hc : ω ^ c ≠ c) : c < α := by
  have h1 : ω ^ c ≤ α := by rw [h.1]; exact le_add_self
  exact lt_of_lt_of_le (lt_of_le_of_ne (right_le_opow c one_lt_omega0) (Ne.symm hc)) h1

/-- **Characterization.** -/
theorem fs_canon {α ζ c : Ordinal.{0}} (h : Canon α ζ c) (hc : c ≠ 0) (n : ℕ) :
    fs α n = ζ + prin c n := by
  obtain ⟨hp, he⟩ := pre_ex_eq h
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → Ordinal.{0}) (fun α rec n =>
      pre α + (if ex α = 0 then 0 else if IsSuccLimit (ex α) then
        (if ω ^ ex α = ex α then T (n + 1) else if h : ex α < α then ω ^ rec (ex α) h n else 0)
        else ω ^ Ordinal.pred (ex α) * ((n : Ordinal.{0}) + 1))) α) n
  change fs α n = _ at e
  rw [e, hp, he, if_neg hc]
  unfold prin
  by_cases hl : IsSuccLimit c
  · rw [if_pos hl, if_pos hl]
    by_cases hf : ω ^ c = c
    · rw [if_pos hf, if_pos hf]
    · rw [if_neg hf, if_neg hf, dif_pos (c_lt_of_canon h hf)]; rfl
  · rw [if_neg hl, if_neg hl]

theorem canon_ne_zero_of_limit {α ζ c : Ordinal.{0}} (h : Canon α ζ c) (hl : IsSuccLimit α) :
    c ≠ 0 := by
  rintro rfl
  rw [h.1, opow_zero] at hl
  exact not_isMax ζ (IsSuccLimit.isMax (by rwa [Order.succ_eq_add_one]))

/-! ### Facts about the region `α < ε₁` -/

/-- `ε₁`, the region of the concrete system. -/
abbrev eps1 : Ordinal.{0} := ε_ 1

theorem fixed_eq_eps0 {c : Ordinal.{0}} (hf : ω ^ c = c) (hc : c < eps1) : c = ε₀ := by
  have h0 : ε₀ ≤ c := epsilon_zero_le_of_omega0_opow_le hf.le
  rcases h0.lt_or_eq with h | h
  · exfalso
    have e : eps1 = nfp (fun a => ω ^ a) (succ ε₀) := by
      have h1 : (1 : Ordinal.{0}) = succ 0 := by rw [Order.succ_eq_add_one, zero_add]
      rw [eps1, h1]; exact epsilon_succ_eq_nfp 0
    have : eps1 ≤ c := by
      rw [e]
      exact nfp_le_fp (fun a b hab => opow_le_opow_right omega0_pos hab) (Order.succ_le_of_lt h) hf.le
    exact absurd hc (not_lt.2 this)
  · exact h.symm

theorem eps0_lt_eps1 : (ε₀ : Ordinal.{0}) < eps1 :=
  veblen_lt_veblen_iff_right.2 zero_lt_one

theorem canon_eps0 : Canon ε₀ 0 ε₀ := ⟨by rw [zero_add, omega0_opow_epsilon], dvd_zero _⟩

theorem isSuccLimit_eps0 : IsSuccLimit (ε₀ : Ordinal.{0}) := by
  have := isSuccLimit_opow_left (a := ω) isSuccLimit_omega0 (b := ε₀)
    (pos_iff_ne_zero.1 (epsilon_pos 0))
  rwa [omega0_opow_epsilon] at this

theorem prin_eps0 (n : ℕ) : prin ε₀ n = T (n + 1) := by
  unfold prin; rw [if_pos isSuccLimit_eps0, if_pos (omega0_opow_epsilon 0)]

theorem fs_eps0 (n : ℕ) : fs ε₀ n = T (n + 1) := by
  rw [fs_canon canon_eps0 (epsilon_pos 0).ne' n, prin_eps0, zero_add]

/-- The three shapes of a nonzero last exponent. -/
theorem prin_cases {c : Ordinal.{0}} (hc : c ≠ 0) (n : ℕ) :
    (∃ d, c = d + 1 ∧ prin c n = ω ^ d * ((n : Ordinal.{0}) + 1)) ∨
    (IsSuccLimit c ∧ ω ^ c = c ∧ prin c n = T (n + 1)) ∨
    (IsSuccLimit c ∧ ω ^ c ≠ c ∧ prin c n = ω ^ fs c n) := by
  rcases zero_or_succ_or_isSuccLimit c with h0 | ⟨d, hd⟩ | hl
  · exact absurd h0 hc
  · subst hd
    refine Or.inl ⟨d, Order.succ_eq_add_one d, ?_⟩
    unfold prin
    rw [if_neg (fun h => not_isMax d (IsSuccLimit.isMax h)), Order.succ_eq_add_one, Ordinal.pred_add_one]
  · by_cases hf : ω ^ c = c
    · exact Or.inr (Or.inl ⟨hl, hf, by unfold prin; rw [if_pos hl, if_pos hf]⟩)
    · exact Or.inr (Or.inr ⟨hl, hf, by unfold prin; rw [if_pos hl, if_neg hf]⟩)

theorem canon_le {α ζ c : Ordinal.{0}} (h : Canon α ζ c) : ω ^ c ≤ α := by
  rw [h.1]; exact le_add_self

theorem natSucc_lt_omega0 (n : ℕ) : (n : Ordinal.{0}) + 1 < ω := by
  have := natCast_lt_omega0 (n + 1); rwa [Nat.cast_succ] at this

/-- `fs` decreases on limits and is monotone in `n`, below `ε₁`. -/
theorem lt_mono : ∀ α : Ordinal.{0}, α < eps1 → IsSuccLimit α →
    (∀ n, fs α n < α) ∧ ∀ n, fs α n ≤ fs α (n + 1) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : c ≤ α := (right_le_opow c one_lt_omega0).trans (canon_le hcan)
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [fs_canon hcan hc0]
      conv_rhs => rw [hcan.1]
      apply add_lt_add_right
      rcases prin_cases hc0 n with ⟨d, rfl, e⟩ | ⟨_, hf, e⟩ | ⟨hcl, hf, e⟩
      · rw [e, opow_add, opow_one]
        exact (mul_lt_mul_iff_right₀ (opow_pos d omega0_pos)).2 (natSucc_lt_omega0 n)
      · rw [e, hf, fixed_eq_eps0 hf (hcα.trans_lt hα)]
        exact T_lt_eps0 _
      · rw [e]
        have hlt := c_lt_of_canon hcan hf
        exact (opow_lt_opow_iff_right one_lt_omega0).2 ((ih c hlt (hlt.trans hα) hcl).1 n)
    · rw [fs_canon hcan hc0, fs_canon hcan hc0]
      apply add_le_add_right
      rcases prin_cases hc0 n with ⟨d, rfl, e⟩ | ⟨hcl, hf, e⟩ | ⟨hcl, hf, e⟩
      · rcases prin_cases hc0 (n + 1) with ⟨d', hd', e'⟩ | ⟨hcl', _, _⟩ | ⟨hcl', _, _⟩
        · have : d' = d := (Order.succ_injective (by simpa [Order.succ_eq_add_one] using hd'.symm))
          subst this
          rw [e, e']
          apply mul_le_mul_right
          rw [Nat.cast_succ]
          exact add_le_add_left (by exact_mod_cast Nat.le_succ n) 1
        · exact absurd hcl' (fun h => not_isMax d (IsSuccLimit.isMax (by rwa [← Order.succ_eq_add_one] at h)))
        · exact absurd hcl' (fun h => not_isMax d (IsSuccLimit.isMax (by rwa [← Order.succ_eq_add_one] at h)))
      · have e' : prin c (n + 1) = T (n + 1 + 1) := by
          unfold prin; rw [if_pos hcl, if_pos hf]
        rw [e, e']; exact T_mono (Nat.le_succ _)
      · have e' : prin c (n + 1) = ω ^ fs c (n + 1) := by
          unfold prin; rw [if_pos hcl, if_neg hf]
        rw [e, e']
        have hlt := c_lt_of_canon hcan hf
        exact opow_le_opow_right omega0_pos ((ih c hlt (hlt.trans hα) hcl).2 n)

/-! ### Three ordinal lemmas about last terms -/

/-- If `ζ < ω^e < ζ + ω^c` then `e < c`. -/
theorem exp_gt {ζ e c : Ordinal.{0}} (hζ : ζ < ω ^ e) (h : ω ^ e < ζ + ω ^ c) : e < c := by
  by_contra hc
  have h1 : ω ^ c ≤ ω ^ e := opow_le_opow_right omega0_pos (not_lt.1 hc)
  have h2 : ζ + ω ^ c ≤ ζ + ω ^ e := (add_le_add_iff_left ζ).2 h1
  rw [add_omega0_opow hζ] at h2
  exact absurd h (not_lt.2 h2)

/-- A multiple of `ω^(c+1)` cannot be passed by adding `ω^c`. -/
theorem gap {M ζ c : Ordinal.{0}} (hM : ω ^ (c + 1) ∣ M) (hζ : ζ < M) : ζ + ω ^ c < M := by
  obtain ⟨r, rfl⟩ := hM
  set e := c + 1
  have he : (0 : Ordinal.{0}) < ω ^ e := opow_pos _ omega0_pos
  have hdm := div_add_mod ζ (ω ^ e)
  have hq : ζ / ω ^ e < r := by
    have : ω ^ e * (ζ / ω ^ e) < ω ^ e * r := lt_of_le_of_lt (mul_div_le ζ _) hζ
    exact lt_of_mul_lt_mul_left' this
  have hρ : ζ % ω ^ e < ω ^ e := mod_lt ζ he.ne'
  have hc : ω ^ c < ω ^ e := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one c)
  have hs : ζ % ω ^ e + ω ^ c < ω ^ e := isPrincipal_add_omega0_opow e hρ hc
  calc ζ + ω ^ c = ω ^ e * (ζ / ω ^ e) + (ζ % ω ^ e + ω ^ c) := by
        conv_lhs => rw [← hdm]
        rw [add_assoc]
    _ < ω ^ e * (ζ / ω ^ e) + ω ^ e := (add_lt_add_iff_left _).2 hs
    _ = ω ^ e * (ζ / ω ^ e + 1) := (mul_add_one _ _).symm
    _ ≤ ω ^ e * r := mul_le_mul_left' (Order.add_one_le_of_lt hq) _

theorem canon_add {α ζ c β' ζ'' c'' : Ordinal.{0}} (h : Canon α ζ c) (hβ : β' < ω ^ c)
    (h'' : Canon β' ζ'' c'') : Canon (ζ + β') (ζ + ζ'') c'' := by
  have hc : c'' ≤ c := by
    have : ω ^ c'' < ω ^ c := lt_of_le_of_lt (canon_le h'') hβ
    exact ((opow_lt_opow_iff_right one_lt_omega0).1 this).le
  refine ⟨by rw [h''.1, add_assoc], ?_⟩
  exact (dvd_add_iff ((opow_dvd hc).trans h.2)).2 h''.2

/-- `(a + ω^c)[n] ≤ a + (ω^c)[n]`: dropping the absorbed part of `a` only lowers. -/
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

theorem isSuccLimit_sub {ζ β : Ordinal.{0}} (hβ : IsSuccLimit β) (hle : ζ ≤ β) (hne : ζ ≠ β) :
    IsSuccLimit (β - ζ) := by
  have e := Ordinal.add_sub_cancel_of_le hle
  rcases zero_or_succ_or_isSuccLimit (β - ζ) with h0 | ⟨δ, hδ⟩ | hl
  · rw [h0, add_zero] at e; exact absurd e hne
  · exfalso
    rw [← hδ, Order.succ_eq_add_one, ← add_assoc] at e
    rw [← e] at hβ
    exact not_isMax (ζ + δ) (IsSuccLimit.isMax (by rwa [← Order.succ_eq_add_one] at hβ))
  · exact hl

/-! ### The Bachmann property below `ε₁` -/

/-- `ε₀[n] = ω↑↑(n+1)` is passed by every limit between it and `ε₀`. -/
theorem eps_case : ∀ n : ℕ, ∀ β, β < ε₀ → IsSuccLimit β → T (n + 1) < β → T (n + 1) ≤ fs β n := by
  intro n
  induction n with
  | zero =>
    intro β _ hl _
    obtain ⟨ζ, c, hcan⟩ := exists_canon β hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    rw [fs_canon hcan hc0]
    have hT : T 1 = 1 := by simp [T]
    rw [hT]
    refine le_trans ?_ le_add_self
    rcases prin_cases hc0 0 with ⟨d, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
    · simpa using Order.one_le_iff_ne_zero.2 (opow_pos d omega0_pos).ne'
    · exact Order.one_le_iff_ne_zero.2 (T_lt_eps0 1 |> fun _ => by
        rw [T_succ]; exact (opow_pos _ omega0_pos).ne')
    · exact Order.one_le_iff_ne_zero.2 (opow_pos _ omega0_pos).ne'
  | succ k ihk =>
    intro β hβ hl hTβ
    obtain ⟨ζ, c, hcan⟩ := exists_canon β hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    rw [fs_canon hcan hc0]
    by_cases hζ : T (k + 1 + 1) ≤ ζ
    · exact hζ.trans le_self_add
    refine le_trans ?_ le_add_self
    rw [not_le, T_succ] at hζ
    have hTc : T (k + 1) < c := exp_gt hζ (by rw [← T_succ, ← hcan.1]; exact hTβ)
    have hcβ : c ≤ β := (right_le_opow c one_lt_omega0).trans (canon_le hcan)
    rw [T_succ]
    rcases prin_cases hc0 (k + 1) with ⟨d, rfl, e⟩ | ⟨_, hf, _⟩ | ⟨hcl, hf, e⟩
    · rw [e]
      have hd : T (k + 1) ≤ d := Order.lt_add_one_iff.1 hTc
      exact (opow_le_opow_right omega0_pos hd).trans (le_mul_left _ (by
        rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_pos _))
    · exact absurd (epsilon_zero_le_of_omega0_opow_le hf.le) (not_le.2 (hcβ.trans_lt hβ))
    · rw [e]
      apply opow_le_opow_right omega0_pos
      have hcε : c < ε₀ := hcβ.trans_lt hβ
      have hc1 : c < eps1 := hcε.trans eps0_lt_eps1
      exact (ihk c hcε hcl hTc).trans ((lt_mono c hc1 hcl).2 k)

/-- Every limit strictly between `ε₀` and `ε₁` has all its fundamental terms above `ε₀`. -/
theorem above_eps0 : ∀ c : Ordinal.{0}, ε₀ < c → c < eps1 → IsSuccLimit c → ∀ n, ε₀ ≤ fs c n := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc hc1 hl n
    obtain ⟨ζ, e, hcan⟩ := exists_canon c hl.ne_bot
    have he0 := canon_ne_zero_of_limit hcan hl
    rw [fs_canon hcan he0]
    by_cases hζ : ε₀ ≤ ζ
    · exact hζ.trans le_self_add
    refine le_trans ?_ le_add_self
    rw [not_le] at hζ
    have hζ' : ζ < ω ^ (ε₀ : Ordinal.{0}) := by rwa [omega0_opow_epsilon]
    have hεe : ε₀ < e := exp_gt hζ' (by rw [omega0_opow_epsilon, ← hcan.1]; exact hc)
    have hec : e ≤ c := (right_le_opow e one_lt_omega0).trans (canon_le hcan)
    rcases prin_cases he0 n with ⟨d, rfl, ee⟩ | ⟨_, hf, _⟩ | ⟨hel, hf, ee⟩
    · rw [ee]
      have hd : ε₀ ≤ d := Order.lt_add_one_iff.1 hεe
      calc (ε₀ : Ordinal.{0}) = ω ^ ε₀ := (omega0_opow_epsilon 0).symm
        _ ≤ ω ^ d := opow_le_opow_right omega0_pos hd
        _ ≤ ω ^ d * ((n : Ordinal.{0}) + 1) := le_mul_left _ (by
          rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_pos _)
    · exact absurd (fixed_eq_eps0 hf (hec.trans_lt hc1)) hεe.ne'
    · rw [ee]
      have hlt := c_lt_of_canon hcan hf
      calc (ε₀ : Ordinal.{0}) = ω ^ ε₀ := (omega0_opow_epsilon 0).symm
        _ ≤ ω ^ fs e n := opow_le_opow_right omega0_pos
            (ih e hlt hεe (hlt.trans hc1) hel n)

/-- **The Bachmann property below `ε₁`.** -/
theorem bachmann : ∀ α : Ordinal.{0}, α < eps1 → IsSuccLimit α →
    ∀ n β, fs α n < β → β < α → IsSuccLimit β → fs α n ≤ fs β n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl n β h1 h2 hβ
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : c ≤ α := (right_le_opow c one_lt_omega0).trans (canon_le hcan)
    rw [fs_canon hcan hc0] at h1 ⊢
    set γ := prin c n
    have hζβ : ζ ≤ β := le_self_add.trans h1.le
    set β' := β - ζ
    have eβ : ζ + β' = β := Ordinal.add_sub_cancel_of_le hζβ
    have hγβ : γ < β' := by rw [← eβ] at h1; exact (add_lt_add_iff_left ζ).1 h1
    have hβc : β' < ω ^ c := by
      rw [← eβ, hcan.1] at h2; exact (add_lt_add_iff_left ζ).1 h2
    have hβl : IsSuccLimit β' :=
      isSuccLimit_sub hβ hζβ (fun h => by rw [h] at h1; exact absurd h1 (not_lt.2 le_self_add))
    obtain ⟨ζ'', c'', hcan''⟩ := exists_canon β' hβl.ne_bot
    have hc''0 := canon_ne_zero_of_limit hcan'' hβl
    have hcanβ := canon_add hcan hβc hcan''
    rw [eβ] at hcanβ
    rw [fs_canon hcanβ hc''0, add_assoc]
    apply add_le_add_right
    have hc''c : c'' < c := by
      have : ω ^ c'' < ω ^ c := lt_of_le_of_lt (canon_le hcan'') hβc
      exact (opow_lt_opow_iff_right one_lt_omega0).1 this
    rcases prin_cases hc0 n with ⟨d, rfl, e⟩ | ⟨hcl, hf, e⟩ | ⟨hcl, hf, e⟩
    · -- successor exponent
      have hγ : γ = ω ^ d * ((n : Ordinal.{0}) + 1) := e
      refine le_trans ?_ le_self_add
      have hd : c'' ≤ d := Order.lt_add_one_iff.1 hc''c
      rcases hd.lt_or_eq with hlt | rfl
      · by_contra hcon
        rw [not_le] at hcon
        have hM : ω ^ (c'' + 1) ∣ γ := by
          rw [hγ]; exact dvd_mul_of_dvd_left (opow_dvd (Order.add_one_le_of_lt hlt)) _
        have := gap hM hcon
        rw [← hcan''.1] at this
        exact absurd hγβ (not_lt.2 this.le)
      · obtain ⟨q, hq, hβq⟩ := canon_mul hcan''
        rw [hγ, hq]
        have : ω ^ c'' * ((n : Ordinal.{0}) + 1) < ω ^ c'' * (q + 1) := by rw [← hβq, ← hγ]; exact hγβ
        have hlt := lt_of_mul_lt_mul_left' this
        exact mul_le_mul_left' (Order.lt_add_one_iff.1 hlt) _
    · -- `c = ε₀`
      have hcε : c = ε₀ := fixed_eq_eps0 hf (hcα.trans_lt hα)
      have hγ : γ = T (n + 1) := e
      have hβε : β' < ε₀ := by have := hβc; rwa [hf, hcε] at this
      have := eps_case n β' hβε hβl (by rw [← hγ]; exact hγβ)
      rw [fs_canon hcan'' hc''0] at this
      rw [hγ]; exact this
    · -- limit exponent below its power
      have hγ : γ = ω ^ fs c n := e
      have hcl' : c < α := c_lt_of_canon hcan hf
      have hc1 : c < eps1 := hcl'.trans hα
      by_cases hζ'' : γ ≤ ζ''
      · exact hζ''.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le, hγ] at hζ''
      have hfc : fs c n < c'' := exp_gt hζ'' (by rw [← hγ, ← hcan''.1]; exact hγβ)
      rw [hγ]
      rcases prin_cases hc''0 n with ⟨d, rfl, e''⟩ | ⟨hcl'', hf'', e''⟩ | ⟨hcl'', hf'', e''⟩
      · rw [e'']
        exact (opow_le_opow_right omega0_pos (Order.lt_add_one_iff.1 hfc)).trans
          (le_mul_left _ (by rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_pos _))
      · exfalso
        have hε : c'' = ε₀ := fixed_eq_eps0 hf'' (hc''c.trans hc1)
        have := above_eps0 c (by rw [← hε]; exact hc''c) hc1 hcl n
        rw [← hε] at this
        exact absurd hfc (not_lt.2 this)
      · rw [e'']
        exact opow_le_opow_right omega0_pos (ih c hcl' hc1 hcl n c'' hfc hc''c hcl'')

/-- **The standard system below `ε₁` is a Bachmann system.** -/
def stdSys : FundSys where
  fs := fs
  B := eps1
  lt := fun l hl hll => (lt_mono l hl hll).1
  mono := fun l hl hll => (lt_mono l hl hll).2
  bach := bachmann

/-! ### Domination by the term rule below `ε₁` -/

/-- Every limit-forest operator is at least `ω^·`. -/
theorem opow_le_op3 : ∀ x : U3, OkF x → ∀ t, ω ^ t ≤ op3 x t
  | .nil, _, t => le_add_self
  | .child l k, h, t => by
    cases h with
    | root hl _ =>
      have := Hier_idx_mono (lt_op3 l) t (zero_le : (0 : Ordinal.{0}) ≤ ω ^ t3 k)
      rw [Hier_zero] at this
      exact (opow_le_op3 l hl t).trans this
  | .unit _ _, h, _ => by cases h
  | .tr l, h, t => by
    cases h with
    | tr hl =>
      have := Hier_idx_mono (lt_op3 l) t (zero_le : (0 : Ordinal.{0}) ≤ ω ^ t)
      rw [Hier_zero] at this
      exact (opow_le_op3 l hl t).trans this

theorem iter_ge_T {g : Ordinal.{0} → Ordinal.{0}} (hω : ∀ t, ω ^ t ≤ g t) :
    ∀ (n : ℕ) (a : Ordinal.{0}), T n ≤ g^[n] a := by
  intro n
  induction n with
  | zero => intro a; simp [T]
  | succ n ih =>
    intro a
    rw [T_succ, Function.iterate_succ_apply']
    exact (opow_le_opow_right omega0_pos (ih a)).trans (hω _)

theorem Hier_ge_T {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x) (hω : ∀ t, ω ^ t ≤ g t)
    {c : Ordinal.{0}} (hc : c ≠ 0) (a : Ordinal.{0}) (n : ℕ) : T n ≤ Hier g c a := by
  have h1 : Hier g 1 a ≤ Hier g c a := Hier_idx_mono hg a (Order.one_le_iff_ne_zero.2 hc)
  refine le_trans ?_ h1
  rw [Hier_one]
  exact (iter_ge_T hω n a).trans (Ordinal.le_iSup (fun k : ℕ => g^[k] a) n)

/-- A hierarchy over a step above `ω^·` takes fixed points of `ω^·` at every positive index. -/
theorem Hier_fixed {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x)
    (hω : ∀ t, ω ^ t ≤ g t) {c : Ordinal.{0}} (hc : c ≠ 0) (a : Ordinal.{0}) :
    ω ^ Hier g c a = Hier g c a := by
  have big : ∀ μ t, ω ^ t ≤ Hier g μ t := fun μ t => by
    have := Hier_idx_mono hg t (zero_le : (0 : Ordinal.{0}) ≤ μ)
    rw [Hier_zero] at this
    exact (hω t).trans this
  have step : ∀ μ, ω ^ Hier g μ a ≤ Hier g (μ + 1) a := fun μ => by
    rw [Hier_add_one]
    refine (big μ _).trans ?_
    have := Ordinal.le_iSup (fun n : ℕ => (Hier g μ)^[n] a) 2
    simpa using this
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  rcases zero_or_succ_or_isSuccLimit c with h0 | ⟨μ, hμ⟩ | hl
  · exact absurd h0 hc
  · subst hμ
    rw [Order.succ_eq_add_one, Hier_add_one,
      (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    refine (big μ _).trans ?_
    have := Ordinal.le_iSup (fun n : ℕ => (Hier g μ)^[n] a) (n + 1)
    rwa [Function.iterate_succ_apply'] at this
  · haveI : Nonempty (Set.Iio c) := ⟨⟨0, hl.bot_lt⟩⟩
    rw [Hier_limit g hl, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro μ
    refine (step μ.1).trans ?_
    exact Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 a) ⟨μ.1 + 1, hl.add_one_lt μ.2⟩

theorem prin_succ (d : Ordinal.{0}) (n : ℕ) : prin (d + 1) n = ω ^ d * ((n : Ordinal.{0}) + 1) := by
  unfold prin
  rw [if_neg (fun h => not_isMax d (IsSuccLimit.isMax (by rwa [← Order.succ_eq_add_one] at h))),
    Ordinal.pred_add_one]

theorem prin_le_opow_fs {c : Ordinal.{0}} (hl : IsSuccLimit c) (hc1 : c < eps1) (n : ℕ) :
    prin c n ≤ ω ^ fs c n := by
  unfold prin
  rw [if_pos hl]
  by_cases hf : ω ^ c = c
  · rw [if_pos hf, fixed_eq_eps0 hf hc1, fs_eps0]
    exact right_le_opow _ one_lt_omega0
  · rw [if_neg hf]

/-- After the term rule, a limit row is still a limit row (`child`) over a limit forest. -/
theorem E3_child_form (m : ℕ) {l' d : U3} (hl' : OkF l') (hd : Ok d) (hd0 : d ≠ .nil) :
    ∃ a b, E3 m (.child l' d) = .child a b ∧ OkF a := by
  cases d with
  | nil => exact absurd rfl hd0
  | child c' d' =>
    cases d' with
    | nil =>
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
      have hc' : Ok c' := by cases hd with | child h _ => exact h
      refine ⟨rep3 k l' c', c', ?_, okF_rep3 hl' hc' k⟩
      show rep3 (2 ^ m) l' c' = _
      rw [hk]; rfl
    | child _ _ => exact ⟨l', _, rfl, hl'⟩
    | unit _ _ => exact ⟨l', _, rfl, hl'⟩
    | tr _ => exact ⟨l', _, rfl, hl'⟩
  | unit _ _ => exact ⟨l', _, rfl, hl'⟩
  | tr _ => exact ⟨l', _, rfl, hl'⟩

theorem natCast_succ_le_two_pow (m : ℕ) : (m : Ordinal.{0}) + 1 ≤ ((2 ^ m : ℕ) : Ordinal.{0}) := by
  rw [← Nat.cast_succ]; exact_mod_cast Nat.lt_two_pow_self

/-- **Domination below `ε₁`.** The term rule `E3` never undershoots the standard fundamental
sequence: `(t3 x)[m] ≤ t3 (E3 m x)` for every limit term of value `< ε₁` and `m > 0`. -/
theorem dom_std : ∀ x : U3, Ok x → Lim3 x → t3 x < eps1 → ∀ m, 0 < m → fs (t3 x) m ≤ t3 (E3 m x) := by
  intro x
  induction x with
  | nil => intro _ h; exact h.elim
  | child i k _ ihk =>
    intro hok hL hB m hm
    cases hok with
    | child hi hk =>
      rcases leaf_or_lim3 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
      · have ho : t3 (.child i (.child c' .nil)) = t3 i + ω ^ (t3 c' + 1) := by
          show t3 i + ω ^ (t3 c' + ω ^ (0 : Ordinal.{0})) = _
          rw [opow_zero]
        have e : t3 (E3 m (.child i (.child c' .nil))) =
            t3 i + ω ^ t3 c' * ((2 ^ m : ℕ) : Ordinal.{0}) := t3_rep3 _ _ _
        rw [ho, e]
        refine (fs_add_le _ (lt_of_le_of_lt zero_le (lt_add_one (t3 c'))).ne' m).trans ?_
        rw [prin_succ]
        exact add_le_add_right (mul_le_mul_left' (natCast_succ_le_two_pow m) _) _
      · have ho : t3 (.child i k) = t3 i + ω ^ t3 k := rfl
        have e : t3 (E3 m (.child i k)) = t3 i + ω ^ t3 (E3 m k) := by
          rw [E3_child_of_lim m i hkL]; rfl
        have hkl := isSuccLimit_t3 hk hkL
        have hkB : t3 k < eps1 :=
          lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans (by rw [ho]; exact le_add_self)) hB
        rw [ho, e]
        refine (fs_add_le _ hkl.ne_bot m).trans (add_le_add_right ?_ _)
        exact (prin_le_opow_fs hkl hkB m).trans
          (opow_le_opow_right omega0_pos (ihk hk hkL hkB m hm))
  | unit i l _ _ =>
    intro hok hL hB m hm
    cases hok with
    | unit hi hl =>
      cases l with
      | nil => exact absurd rfl hL.1
      | unit _ _ => cases hl
      | tr _ => exact absurd hL.2 (Nat.succ_ne_zero _)
      | child l' d =>
        cases hl with
        | root hl' hd =>
          have hval : t3 (.unit i (.child l' d)) = Hier (op3 l') (ω ^ t3 d) (t3 i) := rfl
          have hω := opow_le_op3 l' hl'
          have hfix : ω ^ t3 (.unit i (.child l' d)) = t3 (.unit i (.child l' d)) := by
            rw [hval]; exact Hier_fixed (lt_op3 l') hω (opow_pos _ omega0_pos).ne' _
          rw [fixed_eq_eps0 hfix hB, fs_eps0]
          by_cases hd0 : d = .nil
          · subst hd0
            have e : t3 (E3 m (.unit i (.child l' .nil))) = (op3 l')^[2 ^ m] (t3 i) :=
              t3_repUnit3 _ _ _
            rw [e]
            exact (T_mono (Nat.lt_two_pow_self (n := m))).trans (iter_ge_T hω _ _)
          · obtain ⟨a, b, he, ha⟩ := E3_child_form m hl' hd hd0
            have e : t3 (E3 m (.unit i (.child l' d))) = op3 (.child a b) (t3 i) := by
              rw [E3_unit_child m i l' hd0, he]; rfl
            rw [e]
            exact Hier_ge_T (lt_op3 a) (opow_le_op3 a ha) (opow_pos _ omega0_pos).ne' _ _
  | tr _ _ => intro hok; cases hok

/-! ### Calibration: the system is the usual one at `ω` -/

theorem fs_omega (n : ℕ) : fs ω n = n + 1 := by
  have hcan : Canon ω 0 1 := ⟨by rw [zero_add, opow_one], dvd_zero _⟩
  have := fs_canon hcan one_ne_zero n
  have e1 : prin 1 n = (n : Ordinal.{0}) + 1 := by
    have := prin_succ 0 n
    rwa [zero_add, opow_zero, one_mul] at this
  rw [this, zero_add, e1]

theorem hardy_nat (n : ℕ) : ∀ k : ℕ, hardy fs k n = n + k := by
  intro k
  induction k generalizing n with
  | zero => simp [hardy_zero]
  | succ k ih => rw [Nat.cast_succ, hardy_succ, ih]; omega

/-- `H_ω(n) = 2n + 1`. -/
theorem hardy_omega (n : ℕ) : hardy fs ω n = 2 * n + 1 := by
  have hlt : fs ω n < ω := by rw [fs_omega]; exact natSucc_lt_omega0 n
  rw [hardy_limit fs isSuccLimit_omega0 hlt, fs_omega, ← Nat.cast_succ, hardy_nat]
  omega

/-! ### Hardy visibility below `ε₁` -/

theorem eps1_lt_phiOmega : eps1 < veblen ω 0 := by
  have h1 : (1 : Ordinal.{0}) < veblen ω 0 := one_lt_phiOmega
  calc eps1 = veblen 1 1 := rfl
    _ < veblen 1 (veblen ω 0) := veblen_lt_veblen_iff_right.2 h1
    _ = veblen ω 0 := veblen_veblen_of_lt one_lt_omega0 _

/-- **Hardy visibility below `ε₁`.** For every whole-pattern term of rank `< ε₁`, Qi's numeric
`f` dominates the standard Hardy function of the rank. -/
theorem hardy_visibility_eps1 {x : U3} (hx : Top x) (hB : t3 x < eps1) {m v : ℕ}
    (run : QiEvaluator.Computes (Raw.pat3 x) m v) : hardy fs (t3 x) m ≤ v :=
  hardy_le_output stdSys dom_std run x hx rfl hB

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **The Laver-F form.** `2^(H_(t3 x)(m)) ≤ F(m + |pat3 x|)` for every leveled system. -/
theorem hardy_F_eps1 (H : Leveled) {x : U3} (hx : Top x) (hB : t3 x < eps1) {m v : ℕ}
    (hm : 0 < m) (run : QiEvaluator.Computes (Raw.pat3 x) m v) :
    2 ^ hardy fs (t3 x) m ≤ sig H (uL (m + (Raw.pat3 x).length)) :=
  hardy_pow_le_F stdSys dom_std H hx hB hm run

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **Under total Laver F, every rank below `ε₁` is visible**: there is a valid tape of that
rank with `2^(H_α(m)) ≤ F(m + |P|)` for all `m > 0`. -/
theorem hardy_F_of_rank_eps1 (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n) {α : Ordinal.{0}}
    (hα : α < eps1) :
    ∃ P : Raw.Pat, RawBLPWellFormed.Valid P ∧ Raw.HasRankRaw P α ∧
      ∀ m, 0 < m → 2 ^ hardy fs α m ≤ sig (leveled_of_F h) (uL (m + P.length)) :=
  hardy_pow_le_F_of_rank stdSys dom_std h (hα.trans eps1_lt_phiOmega) hα

end

end LogicUnity.CrossRepo.HardyVisibility.Std

#print axioms LogicUnity.CrossRepo.HardyVisibility.Std.bachmann
#print axioms LogicUnity.CrossRepo.HardyVisibility.Std.dom_std
#print axioms LogicUnity.CrossRepo.HardyVisibility.Std.hardy_visibility_eps1
#print axioms LogicUnity.CrossRepo.HardyVisibility.Std.hardy_F_eps1
#print axioms LogicUnity.CrossRepo.HardyVisibility.Std.hardy_F_of_rank_eps1
#print axioms LogicUnity.CrossRepo.HardyVisibility.Std.hardy_omega
