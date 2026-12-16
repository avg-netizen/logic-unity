import LogicUnity.CrossRepo.Wilken2021Log

/-!
# Wilken 2021, §3.1: the indicator function `χτ` (Def 3.3), Lemma 3.5(a), `̺τ` (Def 3.11, Lemma 3.12)

Clean-room, ordinal-only.  `τ = Ω 0`, `ϑᵢ = thetaLim Ω i`, `log = Ordinal.log ω`.

## How `χτ` is defined without a termination proof

Definition 3.3 recurses on the term of `x ∈ Tτ`:

* `χτ(ξ) = 0` for `ξ < τ`, `χτ(τ) = 1`;
* `χτ(η + ξ) = χτ(ξ)` for `η + ξ > τ` in normal form;
* `χτ(ϑᵢ(Δ + η)) = χτ(Δ)` if `η = sup_{σ<η} ϑᵢ(Δ+σ)` or `logend(η) = 0`, else `χτ(Δ + η)`.

Each clause has exactly one recursive call, so the recursion is a *walk*: `chiStep` performs one
step (`x ↦ end(x)` for a non-principal `x > τ`; `ϑᵢ(ξ) ↦ Δ` or `ξ` for a principal `x > τ`, read
off through the unique preimage `thArg`; `x ↦ x` for `x ≤ τ`), and `chi Ω x := 1` iff the walk
from `x` ever reaches `τ`.  All four clauses then hold **as exact rewrite lemmas for every ordinal**
(`chi_of_lt`, `chi_Omega0`, `chi_add`, `chi_theta`), with no well-founded recursion at all.
That the walk terminates on `Tτ` (so the clauses determine `χτ` uniquely there) is a reading
claim, see the report; nothing below depends on it.

## Contents

* `tEnd` — `end(x)`, with the uniqueness of the last normal-form summand that W4 left open
  (`tEnd_eq`, `tEnd_add`: `end(η + ξ) = end(ξ)` for `ξ ≠ 0`).
* `IsSupPtAt Ω i Δ η` — `η = sup_{σ<η} ϑᵢ(Δ+σ)` at level `i` (W4's `IsSupPt` is level `0`).
* `chi`, `chiDual` — **Definition 3.3**; `chi_theta` is Wilken's ϑ-clause verbatim,
  `chi_of_isTheta0` its level-0 form through W4's `zetaDeg`.
* `chi_opow` — the engine of Lemma 3.5(a): `χτ(ω^x) = χτ(x)` for all `x < Ω₁` (`τ ∈ E`).
* `lemma_3_5a_add`, `_logend`, `_opow`, `_mul`, `_div`, `_leftDiv` — **Lemma 3.5(a)** except
  the `λτα` clause (which needs §2.3).
* `rhoOp` — **Definition 3.11**; `rhoOp_eq` (Wilken's `λ + k` form), `lemma_3_12`
  (`̺τα ≤ τ · logend(α)`) and the basic formulas.
* `chiExt`, `rhoExt` — the extensions of **Definition 3.15** at `τ^∞`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-! ### `end(x)`: uniqueness of the last summand -/

/-- `end(x)`, the last summand of the additive normal form of `x` (W4's `(lastSplit x).2`). -/
noncomputable def tEnd (x : Ordinal.{0}) : Ordinal.{0} := (lastSplit x).2

/-- A principal `p ≠ 0` and a successor multiplier determine `p`: `p(c+1) = q(d+1)` forces
`p = q`. -/
theorem principal_mul_succ_inj {p q c d : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hp0 : p ≠ 0)
    (hq : IsPrincipal (· + ·) q) (hq0 : q ≠ 0) (h : p * (c + 1) = q * (d + 1)) : p = q := by
  obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hp).resolve_left hp0
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hq).resolve_left hq0
  have he' : ω ^ e = p := he
  have hf' : ω ^ f = q := hf
  have key : ∀ {a b c d : Ordinal.{0}}, a < b → ω ^ a * (c + 1) = ω ^ b * (d + 1) → False := by
    intro a b c d hab heq
    have hb : ω ^ b = ω ^ a * ω ^ (b - a) := by
      rw [← opow_add, Ordinal.add_sub_cancel_of_le hab.le]
    rw [hb, mul_assoc] at heq
    have h0 : ω ^ a ≠ 0 := opow_ne_zero _ omega0_ne_zero
    have h2 : c + 1 = ω ^ (b - a) * (d + 1) := by
      have := congrArg (· / ω ^ a) heq
      simpa only [Ordinal.mul_div_cancel _ h0] using this
    have hba : b - a ≠ 0 := by
      rw [Ne, Ordinal.sub_eq_zero_iff_le]; exact not_le.2 hab
    have hlim : Order.IsSuccLimit (ω ^ (b - a) * (d + 1)) :=
      isSuccLimit_mul_left (isSuccLimit_opow_left isSuccLimit_omega0 hba)
        (zero_le.trans_lt (lt_add_one d))
    rw [← h2] at hlim
    have := hlim.succ_lt (lt_add_one c)
    rw [Order.succ_eq_add_one] at this
    exact lt_irrefl _ this
  rcases lt_trichotomy e f with hef | rfl | hef
  · exact (key hef (by rw [he', hf']; exact h)).elim
  · exact he'.symm.trans hf'
  · exact (key hef (by rw [he', hf']; exact h.symm)).elim

theorem tEnd_spec {x : Ordinal.{0}} (hx : x ≠ 0) :
    IsPrincipal (· + ·) (tEnd x) ∧ tEnd x ≠ 0 :=
  ⟨(lastSplit_spec hx).2.1, (lastSplit_spec hx).2.2.1⟩

theorem exists_eq_tEnd_mul {x : Ordinal.{0}} (hx : x ≠ 0) : ∃ c, x = tEnd x * (c + 1) := by
  obtain ⟨h1, -, -, ⟨c, hc⟩⟩ := lastSplit_spec hx
  refine ⟨c, ?_⟩
  unfold tEnd
  rw [mul_add_one, ← hc]
  exact h1

theorem tEnd_le {x : Ordinal.{0}} (hx : x ≠ 0) : tEnd x ≤ x := by
  have h1 := (lastSplit_spec hx).1
  unfold tEnd
  conv_rhs => rw [h1]
  exact le_add_self

/-- **Uniqueness of `end`**: if `x = p · (c+1)` with `p ≠ 0` principal, then `end(x) = p`. -/
theorem tEnd_eq {x p c : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hp0 : p ≠ 0)
    (hx : x = p * (c + 1)) : tEnd x = p := by
  have hx0 : x ≠ 0 := by
    rw [hx]; exact mul_ne_zero hp0 (zero_le.trans_lt (lt_add_one c)).ne'
  obtain ⟨d, hd⟩ := exists_eq_tEnd_mul hx0
  obtain ⟨h1, h2⟩ := tEnd_spec hx0
  exact principal_mul_succ_inj h1 h2 hp hp0 (hd.symm.trans hx)

theorem tEnd_of_principal {x : Ordinal.{0}} (hP : IsPrincipal (· + ·) x) (h0 : x ≠ 0) :
    tEnd x = x :=
  tEnd_eq hP h0 (c := 0) (by rw [zero_add, mul_one])

theorem tEnd_one : tEnd 1 = 1 := tEnd_of_principal isPrincipal_add_one one_ne_zero

/-- A principal `q` absorbs everything below it on the left of a nonzero multiple. -/
theorem principal_add_mul_absorb {q a u : Ordinal.{0}} (hq : IsPrincipal (· + ·) q) (ha : a < q)
    (hu : u ≠ 0) : a + q * u = q * u := by
  have hu' : u = 1 + (u - 1) :=
    (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hu))).symm
  rw [hu', mul_add, mul_one, ← add_assoc, hq.add_eq_right ha]

/-- `end(η + ξ) = end(ξ)` for `ξ ≠ 0` (no normal-form hypothesis needed). -/
theorem tEnd_add (η : Ordinal.{0}) {ξ : Ordinal.{0}} (hξ : ξ ≠ 0) : tEnd (η + ξ) = tEnd ξ := by
  obtain ⟨c, hc⟩ := exists_eq_tEnd_mul hξ
  obtain ⟨hq, hq0⟩ := tEnd_spec hξ
  have habs : η % tEnd ξ + tEnd ξ * (c + 1) = tEnd ξ * (c + 1) :=
    principal_add_mul_absorb hq (mod_lt η hq0) (zero_le.trans_lt (lt_add_one c)).ne'
  refine tEnd_eq hq hq0 (c := η / tEnd ξ + c) ?_
  calc η + ξ = tEnd ξ * (η / tEnd ξ) + η % tEnd ξ + tEnd ξ * (c + 1) := by
        rw [div_add_mod, ← hc]
    _ = tEnd ξ * (η / tEnd ξ) + tEnd ξ * (c + 1) := by rw [add_assoc, habs]
    _ = tEnd ξ * (η / tEnd ξ + c + 1) := by rw [add_assoc, ← mul_add]

theorem logend_eq_zero_iff_tEnd {η : Ordinal.{0}} (hη : η ≠ 0) : logend η = 0 ↔ tEnd η = 1 := by
  rw [logend_eq_zero_iff]
  exact ⟨fun h => h.resolve_left hη, Or.inr⟩

/-! ### The walk behind Definition 3.3 -/

/-- `x = ϑᵢ(ξ)` with `ξ` in the domain `θᵢ₊₁` of `ϑᵢ`. -/
def IsThetaVal (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  ∃ p : ℕ × Ordinal.{0}, p.2 < thetaLimSup Ω (p.1 + 1) ∧ thetaLim Ω p.1 p.2 = x

/-- The (unique, Lemma 2.26) level and argument `(i, ξ)` of `x = ϑᵢ(ξ)`; junk `(0, 0)`. -/
noncomputable def thArg (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ × Ordinal.{0} := by
  classical
  exact if h : IsThetaVal Ω x then Classical.choose h else (0, 0)

theorem thArg_thetaLim (L : Ladder Ω) {i : ℕ} {ξ : Ordinal.{0}}
    (hξ : ξ < thetaLimSup Ω (i + 1)) : thArg Ω (thetaLim Ω i ξ) = (i, ξ) := by
  have h : IsThetaVal Ω (thetaLim Ω i ξ) := ⟨(i, ξ), hξ, rfl⟩
  have hs := Classical.choose_spec h
  unfold thArg
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := thetaLim_inj L hs.1 hξ hs.2
  exact Prod.ext h1 h2

/-- `η = sup_{σ<η} ϑᵢ(Δ + σ)` at level `i`, in the `∀`-form W4 uses at level `0`
(`η ≤ sup` always holds on the domain, `le_supBelow`). -/
def IsSupPtAt (Ω : ℕ → Ordinal.{0}) (i : ℕ) (Δ η : Ordinal.{0}) : Prop :=
  ∀ σ < η, thetaLim Ω i (Δ + σ) ≤ η

theorem isSupPtAt_zero_iff {Δ η : Ordinal.{0}} : IsSupPtAt Ω 0 Δ η ↔ IsSupPt Ω Δ η := Iff.rfl

/-- The first branch of the ϑ-clause of Def 3.3 for `ϑᵢ(ξ)`, `ξ = Δ + η`. -/
def ChiDown (Ω : ℕ → Ordinal.{0}) (i : ℕ) (ξ : Ordinal.{0}) : Prop :=
  IsSupPtAt Ω i (lvl Ω i ξ) (ξ % Ω (i + 1)) ∨ logend (ξ % Ω (i + 1)) = 0

/-- One step of the recursion of Definition 3.3. -/
noncomputable def chiStep (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if x ≤ Ω 0 then x
    else if IsPrincipal (· + ·) x then
      (if ChiDown Ω (thArg Ω x).1 (thArg Ω x).2 then lvl Ω (thArg Ω x).1 (thArg Ω x).2
        else (thArg Ω x).2)
    else tEnd x

/-- The walk from `x` reaches `τ`. -/
def ChiHits (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  ∃ n : ℕ, (chiStep Ω)^[n] x = Ω 0

/-- **Definition 3.3** (= 3.1 of [17]): the indicator function `χτ`. -/
noncomputable def chi (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ := by
  classical
  exact if ChiHits Ω x then 1 else 0

/-- The dual indicator function `χ̌τ := 1 - χτ`. -/
noncomputable def chiDual (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ := 1 - chi Ω x

theorem chiStep_of_le {x : Ordinal.{0}} (h : x ≤ Ω 0) : chiStep Ω x = x := by
  unfold chiStep; rw [if_pos h]

theorem chiStep_of_not_principal {x : Ordinal.{0}} (h : Ω 0 < x)
    (hP : ¬ IsPrincipal (· + ·) x) : chiStep Ω x = tEnd x := by
  unfold chiStep; rw [if_neg (not_le.2 h), if_neg hP]

theorem chiStep_down {x : Ordinal.{0}} (h : Ω 0 < x) (hP : IsPrincipal (· + ·) x)
    (hc : ChiDown Ω (thArg Ω x).1 (thArg Ω x).2) :
    chiStep Ω x = lvl Ω (thArg Ω x).1 (thArg Ω x).2 := by
  unfold chiStep; rw [if_neg (not_le.2 h), if_pos hP, if_pos hc]

theorem chiStep_up {x : Ordinal.{0}} (h : Ω 0 < x) (hP : IsPrincipal (· + ·) x)
    (hc : ¬ ChiDown Ω (thArg Ω x).1 (thArg Ω x).2) : chiStep Ω x = (thArg Ω x).2 := by
  unfold chiStep; rw [if_neg (not_le.2 h), if_pos hP, if_neg hc]

theorem chi_eq_one_iff {x : Ordinal.{0}} : chi Ω x = 1 ↔ ChiHits Ω x := by
  unfold chi
  by_cases h : ChiHits Ω x
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩

theorem chi_eq_zero_iff {x : Ordinal.{0}} : chi Ω x = 0 ↔ ¬ ChiHits Ω x := by
  unfold chi
  by_cases h : ChiHits Ω x
  · rw [if_pos h]; exact ⟨fun h' => absurd h' one_ne_zero, fun h' => absurd h h'⟩
  · rw [if_neg h]; exact ⟨fun _ => h, fun _ => rfl⟩

theorem chi_le_one (x : Ordinal.{0}) : chi Ω x ≤ 1 := by
  unfold chi; split_ifs <;> omega

theorem chi_add_chiDual (x : Ordinal.{0}) : chi Ω x + chiDual Ω x = 1 := by
  have := chi_le_one (Ω := Ω) x
  unfold chiDual; omega

theorem iterate_chiStep_of_le {x : Ordinal.{0}} (h : x ≤ Ω 0) (n : ℕ) :
    (chiStep Ω)^[n] x = x :=
  Function.iterate_fixed (chiStep_of_le h) n

/-- **Def 3.3, first clause**: `χτ(ξ) = 0` for `ξ < τ`. -/
theorem chi_of_lt {x : Ordinal.{0}} (h : x < Ω 0) : chi Ω x = 0 := by
  rw [chi_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [iterate_chiStep_of_le h.le] at hn
  exact h.ne hn

/-- **Def 3.3, second clause**: `χτ(τ) = 1`. -/
theorem chi_Omega0 : chi Ω (Ω 0) = 1 := chi_eq_one_iff.2 ⟨0, rfl⟩

theorem chiDual_of_lt {x : Ordinal.{0}} (h : x < Ω 0) : chiDual Ω x = 1 := by
  unfold chiDual; rw [chi_of_lt h]

theorem chiDual_Omega0 : chiDual Ω (Ω 0) = 0 := by
  unfold chiDual; rw [chi_Omega0]

theorem chiHits_step {x : Ordinal.{0}} (h : Ω 0 < x) : ChiHits Ω x ↔ ChiHits Ω (chiStep Ω x) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hn h.ne'
    | succ n => exact ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Above `τ`, `χτ` is invariant under one step of the recursion. -/
theorem chi_step {x : Ordinal.{0}} (h : Ω 0 < x) : chi Ω x = chi Ω (chiStep Ω x) := by
  by_cases hx : ChiHits Ω x
  · rw [chi_eq_one_iff.2 hx, chi_eq_one_iff.2 ((chiHits_step h).1 hx)]
  · rw [chi_eq_zero_iff.2 hx, chi_eq_zero_iff.2 (fun h' => hx ((chiHits_step h).2 h'))]

theorem chi_of_not_principal {x : Ordinal.{0}} (h : Ω 0 < x) (hP : ¬ IsPrincipal (· + ·) x) :
    chi Ω x = chi Ω (tEnd x) := by
  rw [chi_step h, chiStep_of_not_principal h hP]

/-! ### The defining equations, with a ladder -/

section Ladder

variable (L : Ladder Ω)
include L

/-- `ϑᵢ(ξ) > τ` unless `i = 0` and `ξ = 0` (`ϑ₀(0) = τ` and injectivity). -/
theorem Omega0_lt_thetaLim {i : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (i + 1))
    (h0 : i = 0 → ξ ≠ 0) : Ω 0 < thetaLim Ω i ξ := by
  cases i with
  | zero =>
    refine lt_of_le_of_ne (Omega_le_thetaLim L 0 ξ) (fun h => h0 rfl ?_)
    have h00 : (0 : Ordinal.{0}) < thetaLimSup Ω (0 + 1) :=
      (L.pos 1).trans (Omega_lt_thetaLimSup L 0)
    exact (thetaLim_inj L h00 hξ ((thetaLim_zero L 0).trans h)).2.symm
  | succ k =>
    exact (L.strictMono (Nat.succ_pos k)).trans_le (Omega_le_thetaLim L (k + 1) ξ)

theorem chi_thetaLim_down {i : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (i + 1))
    (h : Ω 0 < thetaLim Ω i ξ) (hc : ChiDown Ω i ξ) :
    chi Ω (thetaLim Ω i ξ) = chi Ω (lvl Ω i ξ) := by
  have ht := thArg_thetaLim L hξ
  rw [chi_step h, chiStep_down h (thetaLim_principal L i ξ) (by rw [ht]; exact hc), ht]

theorem chi_thetaLim_up {i : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (i + 1))
    (h : Ω 0 < thetaLim Ω i ξ) (hc : ¬ ChiDown Ω i ξ) :
    chi Ω (thetaLim Ω i ξ) = chi Ω ξ := by
  have ht := thArg_thetaLim L hξ
  rw [chi_step h, chiStep_up h (thetaLim_principal L i ξ) (by rw [ht]; exact hc), ht]

open Classical in
/-- **Def 3.3, ϑ-clause**, verbatim: for `i < ω`, `ξ = Δ + η ∈ dom ϑᵢ` with `η < Ωᵢ₊₁ ∣ Δ`
(and `ξ > 0` if `i = 0`), `χτ(ϑᵢ(ξ)) = χτ(Δ)` if `η = sup_{σ<η} ϑᵢ(Δ+σ)` or `logend(η) = 0`,
and `χτ(ϑᵢ(ξ)) = χτ(ξ)` otherwise. -/
theorem chi_theta {i : ℕ} {Δ η : Ordinal.{0}} (hΔ : Ω (i + 1) ∣ Δ) (hη : η < Ω (i + 1))
    (hd : Δ + η < thetaLimSup Ω (i + 1)) (h0 : i = 0 → Δ + η ≠ 0) :
    chi Ω (thetaLim Ω i (Δ + η)) =
      if IsSupPtAt Ω i Δ η ∨ logend η = 0 then chi Ω Δ else chi Ω (Δ + η) := by
  have hgt := Omega0_lt_thetaLim L hd h0
  obtain ⟨h1, h2⟩ := lvl_split L hΔ hη
  have hcd : ChiDown Ω i (Δ + η) ↔ IsSupPtAt Ω i Δ η ∨ logend η = 0 := by
    unfold ChiDown; rw [h1, h2]
  by_cases hc : IsSupPtAt Ω i Δ η ∨ logend η = 0
  · rw [if_pos hc, chi_thetaLim_down L hd hgt (hcd.2 hc), h1]
  · rw [if_neg hc, chi_thetaLim_up L hd hgt (fun h' => hc (hcd.1 h'))]

/-- `χτ(x) = χτ(end(x))` for every `x ≠ 0`. -/
theorem chi_tEnd {x : Ordinal.{0}} (hx : x ≠ 0) : chi Ω x = chi Ω (tEnd x) := by
  rcases lt_trichotomy x (Ω 0) with h | rfl | h
  · rw [chi_of_lt h, chi_of_lt ((tEnd_le hx).trans_lt h)]
  · rw [tEnd_of_principal (L.principal 0) hx]
  · by_cases hP : IsPrincipal (· + ·) x
    · rw [tEnd_of_principal hP hx]
    · exact chi_of_not_principal h hP

/-- **Def 3.3, normal-form clause** `χτ(η + ξ) = χτ(ξ)`, in the stronger form: no normal-form
and no `η + ξ > τ` hypothesis is needed, only `ξ ≠ 0`. -/
theorem chi_add (η : Ordinal.{0}) {ξ : Ordinal.{0}} (hξ : ξ ≠ 0) : chi Ω (η + ξ) = chi Ω ξ := by
  have h0 : η + ξ ≠ 0 := fun h => hξ (nonpos_iff_eq_zero.1 (le_add_self.trans h.le))
  rw [chi_tEnd L h0, tEnd_add η hξ, ← chi_tEnd L hξ]

omit L in
/-- `ChiDown` at level `0` on the argument of a `ϑτ`-term is exactly `ζ^τ_α = 0` (Def 2.42). -/
theorem chiDown_zero_iff_zetaDeg {α : Ordinal.{0}} :
    ChiDown Ω 0 (arg0 Ω α) ↔ zetaDeg Ω α = 0 := by
  rw [zetaDeg_eq_zero_iff, ← logend_eq_zero_iff]
  exact Iff.rfl

open Classical in
/-- Def 3.3 at level `0` through W4's data: for `α = ϑτ(Δ + η) ∈ Tτ`, `α > τ`,
`χτ(α) = χτ(Δ)` if `ζ^τ_α = 0` and `χτ(α) = χτ(Δ + η)` otherwise. -/
theorem chi_of_isTheta0 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) :
    chi Ω α = if zetaDeg Ω α = 0 then chi Ω (argD Ω α) else chi Ω (arg0 Ω α) := by
  obtain ⟨hd, -, he⟩ := IsTheta0.spec L hα
  have hgt : Ω 0 < thetaLim Ω 0 (arg0 Ω α) := by rw [he]; exact hτ
  by_cases hz : zetaDeg Ω α = 0
  · rw [if_pos hz, ← he, chi_thetaLim_down L (i := 0) hd hgt (chiDown_zero_iff_zetaDeg.2 hz), he]
    rfl
  · rw [if_neg hz, ← he,
      chi_thetaLim_up L (i := 0) hd hgt (fun h => hz (chiDown_zero_iff_zetaDeg.1 h)), he]

end Ladder

/-! ### Lemma 3.5(a), for `τ ∈ E` -/

section Lemma35

variable (L : Ladder Ω) (hE : ω ^ Ω 0 = Ω 0)
include L hE

theorem one_lt_Omega0 : 1 < Ω 0 := by
  have h1 : (1 : Ordinal.{0}) ≤ Ω 0 := Order.one_le_iff_pos.2 (L.pos 0)
  calc (1 : Ordinal.{0}) < ω := one_lt_omega0
    _ = ω ^ (1 : Ordinal.{0}) := (opow_one ω).symm
    _ ≤ ω ^ Ω 0 := opow_le_opow_right omega0_pos h1
    _ = Ω 0 := hE

theorem omega0_le_Omega0 : ω ≤ Ω 0 := by
  have h1 : (1 : Ordinal.{0}) ≤ Ω 0 := Order.one_le_iff_pos.2 (L.pos 0)
  calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one ω).symm
    _ ≤ ω ^ Ω 0 := opow_le_opow_right omega0_pos h1
    _ = Ω 0 := hE

omit L in
theorem log_Omega0_eps : log ω (Ω 0) = Ω 0 := by
  have := log_opow one_lt_omega0 (Ω 0)
  rwa [hE] at this

theorem chi_one : chi Ω 1 = 0 := chi_of_lt (one_lt_Omega0 L hE)

omit hE in
theorem dom0_of_lt {σ : Ordinal.{0}} (hσ : σ < Ω 1) : 0 + σ < thetaLimSup Ω (0 + 1) := by
  rw [zero_add]; exact hσ.trans (Omega_lt_thetaLimSup L 0)

/-- A level-0 sup point `η` with `Δ = 0` is an epsilon number above `τ`. -/
theorem eps_of_isSupPt {η : Ordinal.{0}} (hη0 : η ≠ 0) (hη : η < Ω 1)
    (hS : IsSupPtAt Ω 0 0 η) : ω ^ η = η ∧ Ω 0 < η := by
  have hS' : ∀ σ < η, thetaLim Ω 0 σ ≤ η := fun σ hσ => by
    have := hS σ hσ; rwa [zero_add] at this
  have hlt : ∀ σ < η, σ < thetaLim Ω 0 σ := fun σ hσ => by
    have := lt_thetaLim_add L (dvd_zero _) (hσ.trans hη) (dom0_of_lt L (hσ.trans hη))
    rwa [zero_add] at this
  have hτη : Ω 0 ≤ η := by
    have := hS' 0 (pos_iff_ne_zero.2 hη0); rwa [thetaLim_zero L 0] at this
  have hlim : Order.IsSuccLimit η := by
    rcases zero_or_succ_or_isSuccLimit η with h | ⟨s, rfl⟩ | h
    · exact absurd h hη0
    · exfalso
      have hs : s < Order.succ s := Order.lt_succ s
      have hP : Order.IsSuccLimit (thetaLim Ω 0 s) :=
        isSuccLimit_of_isPrincipal_add
          ((one_lt_Omega0 L hE).trans_le (Omega_le_thetaLim L 0 s)) (thetaLim_principal L 0 s)
      exact absurd (hP.succ_lt (hlt s hs)) (not_lt.2 (hS' s hs))
    · exact h
  have heps : ω ^ η = η := by
    refine le_antisymm ?_ (right_le_opow η one_lt_omega0)
    refine (opow_le_of_isSuccLimit omega0_ne_zero hlim).2 fun σ hσ => ?_
    exact (opow_le_thetaLim L (m := 0) (hσ.trans hη)).trans (hS' σ hσ)
  refine ⟨heps, lt_of_le_of_ne hτη fun h => ?_⟩
  have h1η : (1 : Ordinal.{0}) < η := h ▸ one_lt_Omega0 L hE
  have h01 := thetaLim_add_lt L (dvd_zero (Ω 1)) zero_lt_one (h1η.trans hη)
    (dom0_of_lt L (h1η.trans hη))
  rw [zero_add, zero_add, thetaLim_zero L 0] at h01
  exact (h01.trans_le (hS' 1 h1η)).ne h

/-- Conversely, every epsilon number `δ ∈ (τ, Ω₁)` is a level-0 sup point. -/
theorem isSupPt_of_eps {δ : Ordinal.{0}} (hδ : ω ^ δ = δ) (hτδ : Ω 0 < δ) (hδ1 : δ < Ω 1) :
    IsSupPtAt Ω 0 0 δ := by
  intro σ hσ
  rw [zero_add, thetaLim_zero_eq_opow L σ (hσ.trans hδ1), log_Omega0_eps hE]
  refine le_of_lt ?_
  conv_rhs => rw [← hδ]
  refine (opow_lt_opow_iff_right one_lt_omega0).2 ?_
  by_cases hT : EpsTail (ω ^ Ω 0) σ
  · rw [expoT_of_tail hT]
    have hl := (isSuccLimit_of_isPrincipal_add ((one_lt_Omega0 L hE).trans hτδ)
      (principal_of_eps hδ)).succ_lt hσ
    rwa [Order.succ_eq_add_one] at hl
  · rw [expoT_of_not_tail hT]
    exact principal_of_eps hδ hτδ hσ

/-- **The engine of Lemma 3.5(a)**: `χτ(ω^x) = χτ(x)` for every `x < Ω₁` (`τ ∈ E`). -/
theorem chi_opow {x : Ordinal.{0}} (hx : x < Ω 1) : chi Ω (ω ^ x) = chi Ω x := by
  rcases lt_trichotomy x (Ω 0) with h | rfl | h
  · have h' : ω ^ x < Ω 0 := by
      calc ω ^ x < ω ^ Ω 0 := (opow_lt_opow_iff_right one_lt_omega0).2 h
        _ = Ω 0 := hE
    rw [chi_of_lt h', chi_of_lt h]
  · rw [hE]
  by_cases hxe : ω ^ x = x
  · rw [hxe]
  have hd0 : ∀ {σ : Ordinal.{0}}, σ < Ω 1 → 0 + σ < thetaLimSup Ω (0 + 1) :=
    fun hσ => dom0_of_lt L hσ
  by_cases hC1 : ∃ δ : Ordinal.{0}, ∃ n : ℕ, ω ^ δ = δ ∧ Ω 0 < δ ∧ x = δ + n + 1
  · -- `x = (δ + n) + 1` with `δ ∈ E_{>τ}`: `ω^x = ϑτ(δ + n)` and both sides are `0`
    obtain ⟨δ, n, hδ, hτδ, rfl⟩ := hC1
    have hη1 : δ + n < Ω 1 := (lt_add_one _).trans hx
    have hδ1 : δ < Ω 1 := le_self_add.trans_lt hη1
    have hθ : thetaLim Ω 0 (0 + (δ + n)) = ω ^ (δ + n + 1) := by
      rw [zero_add, thetaLim_zero_eq_opow L _ hη1, log_Omega0_eps hE,
        expoT_of_tail ⟨δ, n, hδ, by rw [hE]; exact hτδ, rfl⟩]
    have hdown : IsSupPtAt Ω 0 0 (δ + n) ∨ logend (δ + n) = 0 := by
      cases n with
      | zero =>
        left; rw [Nat.cast_zero, add_zero]; exact isSupPt_of_eps L hE hδ hτδ hδ1
      | succ m =>
        right
        have hne : δ + ((m + 1 : ℕ) : Ordinal.{0}) ≠ 0 :=
          ((L.pos 0).trans (hτδ.trans_le le_self_add)).ne'
        rw [logend_eq_zero_iff_tEnd hne, Nat.cast_succ, ← add_assoc, tEnd_add _ one_ne_zero,
          tEnd_one]
    have hne : 0 + (δ + n) ≠ 0 := by
      rw [zero_add]; exact ((L.pos 0).trans (hτδ.trans_le le_self_add)).ne'
    rw [← hθ, chi_theta L (dvd_zero _) hη1 (hd0 hη1) (fun _ => hne), if_pos hdown,
      chi_of_lt (L.pos 0), chi_add L _ one_ne_zero, chi_one L hE]
  · -- otherwise `x = τ + η'` with `η'` not an epsilon tail, and `ω^x = ϑτ(η')`
    obtain ⟨η', hxη⟩ : ∃ η', Ω 0 + η' = x := ⟨_, Ordinal.add_sub_cancel_of_le h.le⟩
    have hη'0 : η' ≠ 0 := by
      rintro rfl; rw [add_zero] at hxη; exact h.ne hxη
    have hη'1 : η' < Ω 1 := (le_add_self.trans_eq hxη).trans_lt hx
    have hT : ¬ EpsTail (ω ^ Ω 0) η' := by
      rintro ⟨δ, n, hδ, hτδ, hη'eq⟩
      have hx' : x = δ + n := by
        rw [← hxη, hη'eq, ← add_assoc, epsTail_absorb hδ hτδ]
      cases n with
      | zero => exact hxe (by rw [hx', Nat.cast_zero, add_zero, hδ])
      | succ m =>
        exact hC1 ⟨δ, m, hδ, by rwa [hE] at hτδ, by rw [hx', Nat.cast_succ, add_assoc]⟩
    have hθ : thetaLim Ω 0 (0 + η') = ω ^ x := by
      rw [zero_add, thetaLim_zero_eq_opow L _ hη'1, log_Omega0_eps hE, expoT_of_not_tail hT, hxη]
    have hgoal : chi Ω (thetaLim Ω 0 (0 + η')) = chi Ω η' := by
      rw [chi_theta L (dvd_zero _) hη'1 (hd0 hη'1) (fun _ => by rwa [zero_add])]
      by_cases hc : IsSupPtAt Ω 0 0 η' ∨ logend η' = 0
      · rw [if_pos hc, chi_of_lt (L.pos 0)]
        rcases hc with hS | hl
        · exfalso
          obtain ⟨he, hτ⟩ := eps_of_isSupPt L hE hη'0 hη'1 hS
          exact hT ⟨η', 0, he, by rw [hE]; exact hτ, by rw [Nat.cast_zero, add_zero]⟩
        · rw [chi_tEnd L hη'0, (logend_eq_zero_iff_tEnd hη'0).1 hl, chi_one L hE]
      · rw [if_neg hc, zero_add]
    rw [← hθ, hgoal, ← hxη, chi_add L _ hη'0]

omit L hE in
/-- `ω^{logend(α)} = α` for principal `α ≠ 0`. -/
theorem opow_logend_of_principal {α : Ordinal.{0}} (hP : IsPrincipal (· + ·) α) (h0 : α ≠ 0) :
    ω ^ logend α = α := by
  rw [opow_logend h0]; exact tEnd_of_principal hP h0

omit hE in
/-- **Lemma 3.5(a)**, first value: `χτ(β + α) = χτ(α)` (for every `β`; `α ≠ 0` suffices). -/
theorem lemma_3_5a_add (β : Ordinal.{0}) {α : Ordinal.{0}} (hα : α ≠ 0) :
    chi Ω (β + α) = chi Ω α :=
  chi_add L β hα

/-- **Lemma 3.5(a)**: `χτ(logend(α)) = χτ(α)` for every principal `α ∈ (0, Ω₁)`. -/
theorem lemma_3_5a_logend {α : Ordinal.{0}} (hP : IsPrincipal (· + ·) α) (h0 : α ≠ 0)
    (hα1 : α < Ω 1) : chi Ω (logend α) = chi Ω α := by
  have he := opow_logend_of_principal hP h0
  have hl : logend α < Ω 1 := (right_le_opow _ one_lt_omega0).trans_lt (by rw [he]; exact hα1)
  conv_rhs => rw [← he]
  exact (chi_opow L hE hl).symm

/-- **Lemma 3.5(a)**: `χτ(ω^α) = χτ(α)` (every `α < Ω₁`). -/
theorem lemma_3_5a_opow {α : Ordinal.{0}} (hα1 : α < Ω 1) : chi Ω (ω ^ α) = chi Ω α :=
  chi_opow L hE hα1

/-- **Lemma 3.5(a)**: `χτ(β · α) = χτ(α)` for `β ∈ (0, Ω₁)` (Wilken: `β ∈ (0, τ^∞)`) and
principal `α ∈ (τ, Ω₁)`. -/
theorem lemma_3_5a_mul {α β : Ordinal.{0}} (hP : IsPrincipal (· + ·) α) (hτα : Ω 0 < α)
    (hα1 : α < Ω 1) (hβ0 : β ≠ 0) (hβ1 : β < Ω 1) : chi Ω (β * α) = chi Ω α := by
  have h0 : α ≠ 0 := ((L.pos 0).trans hτα).ne'
  obtain ⟨a, rfl⟩ : ∃ a, ω ^ a = α := ⟨logend α, opow_logend_of_principal hP h0⟩
  have ha1 : a < Ω 1 := (right_le_opow a one_lt_omega0).trans_lt hα1
  have hτa : Ω 0 < a := by
    have h' : ω ^ Ω 0 < ω ^ a := by rw [hE]; exact hτα
    exact (opow_lt_opow_iff_right one_lt_omega0).1 h'
  have ha : ω ≤ a := (omega0_le_Omega0 L hE).trans hτa.le
  have ha0 : a ≠ 0 := ((L.pos 0).trans hτa).ne'
  have hmul : β * ω ^ a = ω ^ (log ω β + a) := by
    apply le_antisymm
    · calc β * ω ^ a ≤ ω ^ Order.succ (log ω β) * ω ^ a :=
            mul_le_mul_left (lt_opow_succ_log_self one_lt_omega0 β).le _
        _ = ω ^ (log ω β + a) := by
            rw [← opow_add, Order.succ_eq_add_one, add_assoc, one_add_of_omega0_le ha]
    · calc ω ^ (log ω β + a) = ω ^ log ω β * ω ^ a := opow_add _ _ _
        _ ≤ β * ω ^ a := mul_le_mul_left (opow_log_le_self ω hβ0) _
  have hb1 : log ω β + a < Ω 1 :=
    L.principal 1 ((log_le_self ω β).trans_lt hβ1) ha1
  rw [hmul, chi_opow L hE hb1, chi_add L _ ha0, chi_opow L hE ha1]

/-- **Lemma 3.5(a)**: `χτ((1/β) · α) = χτ(α)` for principal `β ∈ (0, α)`, `α` principal below
`Ω₁`; here `(1/β) · α = α / β`, the unique `γ` with `β · γ = α`. -/
theorem lemma_3_5a_div {α β : Ordinal.{0}} (hPα : IsPrincipal (· + ·) α)
    (hPβ : IsPrincipal (· + ·) β) (hβ0 : β ≠ 0) (hβα : β < α) (hα1 : α < Ω 1) :
    chi Ω (α / β) = chi Ω α := by
  have hα0 : α ≠ 0 := ((pos_iff_ne_zero.2 hβ0).trans hβα).ne'
  obtain ⟨a, rfl⟩ : ∃ a, ω ^ a = α := ⟨logend α, opow_logend_of_principal hPα hα0⟩
  obtain ⟨b, rfl⟩ : ∃ b, ω ^ b = β := ⟨logend β, opow_logend_of_principal hPβ hβ0⟩
  have hba : b < a := (opow_lt_opow_iff_right one_lt_omega0).1 hβα
  have hsplit : ω ^ a = ω ^ b * ω ^ (a - b) := by
    rw [← opow_add, Ordinal.add_sub_cancel_of_le hba.le]
  have hab0 : a - b ≠ 0 := by
    rw [Ne, Ordinal.sub_eq_zero_iff_le]; exact not_le.2 hba
  have ha1 : a < Ω 1 := (right_le_opow a one_lt_omega0).trans_lt hα1
  have hd1 : a - b < Ω 1 := (Ordinal.sub_le_self a b).trans_lt ha1
  have hdiv : ω ^ a / ω ^ b = ω ^ (a - b) := by
    rw [hsplit, Ordinal.mul_div_cancel _ (opow_ne_zero _ omega0_ne_zero)]
  rw [hdiv, chi_opow L hE hd1, chi_opow L hE ha1]
  conv_rhs => rw [← Ordinal.add_sub_cancel_of_le hba.le]
  exact (chi_add L b hab0).symm

/-- **Lemma 3.5(a)**, the `(1/β)·α` value in left-division form: `β · γ = α` gives
`χτ(γ) = χτ(α)`. -/
theorem lemma_3_5a_leftDiv {α β γ : Ordinal.{0}} (hPα : IsPrincipal (· + ·) α)
    (hPβ : IsPrincipal (· + ·) β) (hβ0 : β ≠ 0) (hβα : β < α) (hα1 : α < Ω 1)
    (h : β * γ = α) : chi Ω γ = chi Ω α := by
  have hγ : γ = α / β := by rw [← h, Ordinal.mul_div_cancel _ hβ0]
  rw [hγ]
  exact lemma_3_5a_div L hE hPα hPβ hβ0 hβα hα1

end Lemma35

/-! ### Definition 3.11 (`̺τ`) and Lemma 3.12 -/

/-- The limit part `λ` of `x = λ + k` (`λ ∈ Lim₀`, `k < ω`). -/
noncomputable def limPart (x : Ordinal.{0}) : Ordinal.{0} := ω * (x / ω)

theorem limPart_add_mod (x : Ordinal.{0}) : limPart x + x % ω = x := div_add_mod x ω

theorem omega0_dvd_limPart (x : Ordinal.{0}) : ω ∣ limPart x := dvd_mul_right _ _

theorem split_lim_nat {lam : Ordinal.{0}} (k : ℕ) (hl : ω ∣ lam) :
    limPart (lam + k) = lam ∧ (lam + k) % ω = k := by
  obtain ⟨q, rfl⟩ := hl
  have hk : (k : Ordinal.{0}) < ω := natCast_lt_omega0 k
  constructor
  · unfold limPart
    rw [mul_add_div q omega0_ne_zero, div_eq_zero_of_lt hk, add_zero]
  · rw [mul_add_mod_self, mod_eq_of_lt hk]

/-- Every ordinal is `λ + k` with `ω ∣ λ` (`λ` limit or `0`) and `k : ℕ`. -/
theorem exists_lim_nat (x : Ordinal.{0}) : ∃ k : ℕ, x = limPart x + k := by
  obtain ⟨k, hk⟩ := lt_omega0.1 (mod_lt x omega0_ne_zero)
  exact ⟨k, by rw [← hk, limPart_add_mod]⟩

/-- **Definition 3.11** (= 3.9 of [17]): for `logend(α) = λ + k` (`λ ∈ Lim₀`, `k < ω`),
`̺τα := τ · (λ + (k ∸ χτ(λ)))`. -/
noncomputable def rhoOp (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  Ω 0 * (limPart (logend α) + (logend α % ω - (chi Ω (limPart (logend α)) : Ordinal.{0})))

/-- Definition 3.11 in Wilken's notation. -/
theorem rhoOp_eq {α lam : Ordinal.{0}} {k : ℕ} (hl : ω ∣ lam) (he : logend α = lam + k) :
    rhoOp Ω α = Ω 0 * (lam + ((k - chi Ω lam : ℕ) : Ordinal.{0})) := by
  obtain ⟨h1, h2⟩ := split_lim_nat k hl
  unfold rhoOp
  rw [he, h1, h2, natCast_sub]

/-- **Lemma 3.12** (= 3.10 of [17]), first claim: `̺τα ≤ τ · logend(α)`. -/
theorem lemma_3_12 (α : Ordinal.{0}) : rhoOp Ω α ≤ Ω 0 * logend α := by
  unfold rhoOp
  conv_rhs => rw [← limPart_add_mod (logend α)]
  gcongr
  exact Ordinal.sub_le_self _ _

/-- `τ · λ ≤ ̺τα`. -/
theorem Omega0_mul_limPart_le (α : Ordinal.{0}) : Ω 0 * limPart (logend α) ≤ rhoOp Ω α := by
  unfold rhoOp
  exact mul_le_mul_right le_self_add _

theorem rhoOp_of_logend_eq_zero {α : Ordinal.{0}} (h : logend α = 0) : rhoOp Ω α = 0 := by
  have := rhoOp_eq (Ω := Ω) (k := 0) (dvd_zero ω) (by rw [h, Nat.cast_zero, add_zero])
  rw [this, Nat.zero_sub, Nat.cast_zero, add_zero, mul_zero]

/-- If `χτ(λ) = 0`, Lemma 3.12 is an equality. -/
theorem rhoOp_of_chi_zero {α : Ordinal.{0}} (h : chi Ω (limPart (logend α)) = 0) :
    rhoOp Ω α = Ω 0 * logend α := by
  unfold rhoOp
  rw [h, Nat.cast_zero, Ordinal.sub_zero, limPart_add_mod]

/-- If `logend(α)` is `0` or a limit (`k = 0`), Lemma 3.12 is an equality. -/
theorem rhoOp_of_mod_zero {α : Ordinal.{0}} (h : logend α % ω = 0) :
    rhoOp Ω α = Ω 0 * logend α := by
  unfold rhoOp
  conv_rhs => rw [← limPart_add_mod (logend α)]
  rw [h, Ordinal.zero_sub]

/-- The exact gap in Lemma 3.12: either `̺τα = τ · logend(α)`, or `χτ(λ) = 1`, `k ≥ 1` and
`̺τα + τ = τ · logend(α)`. -/
theorem rhoOp_cases (α : Ordinal.{0}) :
    rhoOp Ω α = Ω 0 * logend α ∨
      (chi Ω (limPart (logend α)) = 1 ∧ logend α % ω ≠ 0 ∧
        rhoOp Ω α + Ω 0 = Ω 0 * logend α) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (chi_le_one (Ω := Ω) (limPart (logend α))) with
    hc | hc
  · exact Or.inl (rhoOp_of_chi_zero hc)
  obtain ⟨k, hk⟩ := exists_lim_nat (logend α)
  have he := rhoOp_eq (Ω := Ω) (omega0_dvd_limPart (logend α)) hk
  have hmod : logend α % ω = k := by
    conv_lhs => rw [hk]
    exact (split_lim_nat k (omega0_dvd_limPart _)).2
  cases k with
  | zero => exact Or.inl (rhoOp_of_mod_zero (by rw [hmod, Nat.cast_zero]))
  | succ m =>
    refine Or.inr ⟨hc, by rw [hmod]; exact_mod_cast Nat.succ_ne_zero m, ?_⟩
    rw [he, hc, Nat.add_sub_cancel, ← mul_add_one, add_assoc, ← Nat.cast_succ]
    exact congrArg (Ω 0 * ·) hk.symm

/-- Monotonicity in the finite part: same `λ`, `k ≤ k'` gives `̺τα ≤ ̺τα'`. -/
theorem rhoOp_mono_nat {α α' lam : Ordinal.{0}} {k k' : ℕ} (hl : ω ∣ lam)
    (he : logend α = lam + k) (he' : logend α' = lam + k') (hk : k ≤ k') :
    rhoOp Ω α ≤ rhoOp Ω α' := by
  rw [rhoOp_eq hl he, rhoOp_eq hl he']
  gcongr

/-- At a successor `logend(α) = λ + (k+1)` with `χτ(λ) = 1`: `̺τα = τ · (λ + k)`. -/
theorem rhoOp_succ_of_chi_one {α lam : Ordinal.{0}} {k : ℕ} (hl : ω ∣ lam)
    (he : logend α = lam + (k + 1 : ℕ)) (hc : chi Ω lam = 1) : rhoOp Ω α = Ω 0 * (lam + k) := by
  rw [rhoOp_eq hl he, hc, Nat.add_sub_cancel]

/-! ### Definition 3.15: the values at `τ^∞` -/

/-- **Definition 3.15**: `χτ(τ^∞) := 0`, `χτ` elsewhere. -/
noncomputable def chiExt (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) : ℕ := by
  classical
  exact if x = oneInf Ω then 0 else chi Ω x

/-- **Definition 3.15**: `̺τ_{τ^∞} := τ^∞`, `̺τ` elsewhere. -/
noncomputable def rhoExt (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if α = oneInf Ω then oneInf Ω else rhoOp Ω α

theorem chiExt_oneInf : chiExt Ω (oneInf Ω) = 0 := by unfold chiExt; rw [if_pos rfl]

theorem chiExt_of_ne {x : Ordinal.{0}} (h : x ≠ oneInf Ω) : chiExt Ω x = chi Ω x := by
  unfold chiExt; rw [if_neg h]

theorem rhoExt_oneInf : rhoExt Ω (oneInf Ω) = oneInf Ω := by unfold rhoExt; rw [if_pos rfl]

theorem rhoExt_of_ne {α : Ordinal.{0}} (h : α ≠ oneInf Ω) : rhoExt Ω α = rhoOp Ω α := by
  unfold rhoExt; rw [if_neg h]

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.principal_mul_succ_inj
#print axioms LogicUnity.CrossRepo.Wilken2021.tEnd_spec
#print axioms LogicUnity.CrossRepo.Wilken2021.exists_eq_tEnd_mul
#print axioms LogicUnity.CrossRepo.Wilken2021.tEnd_le
#print axioms LogicUnity.CrossRepo.Wilken2021.tEnd_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.tEnd_of_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.tEnd_one
#print axioms LogicUnity.CrossRepo.Wilken2021.principal_add_mul_absorb
#print axioms LogicUnity.CrossRepo.Wilken2021.tEnd_add
#print axioms LogicUnity.CrossRepo.Wilken2021.logend_eq_zero_iff_tEnd
#print axioms LogicUnity.CrossRepo.Wilken2021.thArg_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.isSupPtAt_zero_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.chiStep_of_le
#print axioms LogicUnity.CrossRepo.Wilken2021.chiStep_of_not_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.chiStep_down
#print axioms LogicUnity.CrossRepo.Wilken2021.chiStep_up
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_eq_one_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_eq_zero_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_le_one
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_add_chiDual
#print axioms LogicUnity.CrossRepo.Wilken2021.iterate_chiStep_of_le
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.chiDual_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.chiDual_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.chiHits_step
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_step
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_of_not_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega0_lt_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_thetaLim_down
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_thetaLim_up
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_tEnd
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_add
#print axioms LogicUnity.CrossRepo.Wilken2021.chiDown_zero_iff_zetaDeg
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_of_isTheta0
#print axioms LogicUnity.CrossRepo.Wilken2021.one_lt_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.omega0_le_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.log_Omega0_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_one
#print axioms LogicUnity.CrossRepo.Wilken2021.dom0_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.eps_of_isSupPt
#print axioms LogicUnity.CrossRepo.Wilken2021.isSupPt_of_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.chi_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_logend_of_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_add
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_logend
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_mul
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_div
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_leftDiv
#print axioms LogicUnity.CrossRepo.Wilken2021.limPart_add_mod
#print axioms LogicUnity.CrossRepo.Wilken2021.omega0_dvd_limPart
#print axioms LogicUnity.CrossRepo.Wilken2021.split_lim_nat
#print axioms LogicUnity.CrossRepo.Wilken2021.exists_lim_nat
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_12
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega0_mul_limPart_le
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_of_logend_eq_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_of_chi_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_of_mod_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_cases
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_mono_nat
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoOp_succ_of_chi_one
#print axioms LogicUnity.CrossRepo.Wilken2021.chiExt_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.chiExt_of_ne
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoExt_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.rhoExt_of_ne
