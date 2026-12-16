import LogicUnity.CrossRepo.Wilken2021FineLex

/-!
# Wilken 2021, §2.3: parameters, `Tτ[σ]`, and the base transformation `π_{σ,τ}` (Def 2.43, Lemma 2.44)

Clean-room, ordinal-only.  Two ladders `Ω` (`τ = Ω 0`) and `Ω'` (`σ = Ω' 0`) are fixed.

* `ParMem Ω p α`, `Par Ω α` — **Definition 2.23** `Parτ(α) = Subτ₀(α) ∩ τ`, semantically: parameters
  `0 < p < τ` are atomic (an ordinal below `τ` is *not* decomposed), ordinals `≥ τ` are decomposed
  along their normal form and along `α = ϑₖ(ζ)`.  Wilken's two examples of Remark 2.25.5 are
  `par_example_atom`, `par_example_sum` in `Wilken2021BaseAdd`.
* `TSub Ω σ α` — **Definition 2.43** `α ∈ Tτ[σ]`: `α ∈ Tτ` and `Parτ(α) ⊆ σ`.
* `BT Ω Ω' n α α'` — **Definition 2.43** `π_{σ,τ}(α) = α'` (with a derivation size `n`): the term of
  `α` with every `ϑₖ` of the `Ω`-system replaced by the `ϑₖ` of the `Ω'`-system.  Parameters below
  `min(τ, σ)` are fixed, normal-form sums `a + p` go to `a' + p'` (the rule also records
  `p' ∣ a'`, i.e. that the image is again a normal form), and `ϑₖ(ξ) ↦ ϑ'ₖ(ξ')`.
  `baseT Ω Ω' α` is the function `π_{σ,τ}`.
* `BT.facts`, `BT.dom` — images lie in `Tσ`, have the same `Ωₖ`-level and are principal iff the
  argument is.
* `BT.sub_fwd`, `BT.sub_bwd` — `Pₘ` (principal subterms in `[Ωₘ, Ωₘ₊₁)`) correspond under `π`.
* `BT.lt_iff` — **Lemma 2.44**, order part: `π` is strictly order preserving (and reflecting).
  The proof is by induction on the sum of derivation sizes, using Lemma 2.26 (W2's
  `thetaLim_lt_thetaLim_iff`) in both systems.  No agreement of the two ladders above level `0`
  is needed.  `BT.eq_iff`, `BT.unique`, `BT.inj`, `baseT_eq`.
* `BT.starLim` — `π(ξ*ₖ) = (π ξ)*ₖ` (Lemma 2.44, commutation with `*`).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Parameters and `Tτ[σ]` -/

/-- `ParMem Ω p α`: `p` is a parameter of the unique term of `α ∈ Tτ` (Def 2.23,
`Parτ(α) = Subτ₀(α) ∩ τ`).  Ordinals `0 < α < τ` are atomic. -/
inductive ParMem (Ω : ℕ → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} → Prop
  | atom {α : Ordinal.{0}} : α ≠ 0 → α < Ω 0 → ParMem Ω α α
  | summand {p α e : Ordinal.{0}} : Ω 0 ≤ α → Summand e α → ω ^ e < α → ParMem Ω p (ω ^ e) →
      ParMem Ω p α
  | app {p : Ordinal.{0}} {k : ℕ} {ζ : Ordinal.{0}} : ζ < thetaLimSup Ω (k + 1) → ParMem Ω p ζ →
      ParMem Ω p (thetaLim Ω k ζ)

/-- `Parτ(α)`. -/
def Par (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Set Ordinal.{0} := {p | ParMem Ω p α}

/-- **Definition 2.43**: `Tτ[σ] = {α ∈ Tτ | Parτ(α) ⊆ σ}`. -/
def TSub (Ω : ℕ → Ordinal.{0}) (σ α : Ordinal.{0}) : Prop :=
  TLim Ω 0 α ∧ ∀ p ∈ Par Ω α, p < σ

/-- **Definition 2.43**, the base transformation `π_{σ,τ}` (`τ = Ω 0`, `σ = Ω' 0`), as a
relation with derivation size: `BT Ω Ω' n α α'` says `π(α) = α'`. -/
inductive BT (Ω Ω' : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0} → Ordinal.{0} → Prop
  | par {ξ : Ordinal.{0}} : ξ < Ω 0 → ξ < Ω' 0 → BT Ω Ω' 0 ξ ξ
  | add {n m : ℕ} {a p a' p' : Ordinal.{0}} : Ω 0 ≤ a + p → IsPrincipal (· + ·) p → p ≠ 0 →
      p ∣ a → a ≠ 0 → BT Ω Ω' n a a' → BT Ω Ω' m p p' → p' ∣ a' →
      BT Ω Ω' (n + m + 1) (a + p) (a' + p')
  | theta {n k : ℕ} {ξ ξ' : Ordinal.{0}} : ξ < thetaLimSup Ω (k + 1) → BT Ω Ω' n ξ ξ' →
      BT Ω Ω' (n + 1) (thetaLim Ω k ξ) (thetaLim Ω' k ξ')

/-- The function `π_{σ,τ}` (junk `0` outside its domain). -/
noncomputable def baseT (Ω Ω' : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ α' n, BT Ω Ω' n α α' then Classical.choose h else 0

/-! ### Ordinal arithmetic -/

theorem add_lt_principal_iff {a b c : Ordinal.{0}} (hc : IsPrincipal (· + ·) c) :
    a + b < c ↔ a < c ∧ b < c :=
  ⟨fun h => ⟨le_self_add.trans_lt h, le_add_self.trans_lt h⟩, fun h => hc h.1 h.2⟩

theorem not_principal_add {a p : Ordinal.{0}} (_ha : a ≠ 0) (hp : p ≠ 0) (hpa : p ≤ a) :
    ¬ IsPrincipal (· + ·) (a + p) := by
  intro h
  have h1 : a < a + p := lt_add_of_pos_right a (pos_iff_ne_zero.2 hp)
  exact lt_irrefl _ (h h1 (hpa.trans_lt h1))

theorem summand_add_opow (x g : Ordinal.{0}) : Summand g (x + ω ^ g) := by
  unfold Summand
  rw [add_mod_opow_succ ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl))]
  exact le_add_self

/-- The summands of a principal `p` are summands of `x + p`. -/
theorem summand_lift_end {x p e : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0)
    (he : Summand e p) : Summand e (x + p) := by
  obtain ⟨g, rfl⟩ := principal_eq_opow hP h0
  rw [eq_of_summand_opow he]
  exact summand_add_opow x g

/-- A principal `x` against a normal form `β = b + q`: `x < β ↔ x ≤ b` and `β < x ↔ b < x`. -/
theorem lt_split_iff {x b q β : Ordinal.{0}} (hx : IsPrincipal (· + ·) x) (hs : IsLastSplit b q β)
    (hb : b ≠ 0) : (x < β ↔ x ≤ b) ∧ (β < x ↔ b < x) := by
  have hqb : q ≤ b := le_of_dvd hb hs.2.2.2
  have hq0 : 0 < q := pos_iff_ne_zero.2 hs.2.2.1
  rw [hs.1]
  refine ⟨⟨fun h => ?_, fun h => h.trans_lt (lt_add_of_pos_right b hq0)⟩,
    ⟨fun h => le_self_add.trans_lt h, fun h => hx h (hqb.trans_lt h)⟩⟩
  by_contra hc
  have hc' : b < x := not_le.1 hc
  exact lt_irrefl _ ((hx hc' (hqb.trans_lt hc')).trans h)

theorem add_lt_add_of_lt_principal {a p b q : Ordinal.{0}} (hq : IsPrincipal (· + ·) q)
    (hpq : p < q) : a + p < b + q ↔ a < b + q := by
  refine ⟨fun h => le_self_add.trans_lt h, fun h => ?_⟩
  rcases lt_or_ge a b with hab | hab
  · have e := Ordinal.add_sub_cancel_of_le hab.le
    calc a + p < a + ((b - a) + q) := (add_lt_add_iff_left a).2 (hpq.trans_le le_add_self)
      _ = b + q := by rw [← add_assoc, e]
  · have e := Ordinal.add_sub_cancel_of_le hab
    have hu : a - b < q := by
      have : b + (a - b) < b + q := by rw [e]; exact h
      exact (add_lt_add_iff_left b).1 this
    calc a + p = b + ((a - b) + p) := by rw [← add_assoc, e]
      _ < b + q := (add_lt_add_iff_left b).2 (hq hu hpq)

/-- Comparison of two normal forms `α = a + p`, `β = b + q` through their last summands. -/
theorem cmp_split {a p α b q β : Ordinal.{0}} (ha : IsLastSplit a p α) (hb : IsLastSplit b q β) :
    α < β ↔ (p = q ∧ a < b) ∨ (p < q ∧ a < β) ∨ (q < p ∧ α ≤ b) := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · have key : α < β ↔ a < β := by
      rw [ha.1, hb.1]; exact add_lt_add_of_lt_principal hb.2.1 hpq
    rw [key]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨hpq, h⟩)
    · rintro (⟨e, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd e hpq.ne
      · exact h
      · exact absurd h (lt_asymm hpq)
  · have key : α < β ↔ a < b := by
      rw [ha.1, hb.1]
      constructor
      · intro h
        by_contra hc
        exact (not_lt.2 (add_le_add (not_lt.1 hc) (le_refl p))) h
      · intro h
        exact (dvd_add_le ha.2.2.2 hb.2.2.2 h).trans_lt
          (lt_add_of_pos_right b (pos_iff_ne_zero.2 ha.2.2.1))
    rw [key]
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
  · have hba : β < α ↔ b < α := by
      rw [ha.1, hb.1]; exact add_lt_add_of_lt_principal ha.2.1 hpq
    have hne : α ≠ β := fun e => by
      subst e; exact hpq.ne (ha.unique hb).2.symm
    have key : α < β ↔ α ≤ b := by
      rw [← not_lt, ← hba]
      exact ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h) hne⟩
    rw [key]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨hpq, h⟩)
    · rintro (⟨e, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd e.symm hpq.ne
      · exact absurd h (lt_asymm hpq)
      · exact h

theorem eq_iff_of_lt_iff {x y x' y' : Ordinal.{0}} (h1 : x < y ↔ x' < y') (h2 : y < x ↔ y' < x') :
    x = y ↔ x' = y' := by
  constructor
  · intro e; subst e
    exact le_antisymm (not_lt.1 fun h => lt_irrefl x (h2.2 h)) (not_lt.1 fun h => lt_irrefl x (h1.2 h))
  · intro e; subst e
    exact le_antisymm (not_lt.1 fun h => lt_irrefl x' (h2.1 h)) (not_lt.1 fun h => lt_irrefl x' (h1.1 h))

/-! ### One-ladder lemmas -/

section OneLadder

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

theorem TLim_mono {i : ℕ} {x : Ordinal.{0}} (h : TLim Ω i x) : ∀ i', i ≤ i' → TLim Ω i' x := by
  induction h with
  | lowΩ hx => exact fun i' hi => TLim.lowΩ (hx.trans_le (L.strictMono.monotone hi))
  | add _ _ ih₁ ih₂ => exact fun i' hi => TLim.add (ih₁ i' hi) (ih₂ i' hi)
  | @high k ξ hik hξ _ ih =>
    intro i' hi
    by_cases hk : i' ≤ k
    · exact TLim.high hk hξ (ih i' hi)
    · have hd : ξ < thetaLimSup Ω (k + 1) :=
        (lt_thetaLimSup_iff_TLim L).2 ⟨ih (k + 1) (by omega), hξ⟩
      exact TLim.lowΩ ((thetaLim_lt L hd).trans_le (L.strictMono.monotone (by omega)))

theorem lt_Omega_iff_of_level {k j : ℕ} {x : Ordinal.{0}} (h1 : Ω k ≤ x) (h2 : x < Ω (k + 1)) :
    x < Ω j ↔ k < j := by
  constructor
  · intro h
    by_contra hjk
    exact absurd ((L.strictMono.monotone (not_lt.1 hjk)).trans h1) (not_le.2 h)
  · intro h
    exact h2.trans_le (L.strictMono.monotone (by omega))

theorem Omega0_le_thetaLim (k : ℕ) (ξ : Ordinal.{0}) : Ω 0 ≤ thetaLim Ω k ξ :=
  (L.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_thetaLim L k ξ)

/-- `ξ*ₖ < γ` iff every element of `Pₖ(ξ)` is below `γ` (`γ > 0`). -/
theorem starLim_lt_iff' {k : ℕ} {ξ γ : Ordinal.{0}} (hξ : TLim Ω (k + 1) ξ) (hγ : 0 < γ) :
    starLim Ω k ξ < γ ↔ ∀ β ∈ PSet Ω (k + 1) k ξ, β < γ := by
  have hG := starLim_isGreatest L hξ
  constructor
  · intro h β hβ; exact (hG.2 (Or.inr hβ)).trans_lt h
  · intro h
    rcases hG.1 with e | hm
    · rw [e]; exact hγ
    · exact h _ hm

/-- `γ ≤ ξ*ₖ` iff some element of `Pₖ(ξ)` is at least `γ` (`γ > 0`). -/
theorem le_starLim_iff' {k : ℕ} {ξ γ : Ordinal.{0}} (hξ : TLim Ω (k + 1) ξ) (hγ : 0 < γ) :
    γ ≤ starLim Ω k ξ ↔ ∃ β ∈ PSet Ω (k + 1) k ξ, γ ≤ β := by
  have hG := starLim_isGreatest L hξ
  constructor
  · intro h
    rcases hG.1 with e | hm
    · rw [e] at h; exact absurd h (not_le.2 hγ)
    · exact ⟨_, hm, h⟩
  · rintro ⟨β, hβ, h⟩; exact h.trans (hG.2 (Or.inr hβ))

end OneLadder

/-! ### The base transformation -/

section Base

variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
include L L'

/-- Invariants of `π` that need no comparison: `π(α) ∈ Tσ`, same `Ωₖ`-level, parameters fixed,
`0 ↦ 0`, principal iff principal. -/
theorem BT.facts {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') :
    TLim Ω 0 α ∧ TLim Ω' 0 α' ∧ (∀ k, α < Ω k ↔ α' < Ω' k) ∧ (α < Ω 0 → α' = α) ∧
      (α = 0 ↔ α' = 0) ∧ (IsPrincipal (· + ·) α ↔ IsPrincipal (· + ·) α') := by
  induction h with
  | @par ξ hξ hξ' =>
    exact ⟨TLim.lowΩ hξ, TLim.lowΩ hξ', fun k => iff_of_true
      (hξ.trans_le (L.strictMono.monotone (Nat.zero_le k)))
      (hξ'.trans_le (L'.strictMono.monotone (Nat.zero_le k))), fun _ => rfl, Iff.rfl, Iff.rfl⟩
  | @add n m a p a' p' hτ hP hp0 hdvd ha0 _ _ hd' iha ihp =>
    obtain ⟨haT, haT', halvl, -, ha0', -⟩ := iha
    obtain ⟨hpT, hpT', hplvl, -, hp0', -⟩ := ihp
    have hpa : p ≤ a := le_of_dvd ha0 hdvd
    have ha'0 : a' ≠ 0 := fun e => ha0 (ha0'.2 e)
    have hp'0 : p' ≠ 0 := fun e => hp0 (hp0'.2 e)
    have hp'a' : p' ≤ a' := le_of_dvd ha'0 hd'
    refine ⟨TLim.add haT hpT, TLim.add haT' hpT', fun k => ?_, fun h => absurd hτ (not_le.2 h),
      iff_of_false (fun e => hp0 (le_antisymm (le_add_self.trans_eq e) zero_le))
        (fun e => hp'0 (le_antisymm (le_add_self.trans_eq e) zero_le)),
      iff_of_false (not_principal_add ha0 hp0 hpa) (not_principal_add ha'0 hp'0 hp'a')⟩
    rw [add_lt_principal_iff (L.principal k), add_lt_principal_iff (L'.principal k), halvl k,
      hplvl k]
  | @theta n k ξ ξ' hξd _ ih =>
    obtain ⟨hξT, hξT', hξlvl, -, -, -⟩ := ih
    have hξ2 : ξ < Ω (k + 2) := ((lt_thetaLimSup_iff_TLim L).1 hξd).2
    have hξ'2 : ξ' < Ω' (k + 2) := (hξlvl (k + 2)).1 hξ2
    have hξ'd : ξ' < thetaLimSup Ω' (k + 1) :=
      (lt_thetaLimSup_iff_TLim L').2 ⟨TLim_mono L' hξT' (k + 1) (Nat.zero_le _), hξ'2⟩
    refine ⟨TLim.high (Nat.zero_le k) hξ2 hξT, TLim.high (Nat.zero_le k) hξ'2 hξT', fun j => ?_,
      fun h => absurd h (not_lt.2 (Omega0_le_thetaLim L k ξ)),
      iff_of_false (thetaLim_pos L k ξ).ne' (thetaLim_pos L' k ξ').ne',
      iff_of_true (thetaLim_principal L k ξ) (thetaLim_principal L' k ξ')⟩
    rw [lt_Omega_iff_of_level L (Omega_le_thetaLim L k ξ) (thetaLim_lt L hξd),
      lt_Omega_iff_of_level L' (Omega_le_thetaLim L' k ξ') (thetaLim_lt L' hξ'd)]

/-- `π` maps the domain of `ϑₖ` into the domain of `ϑ'ₖ`. -/
theorem BT.dom {n k : ℕ} {ξ ξ' : Ordinal.{0}} (h : BT Ω Ω' n ξ ξ')
    (hξd : ξ < thetaLimSup Ω (k + 1)) : ξ' < thetaLimSup Ω' (k + 1) := by
  obtain ⟨-, hξT', hξlvl, -, -, -⟩ := h.facts L L'
  exact (lt_thetaLimSup_iff_TLim L').2 ⟨TLim_mono L' hξT' (k + 1) (Nat.zero_le _),
    (hξlvl (k + 2)).1 ((lt_thetaLimSup_iff_TLim L).1 hξd).2⟩

theorem BT.window {n m : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') :
    (IsPrincipal (· + ·) α ∧ Ω m ≤ α ∧ α < Ω (m + 1)) ↔
      (IsPrincipal (· + ·) α' ∧ Ω' m ≤ α' ∧ α' < Ω' (m + 1)) := by
  obtain ⟨-, -, hlvl, -, -, hpr⟩ := h.facts L L'
  rw [hpr, ← not_lt, ← not_lt, hlvl m, hlvl (m + 1)]

theorem BT.ge_Omega0 {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') (hα : Ω 0 ≤ α) :
    Ω' 0 ≤ α' :=
  not_lt.1 fun h' => (not_lt.2 hα) (((h.facts L L').2.2.1 0).2 h')

/-- `π` maps `Pₘ`-elements (principal `Subⱼ`-subterms in `[Ωₘ, Ωₘ₊₁)`) to `Pₘ`-elements. -/
theorem BT.sub_fwd {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') {j m : ℕ} :
    ∀ {β}, β ∈ PSet Ω j m α → ∃ i ≤ n, ∃ β', BT Ω Ω' i β β' ∧ β' ∈ PSet Ω' j m α' := by
  induction h with
  | @par ξ hξ _ =>
    intro β hβ
    exfalso
    have h1 := Sub.le_of_lt_Omega L hβ.1 (hξ.trans_le (L.strictMono.monotone (Nat.zero_le j)))
    exact absurd hβ.2.2.1
      (not_le.2 (h1.trans_lt (hξ.trans_le (L.strictMono.monotone (Nat.zero_le m)))))
  | @add n₁ m₁ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    intro β hβ
    have hpf := hp.facts L L'
    have hP' : IsPrincipal (· + ·) p' := hpf.2.2.2.2.2.1 hP
    have hp'0 : p' ≠ 0 := fun e => hp0 (hpf.2.2.2.2.1.2 e)
    rcases Sub.add_cases L hβ.1 with e | hs | hs
    · subst e
      have hd := BT.add hτ hP hp0 hdvd ha0 ha hp hd'
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L L').1 hβ.2⟩
    · obtain ⟨i, hi, β', hbt, hβ'⟩ := iha ⟨hs, hβ.2⟩
      refine ⟨i, by omega, β', hbt, Sub.of_summands_subset L'
        (fun e he => summand_add_of_dvd hP' hp'0 hd' he) hβ'.1 hβ'.2.1
        ((L'.pos m).trans_le hβ'.2.2.1).ne', hβ'.2⟩
    · obtain ⟨i, hi, β', hbt, hβ'⟩ := ihp ⟨hs, hβ.2⟩
      refine ⟨i, by omega, β', hbt, Sub.of_summands_subset L'
        (fun e he => summand_lift_end hP' hp'0 he) hβ'.1 hβ'.2.1
        ((L'.pos m).trans_le hβ'.2.2.1).ne', hβ'.2⟩
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    intro β hβ
    rcases Sub.app_cases L hβ.1 hξd with e | ⟨hjk, hs⟩
    · subst e
      have hd := BT.theta hξd hξ
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L L').1 hβ.2⟩
    · obtain ⟨i, hi, β', hbt, hβ'⟩ := ih ⟨hs, hβ.2⟩
      exact ⟨i, by omega, β', hbt, Sub.app hjk (hξ.dom L L' hξd) hβ'.1, hβ'.2⟩

/-- Every `Pₘ`-element of `π(α)` is the image of a `Pₘ`-element of `α`. -/
theorem BT.sub_bwd {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') {j m : ℕ} :
    ∀ {β'}, β' ∈ PSet Ω' j m α' → ∃ i ≤ n, ∃ β, BT Ω Ω' i β β' ∧ β ∈ PSet Ω j m α := by
  induction h with
  | @par ξ _ hξ' =>
    intro β' hβ'
    exfalso
    have h1 := Sub.le_of_lt_Omega L' hβ'.1 (hξ'.trans_le (L'.strictMono.monotone (Nat.zero_le j)))
    exact absurd hβ'.2.2.1
      (not_le.2 (h1.trans_lt (hξ'.trans_le (L'.strictMono.monotone (Nat.zero_le m)))))
  | @add n₁ m₁ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    intro β' hβ'
    rcases Sub.add_cases L' hβ'.1 with e | hs | hs
    · subst e
      have hd := BT.add hτ hP hp0 hdvd ha0 ha hp hd'
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L L').2 hβ'.2⟩
    · obtain ⟨i, hi, β, hbt, hβ⟩ := iha ⟨hs, hβ'.2⟩
      refine ⟨i, by omega, β, hbt, Sub.of_summands_subset L
        (fun e he => summand_add_of_dvd hP hp0 hdvd he) hβ.1 hβ.2.1
        ((L.pos m).trans_le hβ.2.2.1).ne', hβ.2⟩
    · obtain ⟨i, hi, β, hbt, hβ⟩ := ihp ⟨hs, hβ'.2⟩
      refine ⟨i, by omega, β, hbt, Sub.of_summands_subset L
        (fun e he => summand_lift_end hP hp0 he) hβ.1 hβ.2.1
        ((L.pos m).trans_le hβ.2.2.1).ne', hβ.2⟩
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    intro β' hβ'
    rcases Sub.app_cases L' hβ'.1 (hξ.dom L L' hξd) with e | ⟨hjk, hs⟩
    · subst e
      have hd := BT.theta hξd hξ
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L L').2 hβ'.2⟩
    · obtain ⟨i, hi, β, hbt, hβ⟩ := ih ⟨hs, hβ'.2⟩
      exact ⟨i, by omega, β, hbt, Sub.app hjk hξd hβ.1, hβ.2⟩

/-- **Lemma 2.44** (order part, = 5.3 of [55]): `π_{σ,τ}` preserves and reflects `<`.
Induction on the sum of the derivation sizes. -/
theorem BT.lt_iff_aux : ∀ N i j, i + j = N → ∀ {α α' β β' : Ordinal.{0}},
    BT Ω Ω' i α α' → BT Ω Ω' j β β' → (α < β ↔ α' < β') := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH => ?_
  intro i j hN α α' β β' hα hβ
  have IH' : ∀ {i' j' : ℕ}, i' + j' < N → ∀ {x x' y y' : Ordinal.{0}},
      BT Ω Ω' i' x x' → BT Ω Ω' j' y y' → (x < y ↔ x' < y') :=
    fun h => IH _ h _ _ rfl
  have hαf := hα.facts L L'
  have hβf := hβ.facts L L'
  rcases lt_or_ge α (Ω 0) with hατ | hατ
  · have e := hαf.2.2.2.1 hατ
    have hα' : α < Ω' 0 := e ▸ (hαf.2.2.1 0).1 hατ
    rcases lt_or_ge β (Ω 0) with hβτ | hβτ
    · rw [e, hβf.2.2.2.1 hβτ]
    · rw [e]
      exact iff_of_true (hατ.trans_le hβτ) (hα'.trans_le (hβ.ge_Omega0 L L' hβτ))
  rcases lt_or_ge β (Ω 0) with hβτ | hβτ
  · have e := hβf.2.2.2.1 hβτ
    have hβ' : β < Ω' 0 := e ▸ (hβf.2.2.1 0).1 hβτ
    rw [e]
    exact iff_of_false (not_lt.2 (hβτ.le.trans hατ))
      (not_lt.2 (hβ'.le.trans (hα.ge_Omega0 L L' hατ)))
  cases hα with
  | par hx => exact absurd hατ (not_le.2 hx)
  | @add n₁ m₁ a p a' p' hτa hP hp0 hdvd ha0 ha hp hd' =>
    have hpf := hp.facts L L'
    have hsa : IsLastSplit a p (a + p) := ⟨rfl, hP, hp0, hdvd⟩
    have hsa' : IsLastSplit a' p' (a' + p') :=
      ⟨rfl, hpf.2.2.2.2.2.1 hP, fun e => hp0 (hpf.2.2.2.2.1.2 e), hd'⟩
    have ha'0 : a' ≠ 0 := fun e => ha0 ((ha.facts L L').2.2.2.2.1.2 e)
    have hαd := BT.add hτa hP hp0 hdvd ha0 ha hp hd'
    cases hβ with
    | par hy => exact absurd hβτ (not_le.2 hy)
    | @add n₂ m₂ b q b' q' hτb hQ hq0 hdvdb hb0 hb hq hdb' =>
      have hqf := hq.facts L L'
      have hsb : IsLastSplit b q (b + q) := ⟨rfl, hQ, hq0, hdvdb⟩
      have hsb' : IsLastSplit b' q' (b' + q') :=
        ⟨rfl, hqf.2.2.2.2.2.1 hQ, fun e => hq0 (hqf.2.2.2.2.1.2 e), hdb'⟩
      have hβd := BT.add hτb hQ hq0 hdvdb hb0 hb hq hdb'
      rw [cmp_split hsa hsb, cmp_split hsa' hsb']
      have h1 := IH' (by omega) hp hq
      have h2 := IH' (by omega) hq hp
      have h3 := eq_iff_of_lt_iff h1 h2
      have h4 := IH' (by omega) ha hb
      have h5 := IH' (by omega) ha hβd
      have h6 := IH' (by omega) hb hαd
      refine or_congr (and_congr h3 h4) (or_congr (and_congr h1 h5) (and_congr h2 ?_))
      rw [← not_lt, ← not_lt]
      exact not_congr h6
    | @theta n₂ l ζ ζ' hζd hζ =>
      rw [(lt_split_iff (thetaLim_principal L l ζ) hsa ha0).2,
        (lt_split_iff (thetaLim_principal L' l ζ') hsa' ha'0).2]
      exact IH' (by omega) ha (BT.theta hζd hζ)
  | @theta n₁ k ξ ξ' hξd hξ =>
    have hξ'd := hξ.dom L L' hξd
    cases hβ with
    | par hy => exact absurd hβτ (not_le.2 hy)
    | @add n₂ m₂ b q b' q' hτb hQ hq0 hdvdb hb0 hb hq hdb' =>
      have hqf := hq.facts L L'
      have hsb : IsLastSplit b q (b + q) := ⟨rfl, hQ, hq0, hdvdb⟩
      have hsb' : IsLastSplit b' q' (b' + q') :=
        ⟨rfl, hqf.2.2.2.2.2.1 hQ, fun e => hq0 (hqf.2.2.2.2.1.2 e), hdb'⟩
      have hb'0 : b' ≠ 0 := fun e => hb0 ((hb.facts L L').2.2.2.2.1.2 e)
      rw [(lt_split_iff (thetaLim_principal L k ξ) hsb hb0).1,
        (lt_split_iff (thetaLim_principal L' k ξ') hsb' hb'0).1, ← not_lt, ← not_lt]
      exact not_congr (IH' (by omega) hb (BT.theta hξd hξ))
    | @theta n₂ l ζ ζ' hζd hζ =>
      have hζ'd := hζ.dom L L' hζd
      rcases lt_trichotomy k l with hkl | rfl | hkl
      · exact iff_of_true
          ((thetaLim_lt L hξd).trans_le ((L.strictMono.monotone (show k + 1 ≤ l by omega)).trans
            (Omega_le_thetaLim L l ζ)))
          ((thetaLim_lt L' hξ'd).trans_le ((L'.strictMono.monotone (show k + 1 ≤ l by omega)).trans
            (Omega_le_thetaLim L' l ζ')))
      · have hξT := ((lt_thetaLimSup_iff_TLim L).1 hξd).1
        have hζT := ((lt_thetaLimSup_iff_TLim L).1 hζd).1
        have hξ'T := ((lt_thetaLimSup_iff_TLim L').1 hξ'd).1
        have hζ'T := ((lt_thetaLimSup_iff_TLim L').1 hζ'd).1
        rw [thetaLim_lt_thetaLim_iff L hξd hζd, thetaLim_lt_thetaLim_iff L' hξ'd hζ'd]
        have e1 : ξ < ζ ↔ ξ' < ζ' := IH' (by omega) hξ hζ
        have e2 : starLim Ω k ξ < thetaLim Ω k ζ ↔ starLim Ω' k ξ' < thetaLim Ω' k ζ' := by
          rw [starLim_lt_iff' L hξT (thetaLim_pos L k ζ), starLim_lt_iff' L' hξ'T (thetaLim_pos L' k ζ')]
          constructor
          · intro H β' hβ'
            obtain ⟨i, hi, β, hbt, hβ⟩ := hξ.sub_bwd L L' hβ'
            exact (IH' (by omega) hbt (BT.theta hζd hζ)).1 (H β hβ)
          · intro H β hβ
            obtain ⟨i, hi, β', hbt, hβ'⟩ := hξ.sub_fwd L L' hβ
            exact (IH' (by omega) hbt (BT.theta hζd hζ)).2 (H β' hβ')
        have e3 : thetaLim Ω k ξ ≤ starLim Ω k ζ ↔ thetaLim Ω' k ξ' ≤ starLim Ω' k ζ' := by
          rw [le_starLim_iff' L hζT (thetaLim_pos L k ξ), le_starLim_iff' L' hζ'T (thetaLim_pos L' k ξ')]
          constructor
          · rintro ⟨β, hβ, hle⟩
            obtain ⟨i, hi, β', hbt, hβ'⟩ := hζ.sub_fwd L L' hβ
            exact ⟨β', hβ', not_lt.1 fun h' =>
              (not_lt.2 hle) ((IH' (by omega) hbt (BT.theta hξd hξ)).2 h')⟩
          · rintro ⟨β', hβ', hle⟩
            obtain ⟨i, hi, β, hbt, hβ⟩ := hζ.sub_bwd L L' hβ'
            exact ⟨β, hβ, not_lt.1 fun h' =>
              (not_lt.2 hle) ((IH' (by omega) hbt (BT.theta hξd hξ)).1 h')⟩
        rw [e1, e2, e3]
      · exact iff_of_false
          (not_lt.2 ((thetaLim_lt L hζd).le.trans ((L.strictMono.monotone
            (show l + 1 ≤ k by omega)).trans (Omega_le_thetaLim L k ξ))))
          (not_lt.2 ((thetaLim_lt L' hζ'd).le.trans ((L'.strictMono.monotone
            (show l + 1 ≤ k by omega)).trans (Omega_le_thetaLim L' k ξ'))))

/-- **Lemma 2.44**, order part: `α < β ↔ π(α) < π(β)`. -/
theorem BT.lt_iff {i j : ℕ} {α α' β β' : Ordinal.{0}} (hα : BT Ω Ω' i α α')
    (hβ : BT Ω Ω' j β β') : α < β ↔ α' < β' :=
  BT.lt_iff_aux L L' _ i j rfl hα hβ

theorem BT.le_iff {i j : ℕ} {α α' β β' : Ordinal.{0}} (hα : BT Ω Ω' i α α')
    (hβ : BT Ω Ω' j β β') : α ≤ β ↔ α' ≤ β' := by
  rw [← not_lt, ← not_lt, hβ.lt_iff L L' hα]

theorem BT.eq_iff {i j : ℕ} {α α' β β' : Ordinal.{0}} (hα : BT Ω Ω' i α α')
    (hβ : BT Ω Ω' j β β') : α = β ↔ α' = β' :=
  eq_iff_of_lt_iff (hα.lt_iff L L' hβ) (hβ.lt_iff L L' hα)

/-- `π` is a function. -/
theorem BT.unique {i j : ℕ} {α α' α'' : Ordinal.{0}} (h1 : BT Ω Ω' i α α')
    (h2 : BT Ω Ω' j α α'') : α' = α'' := (h1.eq_iff L L' h2).1 rfl

/-- `π` is injective. -/
theorem BT.inj {i j : ℕ} {α β α' : Ordinal.{0}} (h1 : BT Ω Ω' i α α') (h2 : BT Ω Ω' j β α') :
    α = β := (h1.eq_iff L L' h2).2 rfl

theorem baseT_eq {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') : baseT Ω Ω' α = α' := by
  have hex : ∃ α' n, BT Ω Ω' n α α' := ⟨α', n, h⟩
  unfold baseT
  rw [dif_pos hex]
  obtain ⟨m, hm⟩ := Classical.choose_spec hex
  exact hm.unique L L' h

/-- **Lemma 2.44**, commutation with `*ₖ`: `π(ξ*ₖ) = (π ξ)*ₖ` (both `0`, or related by `π`). -/
theorem BT.star_comm {n k : ℕ} {ξ ξ' : Ordinal.{0}} (h : BT Ω Ω' n ξ ξ')
    (hξd : ξ < thetaLimSup Ω (k + 1)) :
    (starLim Ω k ξ = 0 ∧ starLim Ω' k ξ' = 0) ∨
      ∃ i ≤ n, BT Ω Ω' i (starLim Ω k ξ) (starLim Ω' k ξ') := by
  have hξT := ((lt_thetaLimSup_iff_TLim L).1 hξd).1
  have hξ'T := ((lt_thetaLimSup_iff_TLim L').1 (h.dom L L' hξd)).1
  have hG := starLim_isGreatest L hξT
  have hG' := starLim_isGreatest L' hξ'T
  rcases hG.1 with e | hm
  · left
    refine ⟨e, ?_⟩
    rcases hG'.1 with e' | hm'
    · exact e'
    · obtain ⟨i, -, β, -, hβ⟩ := h.sub_bwd L L' hm'
      have := hG.2 (Or.inr hβ)
      rw [e] at this
      exact absurd ((L.pos k).trans_le hβ.2.2.1) (not_lt.2 this)
  · right
    obtain ⟨i, hi, s', hbt, hs'⟩ := h.sub_fwd L L' hm
    refine ⟨i, hi, ?_⟩
    have hle : s' ≤ starLim Ω' k ξ' := hG'.2 (Or.inr hs')
    rcases hG'.1 with e' | hm'
    · rw [e'] at hle
      exact absurd ((L'.pos k).trans_le hs'.2.2.1) (not_lt.2 hle)
    · obtain ⟨i', -, t, ht, htm⟩ := h.sub_bwd L L' hm'
      have h1 : t ≤ starLim Ω k ξ := hG.2 (Or.inr htm)
      have h2 : starLim Ω' k ξ' ≤ s' := (ht.le_iff L L' hbt).1 h1
      rw [le_antisymm h2 hle]
      exact hbt

end Base

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.add_lt_principal_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.not_principal_add
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_add_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_lift_end
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_split_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.add_lt_add_of_lt_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.cmp_split
#print axioms LogicUnity.CrossRepo.Wilken2021.eq_iff_of_lt_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_mono
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_Omega_iff_of_level
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega0_le_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_lt_iff'
#print axioms LogicUnity.CrossRepo.Wilken2021.le_starLim_iff'
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.facts
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.dom
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.window
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.ge_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.sub_fwd
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.sub_bwd
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.lt_iff_aux
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.lt_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.le_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.eq_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.unique
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.inj
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.star_comm
