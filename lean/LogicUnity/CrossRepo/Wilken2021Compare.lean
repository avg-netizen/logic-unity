import LogicUnity.CrossRepo.Wilken2021Theta

/-!
# Wilken 2021, §2.1.1: normal forms, hull segments and the comparison of `ϑⁿₘ`-terms

Clean-room, ordinal-only continuation of `Wilken2021Theta`.  Everything is proved
*semantically* (no term syntax): the parameter set `Pⁿₘ(ξ)` of Definition 2.9 is replaced by
the semantic `star Ω n m ξ` (the least `δ` with `ξ ∈ Cⁿₘ(0, δ+1)`), which plays exactly the
role of Wilken's `ξ*ⁿₘ = max((Pⁿₘ(ξ) \ Ωₘ) ∪ {0})` in Lemmas 2.10 and 2.11.

Proved (from `Ladder Ω`; axioms `propext, Classical.choice, Quot.sound`):
* `Hull.of_subset` — Lemma 2.2(a);
* `Summand`, `summand_add`, `of_summands`, `summand_mem`, `mem_of_summands` — Lemma 2.3(c):
  `ξ ∈ Cⁿₘ(α, β)` iff all additive-normal-form summands `ω^e` of `ξ` are;
* `Hull.principal_cases` — an additive principal hull element is a parameter or a `ϑ`-value;
* `lift`, `theta_lt_of_Tp` — Corollary 2.8 / Lemma 2.7: every hull element (for `β ≤ Ωₘ₊₁`) lies
  in `Tⁿₖ₊₁ = Cⁿₖ(0, Ωₖ₊₁)` for all `m ≤ k < n`, hence is collapsed;
* `Tp_iff_T` — Corollary 2.8: `Cⁿₘ(0, Ωₘ₊₁) = Tⁿₘ₊₁ = Cⁿₘ₊₁(Ωₘ₊₃, 0)`;
* `hull_closed` — Lemma 2.11(b): `Cⁿₘ(α, β) ∩ Ωₘ₊₁` is an initial segment (`β < Ωₘ₊₁`);
* `theta_sub` — `ϑⁿₘ(ζ) ⊆ Cⁿₘ(ζ, η)` whenever `ζ ∈ Cⁿₘ(ζ, η)`, `η < Ωₘ₊₁`;
* `theta_injective`, `theta_lt_theta_iff` — Lemma 2.10(d), injectivity and comparison in hull form;
* `mem_iff_star` (2.10(b)), `star_lt_theta` (2.10(c)), `theta_lt_theta_iff_star` (2.10(d) in
  Wilken's exact form), `hull_star_eq` (2.11(a)).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Lemma 2.2(a) -/

namespace Hull

variable {Ω : ℕ → Ordinal.{0}} {n m : ℕ} {H : ℕ → Ordinal.{0} → Ordinal.{0}}
  {g : Ordinal.{0} → Ordinal.{0}} {α β δ x : Ordinal.{0}}

/-- Lemma 2.2(a): if `δ ⊆ Cⁿₘ(α, β)` then `Cⁿₘ(α, δ) ⊆ Cⁿₘ(α, β)`. -/
theorem of_subset (hδ : ∀ y < δ, Hull Ω n m H g α β y) (h : Hull Ω n m H g α δ x) :
    Hull Ω n m H g α β x := by
  induction h with
  | lowΩ h => exact lowΩ h
  | lowβ h => exact hδ _ h
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂
  | high hk hn hξ _ ih => exact high hk hn hξ ih
  | self hξ _ ih => exact self hξ ih

/-- An additively principal hull element is a parameter or a value of a hull function. -/
theorem principal_cases (h : Hull Ω n m H g α β x) (hx : IsPrincipal (· + ·) x) :
    x < Ω m ∨ x < β ∨
      (∃ k ξ, m < k ∧ k < n ∧ ξ < Ω (k + 2) ∧ Hull Ω n m H g α β ξ ∧ x = H k ξ) ∨
      (∃ ξ < α, Hull Ω n m H g α β ξ ∧ x = g ξ) := by
  induction h with
  | lowΩ h => exact Or.inl h
  | lowβ h => exact Or.inr (Or.inl h)
  | @add a b _ _ iha ihb =>
    rcases (le_add_self : b ≤ a + b).lt_or_eq with hb | hb
    · have ha : a = a + b := le_antisymm le_self_add
        (not_lt.1 fun h => lt_irrefl _ (hx h hb))
      rw [← ha] at hx ⊢
      exact iha hx
    · rw [← hb] at hx ⊢
      exact ihb hx
  | high hk hn hξ hm _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hk, hn, hξ, hm, rfl⟩))
  | self hξ hm _ => exact Or.inr (Or.inr (Or.inr ⟨_, hξ, hm, rfl⟩))

end Hull

/-! ### Additive normal form summands (Lemma 2.3(c)) -/

theorem not_lt_zero0 (x : Ordinal.{0}) : ¬ x < 0 := (zero_le : (0 : Ordinal.{0}) ≤ x).not_gt

/-- `ω^e` is a summand of the additive normal form of `x`. -/
def Summand (e x : Ordinal.{0}) : Prop := ω ^ e ≤ x % ω ^ (e + 1)

theorem summand_le {e x : Ordinal.{0}} (h : Summand e x) : ω ^ e ≤ x :=
  h.trans (mod_le _ _)

theorem summand_add {e a b : Ordinal.{0}} (h : Summand e (a + b)) : Summand e a ∨ Summand e b := by
  unfold Summand at *
  have hq0 : ω ^ (e + 1) ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have ha := div_add_mod a (ω ^ (e + 1))
  by_cases hb : b < ω ^ (e + 1)
  · have hsum : a % ω ^ (e + 1) + b < ω ^ (e + 1) :=
      isPrincipal_add_omega0_opow (e + 1) (mod_lt a hq0) hb
    have key : (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
      calc (a + b) % ω ^ (e + 1)
          = (ω ^ (e + 1) * (a / ω ^ (e + 1)) + (a % ω ^ (e + 1) + b)) % ω ^ (e + 1) := by
            rw [← add_assoc, ha]
        _ = a % ω ^ (e + 1) + b := by rw [mul_add_mod_self, mod_eq_of_lt hsum]
    rw [key] at h
    by_cases hbe : ω ^ e ≤ b
    · right; rwa [mod_eq_of_lt hb]
    · left
      by_contra hae
      exact (not_lt.2 h) (isPrincipal_add_omega0_opow e (not_le.1 hae) (not_le.1 hbe))
  · replace hb := not_lt.1 hb
    right
    have key : (a + b) % ω ^ (e + 1) = b % ω ^ (e + 1) := by
      calc (a + b) % ω ^ (e + 1)
          = (ω ^ (e + 1) * (a / ω ^ (e + 1)) + (a % ω ^ (e + 1) + b)) % ω ^ (e + 1) := by
            rw [← add_assoc, ha]
        _ = b % ω ^ (e + 1) := by
            rw [add_of_omega0_opow_le (mod_lt a hq0) hb, mul_add_mod_self]
    rwa [key] at h

theorem summand_opow_self (e : Ordinal.{0}) : Summand e (ω ^ e) := by
  unfold Summand
  rw [mod_eq_of_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl))]

theorem eq_of_summand_opow {e f : Ordinal.{0}} (h : Summand e (ω ^ f)) : e = f := by
  unfold Summand at h
  rcases lt_or_ge f (e + 1) with hf | hf
  · rw [mod_eq_of_lt ((opow_lt_opow_iff_right one_lt_omega0).2 hf)] at h
    exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 h) (Order.lt_add_one_iff.1 hf)
  · have hdvd : ω ^ (e + 1) ∣ ω ^ f :=
      ⟨ω ^ (f - (e + 1)), by rw [← opow_add, Ordinal.add_sub_cancel_of_le hf]⟩
    rw [dvd_iff_mod_eq_zero.1 hdvd] at h
    exact absurd h (not_le.2 (opow_pos _ omega0_pos))

/-- The only summand of an additive principal number is itself. -/
theorem summand_principal {e v : Ordinal.{0}} (hv : IsPrincipal (· + ·) v) (h : Summand e v) :
    ω ^ e = v := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hv with rfl | ⟨f, rfl⟩
  · exact absurd (summand_le h) (not_le.2 (opow_pos _ omega0_pos))
  · exact congrArg _ (eq_of_summand_opow h)

/-- Reconstruction: a set closed under `+` and containing `0` contains every ordinal all of
whose normal-form summands it contains. -/
theorem of_summands (G : Ordinal.{0} → Prop) (h0 : G 0) (hadd : ∀ a b, G a → G b → G (a + b))
    (x : Ordinal.{0}) (hx : ∀ e, Summand e x → G (ω ^ e)) : G x := by
  revert hx
  refine WellFoundedLT.induction
    (motive := fun x => (∀ e, Summand e x → G (ω ^ e)) → G x) x ?_
  intro x IH hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact h0
  have hle : ω ^ log ω x ≤ x := opow_log_le_self ω hx0
  have hlt : x < ω ^ (log ω x + 1) := by
    simpa [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 x
  have hpos : (0 : Ordinal) < ω ^ log ω x := opow_pos _ omega0_pos
  have hdecomp := div_add_mod x (ω ^ log ω x)
  obtain ⟨k, hk⟩ := lt_omega0.1 (div_opow_log_lt x one_lt_omega0)
  have hr : x % ω ^ log ω x < ω ^ log ω x := mod_lt x hpos.ne'
  have hGe : G (ω ^ log ω x) := hx _ (by unfold Summand; rw [mod_eq_of_lt hlt]; exact hle)
  have hGk : ∀ j : ℕ, G (ω ^ log ω x * j) := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih => rw [Nat.cast_succ, mul_add_one]; exact hadd _ _ ih hGe
  have hGr : G (x % ω ^ log ω x) := by
    refine IH _ (hr.trans_le hle) fun f hf => hx f ?_
    have hfe : f < log ω x :=
      (opow_lt_opow_iff_right one_lt_omega0).1 ((summand_le hf).trans_lt hr)
    unfold Summand at hf ⊢
    have hdvd : ω ^ (f + 1) ∣ ω ^ log ω x :=
      ⟨ω ^ (log ω x - (f + 1)), by
        rw [← opow_add, Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hfe)]⟩
    rwa [← mod_mod_of_dvd x hdvd]
  rw [← hdecomp, hk]
  exact hadd _ _ (hGk k) hGr

/-! ### Lemma 2.3(c) and the basic structure of the hulls `Cⁿₘ(α, β)` -/

variable {Ω : ℕ → Ordinal.{0}}

theorem Ladder.isSuccLimit (L : Ladder Ω) (m : ℕ) : Order.IsSuccLimit (Ω (m + 1)) := by
  rw [← L.card_ord m]
  exact Cardinal.isSuccLimit_ord (L.aleph0_lt m).le

/-- `Tⁿₘ₊₁`, in the form `Cⁿₘ(0, Ωₘ₊₁)` of Corollary 2.8. -/
def Tp (Ω : ℕ → Ordinal.{0}) (n m : ℕ) : Ordinal.{0} → Prop := C Ω n m 0 (Ω (m + 1))

/-- Definition 2.5: `Tⁿₘ := Cⁿₘ(Ωₘ₊₂, 0)`. -/
def T (Ω : ℕ → Ordinal.{0}) (n m : ℕ) : Ordinal.{0} → Prop := C Ω n m (Ω (m + 2)) 0

section Structure

variable (L : Ladder Ω)
include L

/-- Lemma 2.3(c), `⇒`: every normal-form summand of a hull element is in the hull. -/
theorem summand_mem {n m : ℕ} (hm : m < n) {α β x : Ordinal.{0}} (h : C Ω n m α β x) :
    ∀ e, Summand e x → C Ω n m α β (ω ^ e) := by
  induction h with
  | lowΩ hx => exact fun e he => Hull.lowΩ ((summand_le he).trans_lt hx)
  | lowβ hx => exact fun e he => Hull.lowβ ((summand_le he).trans_lt hx)
  | add _ _ ih₁ ih₂ => exact fun e he => (summand_add he).elim (ih₁ e) (ih₂ e)
  | high hk hkn hξ hmem _ =>
    intro e he
    rw [summand_principal (theta_principal hkn L) he]
    exact Hull.high hk hkn hξ hmem
  | self hξ hmem _ =>
    intro e he
    rw [summand_principal (theta_principal hm L) he]
    exact Hull.self hξ hmem

/-- Lemma 2.3(c), `⇐`. -/
theorem mem_of_summands {n m : ℕ} {α β x : Ordinal.{0}}
    (h : ∀ e, Summand e x → C Ω n m α β (ω ^ e)) : C Ω n m α β x :=
  of_summands (C Ω n m α β) (Hull.zero_mem L) (fun _ _ => Hull.add) x h

/-- Lemma 2.7 for `Tⁿₖ₊₁ = Cⁿₖ(0, Ωₖ₊₁)`: its elements are collapsed by `ϑⁿₖ`. -/
theorem theta_lt_of_Tp {N k : ℕ} (hk : k < N) {ξ : Ordinal.{0}} (h : Tp Ω N k ξ) :
    theta Ω N k ξ < Ω (k + 1) := by
  obtain ⟨η, hη, hξ⟩ := Hull.exists_lt_of_isSuccLimit_beta (L.isSuccLimit k) h
  exact theta_lt_of_mem hk L hη (hξ.mono zero_le le_rfl)

/-- Every element of `Cⁿₘ(α, β)` (`β ≤ Ωₘ₊₁`) lies in `Tⁿₖ₊₁ = Cⁿₖ(0, Ωₖ₊₁)` for `m ≤ k < n`
(Corollary 2.8 and its iterate `Tⁿₘ₊₁ ⊆ Tⁿₖ₊₁`). -/
theorem lift {N m k : ℕ} (hmk : m ≤ k) (hk : k < N) {α β x : Ordinal.{0}}
    (hβ : β ≤ Ω (m + 1)) (h : C Ω N m α β x) : Tp Ω N k x := by
  have hmono : ∀ {i j : ℕ}, i ≤ j → Ω i ≤ Ω j := fun h => L.strictMono.monotone h
  unfold Tp
  induction h with
  | lowΩ hx => exact Hull.lowβ (hx.trans_le (hmono (by omega)))
  | lowβ hx => exact Hull.lowβ (hx.trans_le (hβ.trans (hmono (by omega))))
  | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
  | @high j ξ hj hjN hξ _ ih =>
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact Hull.lowβ ((theta_le hjN).trans_lt
        ((hmono (by omega : j + 1 ≤ k)).trans_lt (L.lt_succ k)))
    · exact Hull.lowβ (theta_lt_of_Tp L hjN ih)
    · exact Hull.high hjk hjN hξ ih
  | self _ _ ih =>
    rcases hmk.lt_or_eq with hmk' | rfl
    · exact Hull.lowβ ((theta_le (by omega)).trans_lt
        ((hmono (by omega : m + 1 ≤ k)).trans_lt (L.lt_succ k)))
    · exact Hull.lowβ (theta_lt_of_Tp L hk ih)

/-- In the top system level `m = n - 1` every element of `Tⁿₙ = Cⁿₙ₋₁(0, Ωₙ)` is below `Ωₙ`. -/
theorem Tp_top_lt {n m : ℕ} (hmn : m + 1 = n) {x : Ordinal.{0}} (h : Tp Ω n m x) :
    x < Ω (m + 1) := by
  unfold Tp at h
  induction h with
  | lowΩ hx => exact hx.trans (L.lt_succ m)
  | lowβ hx => exact hx
  | add _ _ ih₁ ih₂ => exact L.principal (m + 1) ih₁ ih₂
  | high hk hkn _ _ _ => omega
  | self hξ _ _ => exact absurd hξ (not_lt_zero0 _)

end Structure

/-- Corollary 2.8: `Cⁿₘ(0, Ωₘ₊₁) = Tⁿₘ₊₁ (= Cⁿₘ₊₁(Ωₘ₊₃, 0))` for `m + 1 < n`. -/
theorem Tp_iff_T (L : Ladder Ω) {n m : ℕ} (hmn : m + 1 < n) {x : Ordinal.{0}} :
    Tp Ω n m x ↔ T Ω n (m + 1) x := by
  unfold Tp T
  constructor
  · intro h
    induction h with
    | lowΩ hx => exact Hull.lowΩ (hx.trans (L.lt_succ m))
    | lowβ hx => exact Hull.lowΩ hx
    | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
    | @high k ξ hk hkn hξ _ ih =>
      rcases (Nat.succ_le_of_lt hk).lt_or_eq with hk' | rfl
      · exact Hull.high hk' hkn hξ ih
      · exact Hull.self (by simpa using hξ) ih
    | self hξ _ _ => exact absurd hξ (not_lt_zero0 _)
  · intro h
    induction h with
    | lowΩ hx => exact Hull.lowβ hx
    | lowβ hx => exact absurd hx (not_lt_zero0 _)
    | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
    | high hk hkn hξ _ ih => exact Hull.high (by omega) hkn hξ ih
    | self hξ _ ih => exact Hull.high (Nat.lt_succ_self m) hmn (by simpa using hξ) ih

/-! ### Lemma 2.11(b): the hulls are initial segments below `Ωₘ₊₁` -/

/-- For a predicate that is downward closed below `B`, the least non-member below `B` is the
order type of its part below `B`. -/
theorem lt_sInf_iff_of_closed {P : Ordinal.{0} → Prop} {B : Ordinal.{0}}
    (hcl : ∀ x, P x → x < B → ∀ y < x, P y) {y : Ordinal.{0}} :
    y < sInf {x | ¬ (P x ∧ x < B)} ↔ P y ∧ y < B := by
  constructor
  · intro hy
    have := notMem_of_lt_csInf' hy
    simp only [Set.mem_setOf_eq, not_not] at this
    exact this
  · intro hy
    by_contra hle
    have hne : ({x | ¬ (P x ∧ x < B)} : Set Ordinal.{0}).Nonempty :=
      ⟨B, fun h => lt_irrefl _ h.2⟩
    have hmem := csInf_mem hne
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · exact hmem ⟨hcl y hy.1 hy.2 _ hlt, hlt.trans hy.2⟩
    · exact hmem (by rw [heq]; exact hy)

/-- The order type of `Cⁿₘ(α, β) ∩ Ωₘ₊₁` (an ordinal by Lemma 2.11(b)). -/
noncomputable def rho (Ω : ℕ → Ordinal.{0}) (n m : ℕ) (α β : Ordinal.{0}) : Ordinal.{0} :=
  sInf {x | ¬ (C Ω n m α β x ∧ x < Ω (m + 1))}

/-- Semantic `ξ*ⁿₘ` (Definition 2.9): the least `δ` with `ξ ∈ Cⁿₘ(0, δ + 1)`.  For
`ξ ∈ Tⁿₘ₊₁` this is `0` if `ξ` needs no parameter `≥ Ωₘ` and otherwise the largest such
parameter, i.e. Wilken's `max((Pⁿₘ(ξ) \ Ωₘ) ∪ {0})`. -/
noncomputable def star (Ω : ℕ → Ordinal.{0}) (n m : ℕ) (ξ : Ordinal.{0}) : Ordinal.{0} :=
  sInf {δ | C Ω n m 0 (δ + 1) ξ}

section Closed

variable {n m : ℕ} (hm : m < n) (L : Ladder Ω)
include hm L

theorem closure_bound {ζ η : Ordinal.{0}}
    (hcl : ∀ x, C Ω n m ζ η x → x < Ω (m + 1) → ∀ y < x, C Ω n m ζ η y)
    (hη : η < Ω (m + 1)) (hmem : C Ω n m ζ η ζ) : ∀ y < theta Ω n m ζ, C Ω n m ζ η y := by
  have key : ∀ y, y < sInf {x | ¬ (C Ω n m ζ η x ∧ x < Ω (m + 1))} ↔
      C Ω n m ζ η y ∧ y < Ω (m + 1) := fun y => lt_sInf_iff_of_closed hcl
  obtain ⟨γ, hγ, hbound⟩ := Hull.exists_bound (n := n) (H := theta Ω n) (g := theta Ω n m)
    (α := ζ) L hη
  have hρΩ : sInf {x | ¬ (C Ω n m ζ η x ∧ x < Ω (m + 1))} < Ω (m + 1) := by
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) hγ
    exact lt_irrefl γ (hbound γ ((key γ).1 h).1 ((key γ).1 h).2)
  have hηρ : η ≤ sInf {x | ¬ (C Ω n m ζ η x ∧ x < Ω (m + 1))} :=
    le_of_forall_lt fun y hy => (key y).2 ⟨Hull.lowβ hy, hy.trans hη⟩
  have hcand : Candidate Ω n m (theta Ω n) (theta Ω n m) ζ
      (sInf {x | ¬ (C Ω n m ζ η x ∧ x < Ω (m + 1))}) :=
    ⟨hρΩ, fun x hx hxΩ => (key x).2 ⟨Hull.of_subset (fun y hy => ((key y).1 hy).1) hx, hxΩ⟩,
      hmem.mono le_rfl hηρ⟩
  intro y hy
  exact ((key y).1 (hy.trans_le (theta_le_of_candidate hm hcand))).1

/-- **Lemma 2.11(b)**: for `β < Ωₘ₊₁`, `Cⁿₘ(α, β) ∩ Ωₘ₊₁` is an initial segment of the
ordinals.  Proof by induction on `α`, and inside on the hull, carrying the invariant that each
element `x` can be generated as `x ∈ Cⁿₘ(ξ₀, η)` for *any* bound `ξ₀`, from parameters
`η ⊆ Cⁿₘ(α, β)`. -/
theorem hull_closed (α : Ordinal.{0}) : ∀ β, β < Ω (m + 1) → ∀ x, C Ω n m α β x →
    x < Ω (m + 1) → ∀ y < x, C Ω n m α β y := by
  refine WellFoundedLT.induction (motive := fun α => ∀ β, β < Ω (m + 1) → ∀ x,
    C Ω n m α β x → x < Ω (m + 1) → ∀ y < x, C Ω n m α β y) α ?_
  intro α IHα β hβ
  have main : ∀ x, C Ω n m α β x → (x < Ω (m + 1) → ∀ y < x, C Ω n m α β y) ∧
      ∀ ξ₀, ∃ η < Ω (m + 1), (∀ y < η, C Ω n m α β y) ∧ C Ω n m ξ₀ η x := by
    intro x hx
    induction hx with
    | lowΩ hx =>
      exact ⟨fun _ y hy => Hull.lowΩ (hy.trans hx), fun ξ₀ =>
        ⟨0, L.pos _, fun y hy => absurd hy (not_lt_zero0 _), Hull.lowΩ hx⟩⟩
    | lowβ hx =>
      exact ⟨fun _ y hy => Hull.lowβ (hy.trans hx), fun ξ₀ =>
        ⟨β, hβ, fun y hy => Hull.lowβ hy, Hull.lowβ hx⟩⟩
    | @add a b ha _ iha ihb =>
      refine ⟨fun hxΩ y hy => ?_, fun ξ₀ => ?_⟩
      · by_cases hya : y < a
        · exact iha.1 (lt_of_le_of_lt le_self_add hxΩ) y hya
        · have hay : a ≤ y := not_lt.1 hya
          have hb0 : 0 < b := by
            rcases eq_or_ne b 0 with rfl | h
            · rw [add_zero] at hy; exact absurd hy hya
            · exact pos_iff_ne_zero.2 h
          have hsub : y - a < b := sub_lt_of_lt_add hy hb0
          have := Hull.add ha (ihb.1 (lt_of_le_of_lt le_add_self hxΩ) _ hsub)
          rwa [Ordinal.add_sub_cancel_of_le hay] at this
      · obtain ⟨η₁, hη₁, hs₁, m₁⟩ := iha.2 ξ₀
        obtain ⟨η₂, hη₂, hs₂, m₂⟩ := ihb.2 ξ₀
        refine ⟨max η₁ η₂, max_lt hη₁ hη₂, fun y hy => ?_,
          Hull.add (m₁.mono le_rfl (le_max_left _ _)) (m₂.mono le_rfl (le_max_right _ _))⟩
        rcases lt_max_iff.1 hy with h | h
        · exact hs₁ y h
        · exact hs₂ y h
    | high hk hkn hξ _ ih =>
      refine ⟨fun hxΩ => absurd hxΩ (not_lt.2 (Omega_succ_le_theta_high L hk hkn _)),
        fun ξ₀ => ?_⟩
      obtain ⟨η, hη, hs, hm'⟩ := ih.2 ξ₀
      exact ⟨η, hη, hs, Hull.high hk hkn hξ hm'⟩
    | @self ζ hζα hmem ih =>
      obtain ⟨η, hη, hs, hζ⟩ := ih.2 ζ
      have hcoll : theta Ω n m ζ < Ω (m + 1) := theta_lt_of_mem hm L hη hζ
      have inv1 : ∀ y < theta Ω n m ζ, C Ω n m α β y := fun y hy =>
        Hull.of_subset hs ((closure_bound hm L (IHα ζ hζα η hη) hη hζ y hy).mono hζα.le le_rfl)
      refine ⟨fun _ => inv1, fun ξ₀ => ?_⟩
      by_cases hζ₀ : ζ < ξ₀
      · obtain ⟨η', hη', hs', hm'⟩ := ih.2 ξ₀
        exact ⟨η', hη', hs', Hull.self hζ₀ hm'⟩
      · refine ⟨theta Ω n m ζ + 1, L.add_one_lt hcoll, fun y hy => ?_,
          Hull.lowβ (Order.lt_add_one_iff.2 le_rfl)⟩
        rcases (Order.lt_add_one_iff.1 hy).lt_or_eq with h | h
        · exact inv1 y h
        · rw [h]; exact Hull.self hζα hmem
  exact fun x hx => (main x hx).1

/-- `ϑⁿₘ(ζ) ⊆ Cⁿₘ(ζ, η)` whenever `ζ ∈ Cⁿₘ(ζ, η)` and `η < Ωₘ₊₁`: `ϑⁿₘ(ζ)` is the least
closure point above the parameters needed for `ζ` (semantic form of Lemma 2.11(a)). -/
theorem theta_sub {ζ η : Ordinal.{0}} (hη : η < Ω (m + 1)) (hmem : C Ω n m ζ η ζ) :
    ∀ y < theta Ω n m ζ, C Ω n m ζ η y :=
  closure_bound hm L (hull_closed hm L ζ η hη) hη hmem

theorem lt_rho_iff {α β y : Ordinal.{0}} (hβ : β < Ω (m + 1)) :
    y < rho Ω n m α β ↔ C Ω n m α β y ∧ y < Ω (m + 1) :=
  lt_sInf_iff_of_closed (hull_closed hm L α β hβ)

theorem le_rho {α β : Ordinal.{0}} (hβ : β < Ω (m + 1)) : β ≤ rho Ω n m α β :=
  le_of_forall_lt fun _ hy => (lt_rho_iff hm L hβ).2 ⟨Hull.lowβ hy, hy.trans hβ⟩

omit hm L in
theorem rho_le {α β : Ordinal.{0}} : rho Ω n m α β ≤ Ω (m + 1) :=
  csInf_le' fun h => lt_irrefl _ h.2

/-- A hull `Cⁿₘ(α, β)` lies inside the parameter hull `Cⁿₘ(0, δ)` for every `δ ≥ β` that bounds
its part below `Ωₘ₊₁`: the values `ϑⁿₘ(ξ)` it adds are collapsed, hence parameters. -/
theorem mem_param_hull {α β δ x : Ordinal.{0}} (hβδ : β ≤ δ) (hβ : β ≤ Ω (m + 1))
    (hδ : ∀ y, C Ω n m α β y → y < Ω (m + 1) → y < δ) (h : C Ω n m α β x) :
    C Ω n m 0 δ x := by
  induction h with
  | lowΩ hx => exact Hull.lowΩ hx
  | lowβ hx => exact Hull.lowβ (hx.trans_le hβδ)
  | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
  | high hk hkn hξ _ ih => exact Hull.high hk hkn hξ ih
  | self hξ hmem _ =>
    exact Hull.lowβ (hδ _ (Hull.self hξ hmem) (theta_lt_of_Tp L hm (lift L le_rfl hm hβ hmem)))

/-! ### Lemma 2.10: injectivity and comparison -/

omit L in
/-- Lemma 2.10(d), hull form: for `α < γ`, both collapsed,
`ϑⁿₘ(α) < ϑⁿₘ(γ) ↔ α ∈ Cⁿₘ(γ, ϑⁿₘ(γ))`. -/
theorem theta_lt_theta_iff {α γ : Ordinal.{0}} (hαγ : α < γ)
    (hα : theta Ω n m α < Ω (m + 1)) (hγ : theta Ω n m γ < Ω (m + 1)) :
    theta Ω n m α < theta Ω n m γ ↔ C Ω n m γ (theta Ω n m γ) α :=
  ⟨fun h => (self_mem hm hα).mono hαγ.le h.le, fun h => theta_lt_theta hm hαγ hγ h hα⟩

omit L in
/-- Lemma 2.10(d), first sentence: `ϑⁿₘ` is injective on collapsed arguments. -/
theorem theta_injective {α γ : Ordinal.{0}} (hα : theta Ω n m α < Ω (m + 1))
    (hγ : theta Ω n m γ < Ω (m + 1)) (h : theta Ω n m α = theta Ω n m γ) : α = γ := by
  rcases lt_trichotomy α γ with hαγ | hαγ | hαγ
  · exact absurd h ((theta_lt_theta_iff hm hαγ hα hγ).2
      ((self_mem hm hα).mono hαγ.le h.le)).ne
  · exact hαγ
  · exact absurd h.symm ((theta_lt_theta_iff hm hαγ hγ hα).2
      ((self_mem hm hγ).mono hαγ.le h.ge)).ne

/-! ### The semantic `ξ*ⁿₘ` and Lemmas 2.10(b, c, d), 2.11(a) in Wilken's form -/

omit hm in
theorem exists_star {ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ) :
    ∃ δ < Ω (m + 1), C Ω n m 0 (δ + 1) ξ := by
  obtain ⟨δ, hδ, h⟩ := Hull.exists_lt_of_isSuccLimit_beta (L.isSuccLimit m) hξ
  exact ⟨δ, hδ, h.mono le_rfl (Order.lt_add_one_iff.2 le_rfl).le⟩

omit hm in
theorem star_spec {ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ) : C Ω n m 0 (star Ω n m ξ + 1) ξ := by
  obtain ⟨δ, _, h⟩ := exists_star L hξ
  exact csInf_mem (s := {δ | C Ω n m 0 (δ + 1) ξ}) ⟨δ, h⟩

omit hm in
theorem star_lt {ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ) : star Ω n m ξ < Ω (m + 1) := by
  obtain ⟨δ, hδ, h⟩ := exists_star L hξ
  exact (csInf_le' (s := {δ | C Ω n m 0 (δ + 1) ξ}) h).trans_lt hδ

/-- **Lemma 2.10(b)** (semantic `P`): for `ξ ∈ Tⁿₘ₊₁`,
`ξ ∈ Cⁿₘ(α, β) ↔ ξ*ⁿₘ ∈ Cⁿₘ(α, β)`. -/
theorem mem_iff_star {α β ξ : Ordinal.{0}} (hβ : β < Ω (m + 1)) (hξ : Tp Ω n m ξ) :
    C Ω n m α β ξ ↔ C Ω n m α β (star Ω n m ξ) := by
  constructor
  · intro h
    have hK : C Ω n m 0 (rho Ω n m α β) ξ :=
      mem_param_hull hm L (le_rho hm L hβ) hβ.le
        (fun y hy hyΩ => (lt_rho_iff hm L hβ).2 ⟨hy, hyΩ⟩) h
    have hpos : 0 < rho Ω n m α β := (lt_rho_iff hm L hβ).2 ⟨Hull.zero_mem L, L.pos _⟩
    obtain ⟨δ', hδ', hK'⟩ : ∃ δ' < rho Ω n m α β, C Ω n m 0 (δ' + 1) ξ := by
      rcases zero_or_succ_or_isSuccLimit (rho Ω n m α β) with h0 | ⟨δ', hδ'⟩ | hlim
      · exact absurd h0 hpos.ne'
      · refine ⟨δ', ?_, ?_⟩
        · rw [← hδ']; exact Order.lt_succ δ'
        · rw [← Order.succ_eq_add_one, hδ']; exact hK
      · obtain ⟨δ', hδ', h'⟩ := Hull.exists_lt_of_isSuccLimit_beta hlim hK
        exact ⟨δ', hδ', h'.mono le_rfl (Order.lt_add_one_iff.2 le_rfl).le⟩
    have hle : star Ω n m ξ ≤ δ' := csInf_le' (s := {δ | C Ω n m 0 (δ + 1) ξ}) hK'
    exact ((lt_rho_iff hm L hβ).1 (hle.trans_lt hδ')).1
  · intro h
    have hsub : ∀ y < star Ω n m ξ + 1, C Ω n m α β y := by
      intro y hy
      rcases (Order.lt_add_one_iff.1 hy).lt_or_eq with hy' | rfl
      · exact hull_closed hm L α β hβ _ h (star_lt L hξ) y hy'
      · exact h
    exact Hull.of_subset hsub ((star_spec L hξ).mono zero_le le_rfl)

/-- **Lemma 2.10(c)**: `α*ⁿₘ < ϑⁿₘ(α)` for `α ∈ Tⁿₘ₊₁`. -/
theorem star_lt_theta {α : Ordinal.{0}} (hα : Tp Ω n m α) : star Ω n m α < theta Ω n m α := by
  have hcoll := theta_lt_of_Tp L hm hα
  exact (lt_theta_iff hm hcoll).2
    ⟨(mem_iff_star hm L hcoll hα).1 (self_mem hm hcoll), star_lt L hα⟩

theorem lt_iff_star_lt {α γ : Ordinal.{0}} (hαγ : α < γ) (hα : Tp Ω n m α) (hγ : Tp Ω n m γ) :
    theta Ω n m α < theta Ω n m γ ↔ star Ω n m α < theta Ω n m γ := by
  have hα' := theta_lt_of_Tp L hm hα
  have hγ' := theta_lt_of_Tp L hm hγ
  rw [theta_lt_theta_iff hm hαγ hα' hγ', mem_iff_star hm L hγ' hα]
  exact ⟨fun h => (lt_theta_iff hm hγ').2 ⟨h, star_lt L hα⟩,
    fun h => ((lt_theta_iff hm hγ').1 h).1⟩

/-- **Lemma 2.10(d)** in Wilken's exact form: for `α, γ ∈ Tⁿₘ₊₁`,
`ϑⁿₘ(α) < ϑⁿₘ(γ) ↔ (α < γ ∧ α*ⁿₘ < ϑⁿₘ(γ)) ∨ ϑⁿₘ(α) ≤ γ*ⁿₘ`. -/
theorem theta_lt_theta_iff_star {α γ : Ordinal.{0}} (hα : Tp Ω n m α) (hγ : Tp Ω n m γ) :
    theta Ω n m α < theta Ω n m γ ↔
      (α < γ ∧ star Ω n m α < theta Ω n m γ) ∨ theta Ω n m α ≤ star Ω n m γ := by
  rcases lt_trichotomy α γ with h | rfl | h
  · constructor
    · intro h'; exact Or.inl ⟨h, (lt_iff_star_lt hm L h hα hγ).1 h'⟩
    · rintro (⟨_, h'⟩ | h')
      · exact (lt_iff_star_lt hm L h hα hγ).2 h'
      · exact h'.trans_lt (star_lt_theta hm L hγ)
  · constructor
    · intro h'; exact absurd h' (lt_irrefl _)
    · rintro (⟨h', _⟩ | h')
      · exact absurd h' (lt_irrefl _)
      · exact absurd h' (not_le.2 (star_lt_theta hm L hα))
  · constructor
    · intro h'
      right
      by_contra hc
      exact lt_asymm h' ((lt_iff_star_lt hm L h hγ hα).2 (not_le.1 hc))
    · rintro (⟨h', _⟩ | h')
      · exact absurd h' (lt_asymm h)
      · have hne : theta Ω n m α ≠ theta Ω n m γ := fun he =>
          h.ne' (theta_injective hm (theta_lt_of_Tp L hm hα) (theta_lt_of_Tp L hm hγ) he)
        refine lt_of_le_of_ne (not_lt.1 fun hc => ?_) hne
        exact absurd h' (not_le.2 ((lt_iff_star_lt hm L h hγ hα).1 hc))

/-- **Lemma 2.11(a)**: `Cⁿₘ(α, α*ⁿₘ + 1) = Cⁿₘ(α, ϑⁿₘ(α))` for `α ∈ Tⁿₘ₊₁`. -/
theorem hull_star_eq {α x : Ordinal.{0}} (hα : Tp Ω n m α) :
    C Ω n m α (star Ω n m α + 1) x ↔ C Ω n m α (theta Ω n m α) x := by
  constructor
  · exact fun h => h.mono le_rfl (Order.add_one_le_of_lt (star_lt_theta hm L hα))
  · intro h
    refine Hull.of_subset ?_ h
    exact theta_sub hm L (L.add_one_lt (star_lt L hα))
      ((star_spec L hα).mono zero_le le_rfl)

end Closed

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.of_subset
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.principal_cases
#print axioms LogicUnity.CrossRepo.Wilken2021.not_lt_zero0
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_le
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_add
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_opow_self
#print axioms LogicUnity.CrossRepo.Wilken2021.eq_of_summand_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.of_summands
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.isSuccLimit
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.mem_of_summands
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_of_Tp
#print axioms LogicUnity.CrossRepo.Wilken2021.lift
#print axioms LogicUnity.CrossRepo.Wilken2021.Tp_top_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Tp_iff_T
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_sInf_iff_of_closed
#print axioms LogicUnity.CrossRepo.Wilken2021.closure_bound
#print axioms LogicUnity.CrossRepo.Wilken2021.hull_closed
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_sub
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_rho_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.le_rho
#print axioms LogicUnity.CrossRepo.Wilken2021.rho_le
#print axioms LogicUnity.CrossRepo.Wilken2021.mem_param_hull
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_theta_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_injective
#print axioms LogicUnity.CrossRepo.Wilken2021.exists_star
#print axioms LogicUnity.CrossRepo.Wilken2021.star_spec
#print axioms LogicUnity.CrossRepo.Wilken2021.star_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.mem_iff_star
#print axioms LogicUnity.CrossRepo.Wilken2021.star_lt_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_iff_star_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_theta_iff_star
#print axioms LogicUnity.CrossRepo.Wilken2021.hull_star_eq
