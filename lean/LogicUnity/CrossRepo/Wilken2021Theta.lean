import LogicUnity.CrossRepo.Wilken2021Hull

/-!
# Wilken 2021, §2.1.1: the stepwise collapsing functions `ϑⁿₘ`

Definition 2.1 of Wilken 2021 (= 3.1 of [55]): for fixed `n > 0`, descending from
`m = n - 1` to `m = 0`, define by recursion on `α`

  `ϑⁿₘ(α) := min({ξ < Ωₘ₊₁ | Cⁿₘ(α, ξ) ∩ Ωₘ₊₁ ⊆ ξ ∧ α ∈ Cⁿₘ(α, ξ)} ∪ {Ωₘ₊₁})`.

Here `collapseLevel` is the recursion on `α` (well-founded on `<`), and `theta Ω n m`
is the descending recursion on `m` (termination measure `n - m`).  `C Ω n m α β`
is the hull `Cⁿₘ(α, β)` built from these very functions.

Proved (from `Ladder Ω` only; axioms `propext, Classical.choice, Quot.sound`):
* `theta_eq_step` — the defining equation of Definition 2.1 holds verbatim;
* `theta_le`, `Omega_le_theta`, `theta_principal` — Lemma 2.3(b):
  `ϑⁿₘ(α) ∈ P ∩ [Ωₘ, Ωₘ₊₁]`;
* `lt_theta_iff` — Lemma 2.3(a): `ϑⁿₘ(α) = Cⁿₘ(α, ϑⁿₘ(α)) ∩ Ωₘ₊₁` (when collapsing);
* `theta_lt_of_mem`, `theta_lt_of_mem_zero` — Lemma 2.7(i): `ϑⁿₘ(α) < Ωₘ₊₁`
  whenever `α ∈ Cⁿₘ(0, Ωₘ₊₁)`, using the regularity of `Ωₘ₊₁`;
* `theta_not_mem` — Lemma 2.7(ii): `ϑⁿₘ(α) ∉ Cⁿₘ(α, ϑⁿₘ(α))`;
* `lt_theta` — Lemma 2.10(c) in the case `α < Ωₘ₊₁` (there `α* = α`);
* `theta_lt_theta` — the comparison direction `α < γ ∧ α ∈ Cⁿₘ(γ, ϑγ) ⇒ ϑα < ϑγ`;
* `theta_zero` — `ϑⁿₘ(0) = Ωₘ` (stated after Definition 2.1);
* `theta_one` — `ϑⁿₘ(1) = Ωₘ · ω`, Lemma 2.4 at `α = 0` (`ω̄^{Ωₘ} = Ωₘ·ω`).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable (Ω : ℕ → Ordinal.{0})

/-- The candidate condition in Definition 2.1. -/
def Candidate (n m : ℕ) (H : ℕ → Ordinal.{0} → Ordinal.{0}) (g : Ordinal.{0} → Ordinal.{0})
    (α ξ : Ordinal.{0}) : Prop :=
  ξ < Ω (m + 1) ∧ (∀ x, Hull Ω n m H g α ξ x → x < Ω (m + 1) → x < ξ) ∧ Hull Ω n m H g α ξ α

/-- The minimum in Definition 2.1, for given higher functions `H` and partial `g`. -/
noncomputable def collapseStep (n m : ℕ) (H : ℕ → Ordinal.{0} → Ordinal.{0})
    (g : Ordinal.{0} → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  sInf ({ξ | Candidate Ω n m H g α ξ} ∪ {Ω (m + 1)})

/-- Recursion on `α` for one level `m`. -/
noncomputable def collapseLevel (n m : ℕ) (H : ℕ → Ordinal.{0} → Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} :=
  Ordinal.lt_wf.fix (C := fun _ => Ordinal.{0})
    (fun α IH => collapseStep Ω n m H (fun ξ => if h : ξ < α then IH ξ h else 0) α)

/-- The functions `ϑⁿₘ` of Definition 2.1 (junk value `0` for `m ≥ n`). -/
noncomputable def theta (n m : ℕ) : Ordinal.{0} → Ordinal.{0} :=
  if _h : m < n then
    collapseLevel Ω n m (fun k => if _hk : m < k then theta n k else fun _ => 0)
  else fun _ => 0
termination_by n - m
decreasing_by omega

/-- The hull `Cⁿₘ(α, β)` of Definition 2.1. -/
def C (n m : ℕ) (α β : Ordinal.{0}) : Ordinal.{0} → Prop :=
  Hull Ω n m (theta Ω n) (theta Ω n m) α β

variable {Ω}

theorem collapseStep_congr {n m : ℕ} {H H' : ℕ → Ordinal.{0} → Ordinal.{0}}
    {g g' : Ordinal.{0} → Ordinal.{0}} {α : Ordinal.{0}}
    (hH : ∀ k, m < k → H k = H' k) (hg : ∀ ξ < α, g ξ = g' ξ) :
    collapseStep Ω n m H g α = collapseStep Ω n m H' g' α := by
  unfold collapseStep Candidate
  congr 1
  ext ξ
  simp only [mem_union, mem_setOf_eq, Hull.congr_iff (β := ξ) hH hg]

theorem collapseLevel_eq (n m : ℕ) (H : ℕ → Ordinal.{0} → Ordinal.{0}) (α : Ordinal.{0}) :
    collapseLevel Ω n m H α = collapseStep Ω n m H (collapseLevel Ω n m H) α := by
  rw [collapseLevel, WellFounded.fix_eq]
  exact collapseStep_congr (fun _ _ => rfl) (fun ξ hξ => by simp [hξ])

theorem theta_of_lt {n m : ℕ} (hm : m < n) :
    theta Ω n m = collapseLevel Ω n m (fun k => if m < k then theta Ω n k else fun _ => 0) := by
  rw [theta]
  simp only [hm, dite_eq_ite, if_true]

/-- Definition 2.1 holds verbatim for `theta`. -/
theorem theta_eq_step {n m : ℕ} (hm : m < n) (α : Ordinal.{0}) :
    theta Ω n m α = collapseStep Ω n m (theta Ω n) (theta Ω n m) α := by
  have e := theta_of_lt (Ω := Ω) hm
  conv_lhs => rw [e, collapseLevel_eq, ← e]
  exact collapseStep_congr (fun k hk => by simp [hk]) (fun _ _ => rfl)

section Basic

variable {n m : ℕ} (hm : m < n) {α β γ x : Ordinal.{0}}
include hm

theorem theta_le : theta Ω n m α ≤ Ω (m + 1) := by
  rw [theta_eq_step hm]
  exact csInf_le' (Or.inr rfl)

theorem theta_le_of_candidate {ξ : Ordinal.{0}}
    (h : Candidate Ω n m (theta Ω n) (theta Ω n m) α ξ) : theta Ω n m α ≤ ξ := by
  rw [theta_eq_step hm]
  exact csInf_le' (Or.inl h)

theorem theta_spec (hlt : theta Ω n m α < Ω (m + 1)) :
    Candidate Ω n m (theta Ω n) (theta Ω n m) α (theta Ω n m α) := by
  have hne : ({ξ | Candidate Ω n m (theta Ω n) (theta Ω n m) α ξ} ∪ {Ω (m + 1)}).Nonempty :=
    ⟨_, Or.inr rfl⟩
  have hmem := csInf_mem hne
  rw [← collapseStep, ← theta_eq_step hm] at hmem
  rcases hmem with h | h
  · exact h
  · exact absurd (mem_singleton_iff.1 h) hlt.ne

/-- Lemma 2.3(a): below `Ωₘ₊₁`, `ϑⁿₘ(α)` is exactly `Cⁿₘ(α, ϑⁿₘ(α)) ∩ Ωₘ₊₁`. -/
theorem lt_theta_iff (hlt : theta Ω n m α < Ω (m + 1)) :
    x < theta Ω n m α ↔ C Ω n m α (theta Ω n m α) x ∧ x < Ω (m + 1) :=
  ⟨fun h => ⟨Hull.lowβ h, h.trans hlt⟩, fun h => (theta_spec hm hlt).2.1 x h.1 h.2⟩

/-- Lemma 2.7(ii). -/
theorem theta_not_mem (hlt : theta Ω n m α < Ω (m + 1)) :
    ¬ C Ω n m α (theta Ω n m α) (theta Ω n m α) :=
  fun h => lt_irrefl _ ((theta_spec hm hlt).2.1 _ h hlt)

theorem self_mem (hlt : theta Ω n m α < Ω (m + 1)) : C Ω n m α (theta Ω n m α) α :=
  (theta_spec hm hlt).2.2

variable (L : Ladder Ω)
include L

/-- Lemma 2.3(b), lower end: `Ωₘ ≤ ϑⁿₘ(α)`. -/
theorem Omega_le_theta : Ω m ≤ theta Ω n m α := by
  rcases (theta_le hm (α := α)).lt_or_eq with hlt | heq
  · exact le_of_forall_lt fun ξ hξ => (lt_theta_iff hm hlt).2
      ⟨Hull.lowΩ hξ, hξ.trans (L.lt_succ m)⟩
  · exact heq ▸ (L.lt_succ m).le

/-- Lemma 2.3(b), principality: `ϑⁿₘ(α) ∈ P`. -/
theorem theta_principal : IsPrincipal (· + ·) (theta Ω n m α) := by
  rcases (theta_le hm (α := α)).lt_or_eq with hlt | heq
  · intro a b ha hb
    rw [lt_theta_iff hm hlt] at ha hb ⊢
    exact ⟨Hull.add ha.1 hb.1, L.principal (m + 1) ha.2 hb.2⟩
  · exact heq ▸ L.principal (m + 1)

/-- Lemma 2.7(i), slightly generalized: if `α ∈ Cⁿₘ(α, β₀)` for some `β₀ < Ωₘ₊₁`,
then `ϑⁿₘ(α) < Ωₘ₊₁`.  Uses regularity and uncountable cofinality of `Ωₘ₊₁`. -/
theorem theta_lt_of_mem {β₀ : Ordinal.{0}} (hβ₀ : β₀ < Ω (m + 1)) (h : C Ω n m α β₀ α) :
    theta Ω n m α < Ω (m + 1) := by
  classical
  -- one closure step: push `β` above the hull part below `Ωₘ₊₁`
  let bound : Ordinal.{0} → Ordinal.{0} := fun β =>
    if hβ : β < Ω (m + 1) then
      max β (Classical.choose (Hull.exists_bound (n := n) (H := theta Ω n)
        (g := theta Ω n m) (α := α) L hβ))
    else 0
  have hbound : ∀ β, β < Ω (m + 1) → β ≤ bound β ∧ bound β < Ω (m + 1) ∧
      ∀ x, C Ω n m α β x → x < Ω (m + 1) → x < bound β := by
    intro β hβ
    have hs := Classical.choose_spec (Hull.exists_bound (n := n) (H := theta Ω n)
      (g := theta Ω n m) (α := α) L hβ)
    simp only [bound, hβ, dite_true]
    exact ⟨le_max_left _ _, max_lt hβ hs.1,
      fun x hx hxΩ => (hs.2 x hx hxΩ).trans_le (le_max_right _ _)⟩
  let b : ℕ → Ordinal.{0} := fun k => bound^[k] β₀
  have hb_lt : ∀ k, b k < Ω (m + 1) := by
    intro k
    induction k with
    | zero => exact hβ₀
    | succ k ih =>
      simp only [b, Function.iterate_succ_apply'] at ih ⊢
      exact (hbound _ ih).2.1
  have hb_succ : ∀ k, b (k + 1) = bound (b k) := fun k => by
    simp only [b, Function.iterate_succ_apply']
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun k => by
    rw [hb_succ]; exact (hbound _ (hb_lt k)).1
  let β' := ⨆ k, b k
  have hβ' : β' < Ω (m + 1) := L.iSup_nat_lt hb_lt
  refine (theta_le_of_candidate hm ⟨hβ', fun x hx hxΩ => ?_, ?_⟩).trans_lt hβ'
  · obtain ⟨k, hk⟩ := Hull.exists_of_iSup hb_mono hx
    have := (hbound _ (hb_lt k)).2.2 x hk hxΩ
    rw [← hb_succ] at this
    exact this.trans_le (Ordinal.le_iSup b (k + 1))
  · exact h.mono le_rfl (by simpa [b] using Ordinal.le_iSup b 0)

/-- Lemma 2.7(i) in Wilken's form: `α ∈ Cⁿₘ(0, Ωₘ₊₁) = ⋃_{β<Ωₘ₊₁} Cⁿₘ(0, β)`. -/
theorem theta_lt_of_mem_zero (h : ∃ β₀ < Ω (m + 1), C Ω n m 0 β₀ α) :
    theta Ω n m α < Ω (m + 1) := by
  obtain ⟨β₀, hβ₀, hα⟩ := h
  exact theta_lt_of_mem hm L hβ₀ (hα.mono zero_le le_rfl)

/-- Every argument below `Ωₘ₊₁` is collapsed. -/
theorem theta_lt_of_lt (hα : α < Ω (m + 1)) : theta Ω n m α < Ω (m + 1) :=
  theta_lt_of_mem hm L (L.add_one_lt hα) (Hull.lowβ (Order.lt_add_one_iff.2 le_rfl))

/-- Lemma 2.10(c) for `α < Ωₘ₊₁` (where `α*ⁿₘ` is `α` itself): `α < ϑⁿₘ(α)`. -/
theorem lt_theta (hα : α < Ω (m + 1)) : α < theta Ω n m α := by
  have hlt := theta_lt_of_lt hm L hα
  exact (lt_theta_iff hm hlt).2 ⟨self_mem hm hlt, hα⟩

omit L in
/-- Comparison (first disjunct of Lemma 2.10(d), `⇐` direction, in hull form). -/
theorem theta_lt_theta (hαγ : α < γ) (hγ : theta Ω n m γ < Ω (m + 1))
    (hmem : C Ω n m γ (theta Ω n m γ) α) (hα : theta Ω n m α < Ω (m + 1)) :
    theta Ω n m α < theta Ω n m γ :=
  (lt_theta_iff hm hγ).2 ⟨Hull.self hαγ hmem, hα⟩

omit hm in
/-- Values of all higher collapses lie at or above `Ωₘ₊₁`. -/
theorem Omega_succ_le_theta_high {k : ℕ} (hk : m < k) (hkn : k < n) (ξ : Ordinal.{0}) :
    Ω (m + 1) ≤ theta Ω n k ξ :=
  (L.strictMono.monotone hk).trans (Omega_le_theta hkn L)

/-- `ϑⁿₘ(0) = Ωₘ`. -/
theorem theta_zero : theta Ω n m 0 = Ω m := by
  refine le_antisymm (theta_le_of_candidate hm ⟨L.lt_succ m, fun x hx hxΩ => ?_,
    Hull.lowΩ (L.pos m)⟩) (Omega_le_theta hm L)
  have key : ∀ y, C Ω n m 0 (Ω m) y → y < Ω m ∨ Ω (m + 1) ≤ y := by
    intro y hy
    induction hy with
    | lowΩ h => exact Or.inl h
    | lowβ h => exact Or.inl h
    | @add a b _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | h₁
      · rcases ih₂ with h₂ | h₂
        · exact Or.inl (L.principal m h₁ h₂)
        · exact Or.inr (le_add_left h₂)
      · exact Or.inr (le_add_right h₁)
    | high hk hkn _ _ _ => exact Or.inr (Omega_succ_le_theta_high L hk hkn _)
    | self h _ _ => exact absurd h (not_lt.2 zero_le)
  exact (key x hx).resolve_right (not_le.2 hxΩ)

/-- `ϑⁿₘ(1) = Ωₘ · ω` — Lemma 2.4 at `α = 0` (`ω̄^{Ωₘ+0} = ω^{Ωₘ+1}`); for `τ = 1`,
`m = 0` this is Wilken's example `ϑ₀(1) = ω`. -/
theorem theta_one : theta Ω n m 1 = Ω m * ω := by
  have hpos := L.pos m
  have hω : ω < Ω (m + 1) := by
    rw [← L.card_ord m, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact L.aleph0_lt m
  have hP : IsPrincipal (· + ·) (Ω m * ω) :=
    isPrincipal_add_mul_of_isPrincipal_add _ one_lt_omega0.ne' isPrincipal_add_omega0
  have hΩω : Ω m < Ω m * ω := by
    simpa using mul_lt_mul_of_pos_left one_lt_omega0 hpos
  have hlt1 : theta Ω n m 1 < Ω (m + 1) := theta_lt_of_lt hm L (L.one_lt m)
  apply le_antisymm
  · -- `Ωₘ · ω` is a candidate
    have hcand : Ω m * ω < Ω (m + 1) := by
      rw [← L.card_ord m] at hω ⊢
      exact isPrincipal_mul_ord (L.regular m).aleph0_le
        (by rw [L.card_ord m]; exact L.lt_succ m) hω
    refine theta_le_of_candidate hm ⟨hcand, fun x hx hxΩ => ?_, Hull.lowβ ?_⟩
    · have key : ∀ y, C Ω n m 1 (Ω m * ω) y → y < Ω m * ω ∨ Ω (m + 1) ≤ y := by
        intro y hy
        induction hy with
        | lowΩ h => exact Or.inl (h.trans hΩω)
        | lowβ h => exact Or.inl h
        | @add a b _ _ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁
          · rcases ih₂ with h₂ | h₂
            · exact Or.inl (hP h₁ h₂)
            · exact Or.inr (le_add_left h₂)
          · exact Or.inr (le_add_right h₁)
        | high hk hkn _ _ _ => exact Or.inr (Omega_succ_le_theta_high L hk hkn _)
        | @self ξ h _ _ =>
          have : ξ = 0 := Order.lt_one_iff.1 h
          subst this
          exact Or.inl (by rw [theta_zero hm L]; exact hΩω)
      exact (key x hx).resolve_right (not_le.2 hxΩ)
    · exact (Order.one_le_iff_ne_zero.2 hpos.ne').trans_lt hΩω
  · -- `Ωₘ = ϑⁿₘ(0)` lies below the principal `ϑⁿₘ(1)`, hence so does every `Ωₘ · k`
    have hΩ : Ω m < theta Ω n m 1 := by
      rw [lt_theta_iff hm hlt1]
      refine ⟨?_, L.lt_succ m⟩
      rw [← theta_zero hm L]
      exact Hull.self zero_lt_one (Hull.lowΩ hpos)
    have hfin : ∀ k : ℕ, Ω m * k < theta Ω n m 1 := by
      intro k
      induction k with
      | zero => simpa using hpos.trans hΩ
      | succ k ih =>
        rw [Nat.cast_succ, mul_add_one]
        exact theta_principal hm L ih hΩ
    rw [mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro b hb
    obtain ⟨k, rfl⟩ := lt_omega0.1 hb
    exact (hfin k).le

end Basic

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.collapseStep_congr
#print axioms LogicUnity.CrossRepo.Wilken2021.collapseLevel_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_eq_step
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_le
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_le_of_candidate
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_spec
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_theta_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_not_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.self_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_le_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_of_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_of_mem_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_lt_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_succ_le_theta_high
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_one
