import LogicUnity.CrossRepo.Wilken2021Segment

/-!
# Wilken 2021, Lemma 2.15 and Corollary 2.16: end-extension `ϑⁿₘ ⊑ ϑⁿ⁺¹ₘ`

Clean-room, ordinal-only.  We compare the system with `n` collapsing functions to the one with
`n + 1`.  `Agree Ω n k` says `ϑⁿₖ` and `ϑⁿ⁺¹ₖ` agree on `dom Ω n k` (`= θⁿₖ₊₁`, resp. `Ωₙ`).

The proof is a descending induction on `m` (all `k > m` agree), inside it an induction on `α`.
It never uses a term syntax. Three semantic facts carry it:
* `easy_incl`: `Cⁿₘ(α, β) ⊆ Cⁿ⁺¹ₘ(α, β)`, because by Cor. 2.14 every higher term `ϑⁿₖ(ξ)` of
  the hull has `ξ` in the agreement domain;
* `K_agree`: on `Tⁿₘ₊₁` the parameter hulls `Cⁿₘ(0, η)` and `Cⁿ⁺¹ₘ(0, η)` agree.  This is an
  induction on the `n`-derivation, carried through normal-form summands (Lemma 2.3(c)). It uses
  principal decomposition, the level of a collapsed value, and injectivity of `ϑⁿ⁺¹ₖ`;
* `low_agree`: below `Ωₘ₊₁` the two hulls agree, by induction on the ordinal, using
  `ξ ∈ Cⁿ⁺¹ₘ(0, ϑⁿ⁺¹ₘ(ξ))` (Lemma 2.10(c), semantic) and Lemma 2.11(b).

Results:
* `agree`, `theta_endext`, `hull_endext` — **Lemma 2.15**. For `α < θⁿₘ₊₁` (and all `α < Ωₙ` at the
  top level), `ϑⁿₘ(α) = ϑⁿ⁺¹ₘ(α)`. For `α ≤ θⁿₘ₊₁` and `β < Ωₘ₊₁` the hulls `Cⁿₘ(α, β)` and
  `Cⁿ⁺¹ₘ(α, β)` agree below `θⁿₘ₊₁`;
* `T_subset`, `theta_agree_T` — **Corollary 2.16**;
* `thetaSup_eq_theta_dom`, `bigTheta_one_eq` — `θⁿₘ = ϑⁿ⁺¹ₘ(θⁿₘ₊₁) = Θⁿ⁺¹ₘ(1)`, the identity behind
  Cor. 2.19;
* `thetaSup_lt_succ`, `thetaSup_top_lt`, `thetaSup_mono` — `θⁿₘ < θⁿ⁺¹ₘ` for all `m ≤ n` (Lemma 2.15,
  first claim; at `m = n` with Wilken's convention `θⁿₙ := θⁿₙ₋₁`).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- `ϑⁿₖ` and `ϑⁿ⁺¹ₖ` agree on the end-extension domain `dom Ω n k`. -/
def Agree (Ω : ℕ → Ordinal.{0}) (n k : ℕ) : Prop :=
  ∀ ξ < dom Ω n k, theta Ω n k ξ = theta Ω (n + 1) k ξ

section EndExt

variable (L : Ladder Ω) {n : ℕ}
include L

/-- `Cⁿₘ(α, β) ⊆ Cⁿ⁺¹ₘ(α, β)` given agreement above `m` and on the `ϑⁿₘ`-arguments used. -/
theorem easy_incl {m : ℕ} (hAgree : ∀ k, m < k → k < n → Agree Ω n k) {α β : Ordinal.{0}}
    (hβ : β ≤ Ω (m + 1))
    (hself : ∀ ξ < α, C Ω n m α β ξ → theta Ω n m ξ = theta Ω (n + 1) m ξ)
    {x : Ordinal.{0}} (h : C Ω n m α β x) : C Ω (n + 1) m α β x := by
  induction h with
  | lowΩ hx => exact Hull.lowΩ hx
  | lowβ hx => exact Hull.lowβ hx
  | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
  | @high k ξ hk hkn hξ hmem ih =>
    rw [hAgree k hk hkn ξ (lt_dom L hk.le hkn hβ hmem hξ)]
    exact Hull.high hk (Nat.lt_succ_of_lt hkn) hξ ih
  | @self ξ hξ hmem ih =>
    rw [hself ξ hξ hmem]
    exact Hull.self hξ ih

/-- Below `Ωₘ₊₁` the parameter hulls `Cⁿ⁺¹ₘ(0, η)` and `Cⁿₘ(0, η)` agree. -/
theorem low_K {m : ℕ} {η y : Ordinal.{0}} (h : C Ω (n + 1) m 0 η y) (hy : y < Ω (m + 1)) :
    C Ω n m 0 η y := by
  revert hy
  induction h with
  | lowΩ h => exact fun _ => Hull.lowΩ h
  | lowβ h => exact fun _ => Hull.lowβ h
  | add _ _ ih₁ ih₂ =>
    exact fun hy => Hull.add (ih₁ (lt_of_le_of_lt le_self_add hy))
      (ih₂ (lt_of_le_of_lt le_add_self hy))
  | high hk hkn _ _ _ =>
    exact fun hy => absurd hy (not_lt.2 (Omega_succ_le_theta_high L hk hkn _))
  | self hξ _ _ => exact absurd hξ (not_lt_zero0 _)

/-- A collapsed value determines its level. -/
theorem level_eq {j k : ℕ} {v : Ordinal.{0}} (hj1 : Ω j ≤ v) (hj2 : v < Ω (j + 1))
    (hk1 : Ω k ≤ v) (hk2 : v < Ω (k + 1)) : j = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact absurd ((L.strictMono.monotone (Nat.succ_le_of_lt h)).trans hk1) (not_le.2 hj2)
  · exact absurd ((L.strictMono.monotone (Nat.succ_le_of_lt h)).trans hj1) (not_le.2 hk2)

/-- On `Tⁿₘ₊₁`, membership in the parameter hull `Cⁿ⁺¹ₘ(0, η)` implies membership in
`Cⁿₘ(0, η)`. -/
theorem K_agree {m : ℕ} (hm : m < n) (hAgree : ∀ k, m < k → k < n → Agree Ω n k)
    {x : Ordinal.{0}} (hx : Tp Ω n m x) {η : Ordinal.{0}} (hη : η ≤ Ω (m + 1))
    (h : C Ω (n + 1) m 0 η x) : C Ω n m 0 η x := by
  have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm
  have claim : ∀ e, Summand e x → ∀ η, η ≤ Ω (m + 1) → C Ω (n + 1) m 0 η (ω ^ e) →
      C Ω n m 0 η (ω ^ e) := by
    clear h hη
    unfold Tp at hx
    induction hx with
    | lowΩ hx => exact fun e he _ _ _ => Hull.lowΩ ((summand_le he).trans_lt hx)
    | lowβ hx => exact fun e he _ _ hmem => low_K L hmem ((summand_le he).trans_lt hx)
    | add _ _ ih₁ ih₂ => exact fun e he => (summand_add he).elim (ih₁ e) (ih₂ e)
    | @high k ξ' hk hkn hξ hmemξ ih =>
      intro e he η hη hmem
      rw [summand_principal (theta_principal hkn L) he] at hmem ⊢
      have hdom : ξ' < dom Ω n k := lt_dom L hk.le hkn le_rfl hmemξ hξ
      have hag := hAgree k hk hkn ξ' hdom
      rw [hag] at hmem
      have hkn1 : k < n + 1 := Nat.lt_succ_of_lt hkn
      have hcoll1 : theta Ω (n + 1) k ξ' < Ω (k + 1) := by
        rw [← hag]; exact theta_lt_of_Tp L hkn (lift L hk.le hkn le_rfl hmemξ)
      rcases Hull.principal_cases hmem (theta_principal hkn1 L) with
        h1 | h1 | ⟨j, ξ, hj, hjN, _, hmemj, heq⟩ | ⟨ξ, hξ0, _⟩
      · exact absurd h1 (not_lt.2 ((L.lt_succ m).le.trans (Omega_succ_le_theta_high L hk hkn1 _)))
      · exact absurd h1 (not_lt.2 (hη.trans (Omega_succ_le_theta_high L hk hkn1 _)))
      · have hcoll2 : theta Ω (n + 1) j ξ < Ω (j + 1) :=
          theta_lt_of_Tp L hjN (lift L hj.le hjN hη hmemj)
        have hv1 : Ω j ≤ theta Ω (n + 1) k ξ' := by rw [heq]; exact Omega_le_theta hjN L
        have hv2 : theta Ω (n + 1) k ξ' < Ω (j + 1) := by rw [heq]; exact hcoll2
        have hjk : j = k := level_eq L hv1 hv2 (Omega_le_theta hkn1 L) hcoll1
        subst hjk
        have hξξ : ξ' = ξ := theta_injective hkn1 hcoll1 hcoll2 heq
        subst hξξ
        have hn : C Ω n m 0 η ξ' := mem_of_summands L fun e' he' =>
          ih e' he' η hη (summand_mem L hm1 hmemj e' he')
        exact Hull.high hk hkn hξ hn
      · exact absurd hξ0 (not_lt_zero0 _)
    | self hξ _ _ => exact absurd hξ (not_lt_zero0 _)
  exact mem_of_summands L fun e he => claim e he η hη (summand_mem L hm1 h e he)

/-- Below `Ωₘ₊₁`, `Cⁿ⁺¹ₘ(α, β) ⊆ Cⁿₘ(α, β)` for `α ≤ dom`, given agreement above `m` and below
`α`. -/
theorem low_agree {m : ℕ} (hm : m < n) (hAgree : ∀ k, m < k → k < n → Agree Ω n k)
    {α β : Ordinal.{0}} (hα : α ≤ dom Ω n m) (hβ : β < Ω (m + 1))
    (hself : ∀ ξ < α, theta Ω n m ξ = theta Ω (n + 1) m ξ) (x : Ordinal.{0}) :
    C Ω (n + 1) m α β x → x < Ω (m + 1) → C Ω n m α β x := by
  have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm
  refine WellFoundedLT.induction (motive := fun x =>
    C Ω (n + 1) m α β x → x < Ω (m + 1) → C Ω n m α β x) x ?_
  intro x IH hx hxΩ
  refine mem_of_summands L fun e he => ?_
  have hpe := summand_mem L hm1 hx e he
  rcases (summand_le he).lt_or_eq with hlt | heq
  · exact IH _ hlt hpe (hlt.trans hxΩ)
  · rw [heq] at hpe ⊢
    have hP : IsPrincipal (· + ·) x := by rw [← heq]; exact isPrincipal_add_omega0_opow e
    rcases Hull.principal_cases hpe hP with
      h1 | h1 | ⟨j, ξ, hj, hjN, _, _, hxeq⟩ | ⟨ξ, hξα, _, hxeq⟩
    · exact Hull.lowΩ h1
    · exact Hull.lowβ h1
    · exact absurd hxΩ (not_lt.2 (by rw [hxeq]; exact Omega_succ_le_theta_high L hj hjN ξ))
    · have hcoll' : theta Ω (n + 1) m ξ < Ω (m + 1) := by rw [← hxeq]; exact hxΩ
      have hTp : Tp Ω n m ξ := Tp_of_lt_dom L (hξα.trans_le hα)
      have hK : C Ω (n + 1) m 0 x ξ := by
        rw [hxeq]
        exact mem_param_hull hm1 L le_rfl (theta_le hm1)
          (fun y hy hyΩ => (lt_theta_iff hm1 hcoll').2 ⟨hy, hyΩ⟩) (self_mem hm1 hcoll')
      have hKn : C Ω n m 0 x ξ := K_agree L hm hAgree hTp hxΩ.le hK
      have hsub : ∀ y < x, C Ω n m α β y := fun y hy =>
        IH y hy (hull_closed hm1 L α β hβ x hpe hxΩ y hy) (hy.trans hxΩ)
      have := Hull.self hξα (Hull.of_subset hsub (hKn.mono zero_le le_rfl))
      rwa [hself ξ hξα, ← hxeq] at this

/-- **Lemma 2.15** (functions): `ϑⁿₘ` and `ϑⁿ⁺¹ₘ` agree on `θⁿₘ₊₁` (on `Ωₙ` at the top level). -/
theorem agree : ∀ m, m < n → Agree Ω n m := by
  suffices H : ∀ d m, m < n → n - m ≤ d → Agree Ω n m from
    fun m hm => H n m hm (Nat.sub_le n m)
  intro d
  induction d with
  | zero => intro m hm hd; omega
  | succ d IHd =>
    intro m hm hd
    have hAgree : ∀ k, m < k → k < n → Agree Ω n k := fun k _ hkn => IHd k hkn (by omega)
    have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm
    intro α
    refine WellFoundedLT.induction (motive := fun α =>
      α < dom Ω n m → theta Ω n m α = theta Ω (n + 1) m α) α ?_
    intro α IHα hα
    have hself : ∀ ξ < α, theta Ω n m ξ = theta Ω (n + 1) m ξ :=
      fun ξ hξ => IHα ξ hξ (hξ.trans hα)
    have hθ : theta Ω n m α < Ω (m + 1) := theta_lt_of_Tp L hm (Tp_of_lt_dom L hα)
    have incl : ∀ β, β ≤ Ω (m + 1) → ∀ x, C Ω n m α β x → C Ω (n + 1) m α β x :=
      fun β hβ x hx => easy_incl L hAgree hβ (fun ξ hξ _ => hself ξ hξ) hx
    have h1 : theta Ω (n + 1) m α ≤ theta Ω n m α :=
      theta_le_of_candidate hm1 ⟨hθ, fun x hx hxΩ => (lt_theta_iff hm hθ).2
        ⟨low_agree L hm hAgree hα.le hθ hself x hx hxΩ, hxΩ⟩,
        incl _ (theta_le hm) α (self_mem hm hθ)⟩
    have hθ' : theta Ω (n + 1) m α < Ω (m + 1) := h1.trans_lt hθ
    have h2 : theta Ω n m α ≤ theta Ω (n + 1) m α := by
      refine theta_le_of_candidate hm ⟨hθ', fun x hx hxΩ =>
        (lt_theta_iff hm1 hθ').2 ⟨incl _ (theta_le hm1) x hx, hxΩ⟩, ?_⟩
      have hK : C Ω (n + 1) m 0 (theta Ω (n + 1) m α) α :=
        mem_param_hull hm1 L le_rfl (theta_le hm1)
          (fun y hy hyΩ => (lt_theta_iff hm1 hθ').2 ⟨hy, hyΩ⟩) (self_mem hm1 hθ')
      exact (K_agree L hm hAgree (Tp_of_lt_dom L hα) (theta_le hm1) hK).mono zero_le le_rfl
    exact le_antisymm h2 h1

/-- **Lemma 2.15**, `ϑⁿₘ(α) = ϑⁿ⁺¹ₘ(α)` for `α < θⁿₘ₊₁` (for `α < Ωₙ` when `m = n - 1`). -/
theorem theta_endext {m : ℕ} (hm : m < n) {α : Ordinal.{0}} (hα : α < dom Ω n m) :
    theta Ω n m α = theta Ω (n + 1) m α :=
  agree L m hm α hα

/-- **Lemma 2.15**, hulls: `Cⁿₘ(α, β) ∩ θⁿₘ₊₁ = Cⁿ⁺¹ₘ(α, β) ∩ θⁿₘ₊₁` for `α ≤ θⁿₘ₊₁`,
`β < Ωₘ₊₁` (with `Ωₙ` in place of `θⁿₘ₊₁` when `m = n - 1`). -/
theorem hull_endext {m : ℕ} (hm : m < n) {α β x : Ordinal.{0}} (hα : α ≤ dom Ω n m)
    (hβ : β < Ω (m + 1)) (hx : x < dom Ω n m) : C Ω n m α β x ↔ C Ω (n + 1) m α β x := by
  have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm
  have hAgree : ∀ k, m < k → k < n → Agree Ω n k := fun k _ hkn => agree L k hkn
  have hself : ∀ ξ < α, theta Ω n m ξ = theta Ω (n + 1) m ξ :=
    fun ξ hξ => agree L m hm ξ (hξ.trans_le hα)
  constructor
  · exact easy_incl L hAgree hβ.le (fun ξ hξ _ => hself ξ hξ)
  · intro h
    have hK : C Ω (n + 1) m 0 (rho Ω (n + 1) m α β) x :=
      mem_param_hull hm1 L (le_rho hm1 L hβ) hβ.le
        (fun y hy hyΩ => (lt_rho_iff hm1 L hβ).2 ⟨hy, hyΩ⟩) h
    have hKn := K_agree L hm hAgree (Tp_of_lt_dom L hx) rho_le hK
    have hsub : ∀ y < rho Ω (n + 1) m α β, C Ω n m α β y := fun y hy =>
      low_agree L hm hAgree hα hβ hself y ((lt_rho_iff hm1 L hβ).1 hy).1
        ((lt_rho_iff hm1 L hβ).1 hy).2
    exact Hull.of_subset hsub (hKn.mono zero_le le_rfl)

/-- **Corollary 2.16**, first part: `Tⁿₘ ⊆ Tⁿ⁺¹ₘ`. -/
theorem T_subset {m : ℕ} (hm : m < n) {x : Ordinal.{0}} (h : T Ω n m x) : T Ω (n + 1) m x :=
  easy_incl L (fun k _ hkn => agree L k hkn) zero_le
    (fun ξ hξ hmem => agree L m hm ξ (lt_dom L le_rfl hm zero_le hmem hξ)) h

/-- **Corollary 2.16**, second part: `ϑⁿₖ` and `ϑⁿ⁺¹ₖ` agree on `Tⁿₘ ∩ Ωₖ₊₂` (`m ≤ k < n`). -/
theorem theta_agree_T {m k : ℕ} (hmk : m ≤ k) (hk : k < n) {ξ : Ordinal.{0}}
    (h : T Ω n m ξ) (hξ : ξ < Ω (k + 2)) : theta Ω n k ξ = theta Ω (n + 1) k ξ :=
  agree L k hk ξ (lt_dom L hmk hk zero_le h hξ)

theorem dom_eq_bigTheta {m : ℕ} (hm : m < n)
    (IH : m + 1 < n → bigTheta Ω (n + 1) 1 (m + 1) = thetaSup Ω n (m + 1)) :
    dom Ω n m = bigTheta Ω (n + 1) 1 (m + 1) := by
  unfold dom
  split_ifs with h
  · exact (IH h).symm
  · rw [bigTheta_top (by omega)]
    exact (theta_zero (by omega) L).symm

/-- `θⁿₘ = ϑⁿ⁺¹ₘ(θⁿₘ₊₁)` (and `= ϑⁿ⁺¹ₙ₋₁(Ωₙ)` at the top), the step behind Cor. 2.19. -/
theorem thetaSup_eq_theta_dom {m : ℕ} (hm : m < n)
    (hdom : dom Ω n m = bigTheta Ω (n + 1) 1 (m + 1)) :
    theta Ω (n + 1) m (dom Ω n m) = thetaSup Ω n m := by
  have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm
  have hAgree : ∀ k, m < k → k < n → Agree Ω n k := fun k _ hkn => agree L k hkn
  have hself : ∀ ξ < dom Ω n m, theta Ω n m ξ = theta Ω (n + 1) m ξ :=
    fun ξ hξ => agree L m hm ξ hξ
  have ha_mem : ∀ α β, C Ω (n + 1) m α β (dom Ω n m) := by
    intro α β
    rw [hdom]
    exact (bigTheta_collapse L (by omega : m + 1 < n + 1) 1).2 m (Nat.lt_succ_self m) α β
  have hcoll : theta Ω (n + 1) m (dom Ω n m) < Ω (m + 1) :=
    theta_lt_of_mem hm1 L (L.pos _) (ha_mem _ 0)
  apply le_antisymm
  · refine theta_le_of_candidate hm1 ⟨thetaSup_lt L hm, fun x hx hxΩ => ?_, ha_mem _ _⟩
    have hn := low_agree L hm hAgree le_rfl (thetaSup_lt L hm) hself x hx hxΩ
    have hT : T Ω n m x := Hull.of_subset
      (fun y hy => (T_iff_lt_thetaSup L hm (hy.trans (thetaSup_lt L hm))).2 hy)
      (hn.mono (dom_le L) le_rfl)
    exact (T_iff_lt_thetaSup L hm hxΩ).1 hT
  · refine le_of_forall_lt fun y hy => ?_
    have hyΩ := hy.trans (thetaSup_lt L hm)
    have hT := (T_iff_lt_thetaSup L hm hyΩ).2 hy
    have h1 : C Ω (n + 1) m (dom Ω n m) 0 y :=
      easy_incl L hAgree zero_le (fun ξ hξ _ => hself ξ hξ) (T_dom L hm hT)
    exact (lt_theta_iff hm1 hcoll).2 ⟨h1.mono le_rfl zero_le, hyΩ⟩

/-- `Θⁿ⁺¹ₘ(1) = ϑⁿ⁺¹ₘ(⋯ϑⁿ⁺¹ₙ(0)⋯) = θⁿₘ` for `m < n`. -/
theorem bigTheta_one_eq : ∀ m, m < n → bigTheta Ω (n + 1) 1 m = thetaSup Ω n m := by
  suffices H : ∀ d m, m + 1 + d = n → bigTheta Ω (n + 1) 1 m = thetaSup Ω n m from
    fun m hm => H (n - (m + 1)) m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hmd
    have hdom := dom_eq_bigTheta L (by omega : m < n) (fun h => absurd h (by omega))
    rw [bigTheta_of_lt (by omega : m + 1 < n + 1), ← hdom]
    exact thetaSup_eq_theta_dom L (by omega) hdom
  | succ d ih =>
    intro m hmd
    have hdom := dom_eq_bigTheta L (by omega : m < n) (fun _ => ih (m + 1) (by omega))
    rw [bigTheta_of_lt (by omega : m + 1 < n + 1), ← hdom]
    exact thetaSup_eq_theta_dom L (by omega) hdom

/-- **Lemma 2.15**, first claim: `θⁿₘ < θⁿ⁺¹ₘ` for `m < n`. -/
theorem thetaSup_lt_succ {m : ℕ} (hm : m < n) : thetaSup Ω n m < thetaSup Ω (n + 1) m := by
  rw [← bigTheta_one_eq L m hm]
  exact lt_thetaSup L (Nat.lt_succ_of_lt hm) 1

/-- **Lemma 2.15**, first claim at `m = n` (Wilken's convention `θⁿₙ := θⁿₙ₋₁`):
`θⁿₙ₋₁ < θⁿ⁺¹ₙ`. -/
theorem thetaSup_top_lt {m : ℕ} (hmn : m + 1 = n) : thetaSup Ω n m < thetaSup Ω (n + 1) n := by
  have h1 : bigTheta Ω (n + 1) 1 n = Ω n := by
    rw [bigTheta_top (by omega)]
    exact theta_zero (Nat.lt_succ_self n) L
  calc thetaSup Ω n m < Ω (m + 1) := thetaSup_lt L (by omega)
    _ = bigTheta Ω (n + 1) 1 n := by rw [h1, hmn]
    _ < thetaSup Ω (n + 1) n := lt_thetaSup L (Nat.lt_succ_self n) 1

omit L in
theorem thetaSup_mono (L : Ladder Ω) {m n' : ℕ} (hm : m < n) (hnn' : n ≤ n') :
    thetaSup Ω n m ≤ thetaSup Ω n' m := by
  induction n', hnn' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (thetaSup_lt_succ L (hm.trans_le hk)).le

end EndExt

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.easy_incl
#print axioms LogicUnity.CrossRepo.Wilken2021.low_K
#print axioms LogicUnity.CrossRepo.Wilken2021.level_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.K_agree
#print axioms LogicUnity.CrossRepo.Wilken2021.low_agree
#print axioms LogicUnity.CrossRepo.Wilken2021.agree
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_endext
#print axioms LogicUnity.CrossRepo.Wilken2021.hull_endext
#print axioms LogicUnity.CrossRepo.Wilken2021.T_subset
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_agree_T
#print axioms LogicUnity.CrossRepo.Wilken2021.dom_eq_bigTheta
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaSup_eq_theta_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_one_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaSup_lt_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaSup_top_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaSup_mono
