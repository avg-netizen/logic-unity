import LogicUnity.CrossRepo.Wilken2021Log

/-!
# Wilken 2021, §2.2 end: Lemma 2.40 (fine localizations compare lexicographically)

Clean-room, ordinal-only continuation of `Wilken2021FineLoc` / `Wilken2021Log` (W4).
`τ = Ω 0`, `ϑτ = thetaLim Ω 0`, `ᾱ = bar Ω α`.

* `IsLastSplit.unique`, `lastSplit_eq` — the split `η =NF η' + η₀` is unique (W4 used a chosen one).
* `IsLastSplit.append` — `η' + r =NF (η' + r') + r₀` whenever `η₀ ∣ η'`, `r < η₀` and
  `r =NF r' + r₀`.
* `IsSupPt.principal` — a sup point over `Δ` is additively principal (the first step of
  Lemma 2.30, without the side condition `1 < η`).
* `fineGapAt_of_first` — the open case of W4: the gap property `FineGapAt Ω β` when
  `β̄ = ϑτ(Δ + η') > βₙ₋₁` (the second alternative of Lemma 2.37).  `fineGapAt`: the gap property
  holds for every `β ∈ (τ, τ^∞) ∩ P`.
* `fineChain_through` — by the gap property the `·̄`-chain of every `α ∈ (β̄, β)` passes through `β̄`.
* `fineLen_iter`, `fineLoc_iter` — fine localization of an iterate.
* `FineLexLT`, `lemma_2_40` — **Lemma 2.40** (= 5.9 of [16]): `α < β ↔ fineLoc α <lex fineLoc β`.
  `lemma_2_40'` has Wilken's hypotheses `α, β ∈ [τ, τ^∞) ∩ P`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-! ### Uniqueness of the split `η =NF η' + η₀` -/

/-- `(a + b) mod ω^(e+1) = (a mod ω^(e+1)) + b` for `b < ω^(e+1)`. -/
theorem add_mod_opow_succ {e a b : Ordinal.{0}} (hb : b < ω ^ (e + 1)) :
    (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
  have hD : ω ^ (e + 1) ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have hr : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt _ hD
  conv_lhs => rw [← div_add_mod a (ω ^ (e + 1)), add_assoc]
  rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hr hb)]

theorem principal_eq_opow {p : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0) :
    ∃ e : Ordinal.{0}, ω ^ e = p := by
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hP).resolve_left h0
  exact ⟨f, hf⟩

theorem dvd_add' {p a b : Ordinal.{0}} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a + b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, (mul_add _ _ _).symm⟩

/-- Two NF splits of the same ordinal cannot have ends `ω^e`, `ω^f` with `e < f`. -/
theorem IsLastSplit.not_lt_end {a b x e f : Ordinal.{0}} (ha : IsLastSplit a (ω ^ e) x)
    (hb : IsLastSplit b (ω ^ f) x) : ¬ e < f := by
  intro hef
  have h1 : ω ^ (e + 1) ∣ ω ^ f := opow_dvd_opow ω (Order.add_one_le_of_lt hef)
  have hdvd : ω ^ (e + 1) ∣ x := by
    rw [hb.1]; exact dvd_add' (h1.trans hb.2.2.2) h1
  have hlt : ω ^ e < ω ^ (e + 1) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl)
  have hm := add_mod_opow_succ (a := a) hlt
  rw [← ha.1, dvd_iff_mod_eq_zero.1 hdvd] at hm
  exact opow_ne_zero e omega0_ne_zero (le_antisymm (le_add_self.trans_eq hm.symm) zero_le)

/-- The split `η =NF η' + η₀` is unique. -/
theorem IsLastSplit.unique {a p b q x : Ordinal.{0}} (ha : IsLastSplit a p x)
    (hb : IsLastSplit b q x) : a = b ∧ p = q := by
  obtain ⟨e, rfl⟩ := principal_eq_opow ha.2.1 ha.2.2.1
  obtain ⟨f, rfl⟩ := principal_eq_opow hb.2.1 hb.2.2.1
  have hef : e = f := le_antisymm (not_lt.1 (hb.not_lt_end ha)) (not_lt.1 (ha.not_lt_end hb))
  subst hef
  refine ⟨?_, rfl⟩
  have hx : a + ω ^ e = b + ω ^ e := ha.1.symm.trans hb.1
  have hpos : (0 : Ordinal.{0}) < ω ^ e := opow_pos e omega0_pos
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hx ((dvd_add_le ha.2.2.2 hb.2.2.2 h).trans_lt
      (lt_add_of_pos_right b hpos)).ne
  · exact h
  · exact absurd hx.symm ((dvd_add_le hb.2.2.2 ha.2.2.2 h).trans_lt
      (lt_add_of_pos_right a hpos)).ne

theorem IsLastSplit.ne_zero {a p x : Ordinal.{0}} (h : IsLastSplit a p x) : x ≠ 0 := by
  rw [h.1]; exact ((pos_iff_ne_zero.2 h.2.2.1).trans_le le_add_self).ne'

/-- `lastSplit` returns *the* NF split. -/
theorem lastSplit_eq {a p x : Ordinal.{0}} (h : IsLastSplit a p x) : lastSplit x = (a, p) := by
  obtain ⟨h1, h2⟩ := (lastSplit_spec h.ne_zero).unique h
  exact Prod.ext h1 h2

/-- Appending below the end: if `η₀ ∣ η'` is principal, `r < η₀` and `r =NF r' + r₀`, then
`η' + r =NF (η' + r') + r₀`. -/
theorem IsLastSplit.append {η' η₀ r r' r₀ : Ordinal.{0}} (hP : IsPrincipal (· + ·) η₀)
    (h0 : η₀ ≠ 0) (hdvd : η₀ ∣ η') (hr : IsLastSplit r' r₀ r) (hrlt : r < η₀) :
    IsLastSplit (η' + r') r₀ (η' + r) := by
  refine ⟨by rw [add_assoc, ← hr.1], hr.2.1, hr.2.2.1, dvd_add' ?_ hr.2.2.2⟩
  obtain ⟨f, rfl⟩ := principal_eq_opow hP h0
  obtain ⟨g, hg⟩ := principal_eq_opow hr.2.1 hr.2.2.1
  have hlt : ω ^ g < ω ^ f := by rw [hg]; exact (le_add_self.trans_eq hr.1.symm).trans_lt hrlt
  rw [← hg]
  exact (opow_dvd_opow ω ((opow_lt_opow_iff_right one_lt_omega0).1 hlt).le).trans hdvd

/-! ### The gap property in the first case of Definition 2.34 -/

section Gap

variable (L : Ladder Ω)
include L

/-- A sup point over `Δ` is additively principal (first step of Lemma 2.30). -/
theorem IsSupPt.principal {Δ x : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hx : x < Ω 1)
    (hd : Δ + x < thetaLimSup Ω 1) (hs : IsSupPt Ω Δ x) : IsPrincipal (· + ·) x := by
  intro a b ha hb
  have hs' : max a b < x := max_lt ha hb
  have h2 := lt_thetaLim_add L hΔ (hs'.trans hx) (dom0_le L hΔ hx hd hs'.le)
  exact (thetaLim_principal L 0 _ ((le_max_left a b).trans_lt h2)
    ((le_max_right a b).trans_lt h2)).trans_le (hs _ hs')

/-- The gap property `FineGapAt Ω β` in the second alternative of Lemma 2.37, i.e. when
`β̄ = ϑτ(Δ + η') > βₙ₋₁`.  For `γ = ϑτ(ζ) ∈ (β̄, β)`:
* if `ζ ≥ Δ + η'`, then `ζ = Δ + η' + r` with `0 < r < η₀`, `γ` is in the first case of
  Definition 2.34 and `γ̄ = ϑτ(Δ + η' + r') ≥ β̄`;
* if `ζ < Δ + η'`, then the localization of `γ` runs through `βₙ₋₁` to some `γₙ ≥ β̄`, and
  `γ ≠ γₙ` (otherwise `β̄ ∈ Pτ(γ)` by descent, contradicting the maximality of `ζ`), so
  `γ̄ ≥ γₘ₋₁ ≥ γₙ ≥ β̄`. -/
theorem fineGapAt_of_first {β : Ordinal.{0}} (hβ : IsTheta0 Ω β) (hτ : Ω 0 < β)
    (hcase : loc Ω β (locLen Ω β - 1) < bar Ω β) : FineGapAt Ω β := by
  intro γ hγ h1 h2
  have h : BarFirst Ω β := by
    by_contra hn
    rw [bar_of_not_first hn] at hcase; exact lt_irrefl _ hcase
  obtain ⟨hΔ, hη, hd, -, -, hη', hd', -⟩ := first_data L hβ h
  have hsp := h.split
  have hbe : bar Ω β = thetaLim Ω 0 (argD Ω β + preE Ω β) := bar_of_first h
  obtain ⟨-, -, hlenb, hagree⟩ := (lemma_2_37 L hβ hτ).resolve_left hcase.ne'
  have hn1 : 1 ≤ locLen Ω β := one_le_locLen L hβ hτ
  obtain ⟨hζd, -, hζe⟩ := hγ.spec L
  have hbT : IsTheta0 Ω (bar Ω β) := bar_isTheta0 L hβ
  by_cases hA : argD Ω β + preE Ω β ≤ arg0 Ω γ
  · -- Case `ζ ≥ Δ + η'`.
    have hn' : locLen Ω β - 1 + 1 = locLen Ω β := by omega
    have hζlt : arg0 Ω γ < argD Ω β + argE Ω β := by
      have g := loc_gap L hβ (i := locLen Ω β - 1) (by omega) hζd
        (by rw [hζe]; exact hcase.trans h1) (by rw [hζe, hn', loc_locLen L hβ]; exact h2)
      rwa [hn', loc_locLen L hβ, ← argD_add_argE β] at g
    have hΔle : argD Ω β ≤ arg0 Ω γ := le_self_add.trans hA
    have hsplit : argD Ω β + (arg0 Ω γ - argD Ω β) = arg0 Ω γ := Ordinal.add_sub_cancel_of_le hΔle
    have hσ1 : preE Ω β ≤ arg0 Ω γ - argD Ω β :=
      (add_le_add_iff_left (argD Ω β)).1 (by rw [hsplit]; exact hA)
    have hσ2 : arg0 Ω γ - argD Ω β < argE Ω β :=
      (add_lt_add_iff_left (argD Ω β)).1 (by rw [hsplit]; exact hζlt)
    have hσΩ : arg0 Ω γ - argD Ω β < Ω 1 := hσ2.trans hη
    have hσne : arg0 Ω γ - argD Ω β ≠ preE Ω β := by
      intro e
      rw [e] at hsplit
      rw [← hζe, ← hsplit, ← hbe] at h1
      exact lt_irrefl _ h1
    have hrsplit : preE Ω β + (arg0 Ω γ - argD Ω β - preE Ω β) = arg0 Ω γ - argD Ω β :=
      Ordinal.add_sub_cancel_of_le hσ1
    have hr0 : arg0 Ω γ - argD Ω β - preE Ω β ≠ 0 := by
      intro e; rw [e, add_zero] at hrsplit; exact hσne hrsplit.symm
    have hrlt : arg0 Ω γ - argD Ω β - preE Ω β < endE Ω β := by
      refine (add_lt_add_iff_left (preE Ω β)).1 ?_
      rw [hrsplit, ← hsp.1]; exact hσ2
    have hrs := lastSplit_spec hr0
    have happ := IsLastSplit.append hsp.2.1 hsp.2.2.1 hsp.2.2.2 hrs hrlt
    rw [hrsplit] at happ
    -- the data of `γ`
    have hls := lvl_split0 L hΔ hσΩ
    rw [hsplit] at hls
    have hDγ : argD Ω γ = argD Ω β := hls.1
    have hEγ : argE Ω γ = arg0 Ω γ - argD Ω β := hls.2
    have hlγ : lastSplit (argE Ω γ) = (preE Ω β + (lastSplit (arg0 Ω γ - argD Ω β - preE Ω β)).1,
        (lastSplit (arg0 Ω γ - argD Ω β - preE Ω β)).2) := by
      rw [hEγ]; exact lastSplit_eq happ
    have hpreγ : preE Ω γ = preE Ω β + (lastSplit (arg0 Ω γ - argD Ω β - preE Ω β)).1 := by
      show (lastSplit (argE Ω γ)).1 = _
      rw [hlγ]
    set r := arg0 Ω γ - argD Ω β - preE Ω β with hr
    have hr'lt : (lastSplit r).1 < endE Ω β := (le_self_add.trans_eq hrs.1.symm).trans_lt hrlt
    have hpreΩ : preE Ω β + (lastSplit r).1 < Ω 1 := happ.lt.trans hσΩ
    have hfirst : BarFirst Ω γ := by
      refine ⟨by rw [hEγ]; exact happ.ne_zero, ?_⟩
      by_cases hr1 : endE Ω γ = 1
      · exact Or.inl hr1
      · right
        rw [hDγ, hpreγ]
        intro hs
        have hne1 : endE Ω β ≠ 1 := by
          intro e; rw [e] at hrlt; exact hr0 (Order.lt_one_iff.1 hrlt)
        by_cases hη0 : preE Ω β = 0
        · exact hne1 (h.end_eq_one hη0)
        by_cases hr'0 : (lastSplit r).1 = 0
        · rw [hr'0, add_zero] at hs
          exact (h.2.resolve_left hne1) hs
        · have hdx : argD Ω β + (preE Ω β + (lastSplit r).1) < thetaLimSup Ω 1 :=
            dom0_le L hΔ hη hd ((happ.lt.le).trans hσ2.le)
          have hP := IsSupPt.principal L hΔ hpreΩ hdx hs
          have h3 : preE Ω β < preE Ω β + (lastSplit r).1 :=
            lt_add_of_pos_right _ (pos_iff_ne_zero.2 hr'0)
          have h4 : (lastSplit r).1 < preE Ω β + (lastSplit r).1 :=
            (hr'lt.trans_le (hsp.le_pre hη0)).trans h3
          exact lt_irrefl _ (hP h3 h4)
    rw [bar_of_first hfirst, hDγ, hpreγ, hbe]
    exact thetaLim_add_le L hΔ le_self_add hpreΩ (dom0_le L hΔ hη hd ((happ.lt.le).trans hσ2.le))
  · -- Case `ζ < Δ + η'`.
    have hB : arg0 Ω γ < argD Ω β + preE Ω β := not_le.1 hA
    obtain ⟨hlen, hpre⟩ := loc_prefix_between L hbT hγ hβ h1.le h2.le (i := locLen Ω β - 1)
      (by rw [hlenb]; omega) (by omega) (fun j hj => hagree j (by omega))
    have hge : locLen Ω β ≤ locLen Ω γ := by
      by_contra hcon
      have e : locLen Ω γ = locLen Ω β - 1 := by omega
      have := loc_locLen L hγ
      rw [e, hpre _ le_rfl] at this
      rw [← this] at h1
      exact lt_asymm hcase h1
    -- `β̄ ≤ γₙ`
    have hγn : bar Ω β ≤ loc Ω γ (locLen Ω β) := by
      have hbn : loc Ω (bar Ω β) (locLen Ω β) = bar Ω β := by
        rw [← hlenb]; exact loc_locLen L hbT
      rcases loc_lex L hbT hγ h1 with ⟨-, hp⟩ | ⟨k, -, hkb, -, -, hklt⟩
      · exact (hbn.symm.trans (hp _ hlenb.ge)).le
      · rw [hlenb] at hkb
        rcases hkb.lt_or_eq with hk | rfl
        · rw [hagree k hk, ← hpre k (by omega)] at hklt
          exact absurd hklt (lt_irrefl _)
        · exact (hbn.symm.trans_lt hklt).le
    -- `γ ≠ γₙ`
    have hne : locLen Ω γ ≠ locLen Ω β := by
      intro hm
      have hprev : loc Ω γ (locLen Ω β - 1) = loc Ω β (locLen Ω β - 1) := hpre _ le_rfl
      have hlt' : loc Ω γ (locLen Ω β - 1) < γ := loc_lt_of_lt_locLen L hγ (by omega)
      have hγeq : locNext Ω γ (loc Ω γ (locLen Ω β - 1)) = γ := by
        rw [← loc_succ_of_lt hlt', show locLen Ω β - 1 + 1 = locLen Ω γ by omega]
        exact loc_locLen L hγ
      have s := locNext_spec L hγ hlt'
      rw [hγeq] at s
      have hmem : thetaLim Ω 0 (argD Ω β + preE Ω β) ∈ PSet Ω 0 0 γ := by
        refine descent L (fun x hx => IsTheta0.of_PSet L hγ.1 hx)
          (fun x hx => PSet_star_mem L hγ.1 hx) hd' γ hγ.self_mem
          (by rw [← hbe]; exact h1.le) fun x hx hle _ => ?_
        refine (s.2.2 x hx ?_).trans hB.le
        rw [hprev]; exact hcase.trans_le (by rw [hbe]; exact hle)
      have := s.2.2 _ hmem (by rw [hprev, ← hbe]; exact hcase)
      rw [arg0_thetaLim L hd'] at this
      exact absurd this (not_le.2 hB)
    have hgt : locLen Ω β < locLen Ω γ := lt_of_le_of_ne hge (Ne.symm hne)
    have hγτ : Ω 0 < γ := (Omega_le_bar L hβ).trans_lt h1
    have hγbar : loc Ω γ (locLen Ω γ - 1) ≤ bar Ω γ := by
      rcases lemma_2_37 L hγ hγτ with e | ⟨hlt, -⟩
      · exact e.ge
      · exact hlt.le
    have hmono : loc Ω γ (locLen Ω β) ≤ loc Ω γ (locLen Ω γ - 1) := by
      rcases (show locLen Ω β ≤ locLen Ω γ - 1 by omega).lt_or_eq with hl | hl
      · exact (loc_strictMono L hγ hl (by omega)).le
      · rw [hl]
    exact hγn.trans (hmono.trans hγbar)

/-- The gap property for every `β ∈ (τ, τ^∞) ∩ P`: each `ϑτ`-term `γ ∈ (β̄, β)` has `β̄ ≤ γ̄`. -/
theorem fineGapAt {β : Ordinal.{0}} (hβ : IsTheta0 Ω β) (hτ : Ω 0 < β) : FineGapAt Ω β := by
  rcases lemma_2_37 L hβ hτ with h | ⟨h, -⟩
  · exact fineGapAt_of_eq_loc L hβ hτ h
  · exact fineGapAt_of_first L hβ hτ h

end Gap

/-! ### Lemma 2.40 -/

theorem fineIter_add (α : Ordinal.{0}) (m k : ℕ) :
    fineIter Ω (fineIter Ω α k) m = fineIter Ω α (m + k) := by
  unfold fineIter; exact (Function.iterate_add_apply _ _ _ _).symm

/-- `(α₀, …, αₙ) <lex (β₀, …, βₘ)` for the τ-fine-localizations (`α₀ = β₀ = τ`; a proper initial
segment is smaller). -/
def FineLexLT (Ω : ℕ → Ordinal.{0}) (α β : Ordinal.{0}) : Prop :=
  (fineLen Ω α < fineLen Ω β ∧ ∀ i ≤ fineLen Ω α, fineLoc Ω α i = fineLoc Ω β i) ∨
    ∃ k, k ≤ fineLen Ω α ∧ k ≤ fineLen Ω β ∧ (∀ i < k, fineLoc Ω α i = fineLoc Ω β i) ∧
      fineLoc Ω α k < fineLoc Ω β k

theorem FineLexLT.irrefl (α : Ordinal.{0}) : ¬ FineLexLT Ω α α := by
  rintro (⟨h, -⟩ | ⟨k, -, -, -, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem FineLexLT.asymm {α β : Ordinal.{0}} (h1 : FineLexLT Ω α β) : ¬ FineLexLT Ω β α := by
  rintro h2
  rcases h1 with ⟨hl1, hp1⟩ | ⟨k1, hk1α, hk1β, hb1, hlt1⟩ <;>
    rcases h2 with ⟨hl2, hp2⟩ | ⟨k2, hk2β, hk2α, hb2, hlt2⟩
  · omega
  · rw [hp1 k2 hk2α] at hlt2; exact lt_irrefl _ hlt2
  · rw [hp2 k1 hk1β] at hlt1; exact lt_irrefl _ hlt1
  · rcases lt_trichotomy k1 k2 with h | rfl | h
    · rw [hb2 k1 h] at hlt1; exact lt_irrefl _ hlt1
    · exact lt_asymm hlt1 hlt2
    · rw [hb1 k2 h] at hlt2; exact lt_irrefl _ hlt2

section Lex

variable (L : Ladder Ω)
include L

theorem fineLen_iter {α : Ordinal.{0}} (hα : IsTheta0 Ω α) :
    ∀ k ≤ fineLen Ω α, fineLen Ω (fineIter Ω α k) + k = fineLen Ω α := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    have hb := fineLen_bar L (fineIter_isTheta0 L hα k) (Omega_lt_fineIter L hα (by omega))
    rw [fineIter_succ']
    omega

theorem fineLoc_iter {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {k : ℕ} (hk : k ≤ fineLen Ω α)
    {i : ℕ} (hi : i ≤ fineLen Ω (fineIter Ω α k)) :
    fineLoc Ω α i = fineLoc Ω (fineIter Ω α k) i := by
  have h := fineLen_iter L hα k hk
  unfold fineLoc
  rw [fineIter_add, show fineLen Ω α - i = fineLen Ω (fineIter Ω α k) - i + k by omega]

theorem fineIter_le {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {k : ℕ} (hk : k ≤ fineLen Ω α) :
    fineIter Ω α k ≤ α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact le_rfl
  · exact (fineIter_strictAnti L hα hk0 hk).le

/-- Through the gap property, the `·̄`-chain of every `α ∈ (b, β)` passes through `b`. -/
theorem fineChain_through {b β : Ordinal.{0}} (hb : Ω 0 ≤ b)
    (hgap : ∀ γ, IsTheta0 Ω γ → b < γ → γ < β → b ≤ bar Ω γ) :
    ∀ α, IsTheta0 Ω α → b < α → α < β →
      ∃ j, 1 ≤ j ∧ j ≤ fineLen Ω α ∧ fineIter Ω α j = b := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α IH => ?_
  intro hα h1 h2
  have hτ : Ω 0 < α := hb.trans_lt h1
  have hlen := fineLen_bar L hα hτ
  rcases (hgap α hα h1 h2).lt_or_eq with hlt | heq
  · have hbα := bar_lt L hα hτ
    obtain ⟨j, hj1, hj2, hj3⟩ := IH _ hbα (bar_isTheta0 L hα) hlt (hbα.trans h2)
    exact ⟨j + 1, by omega, by omega, by rw [fineIter_succ]; exact hj3⟩
  · exact ⟨1, le_rfl, by omega, by rw [fineIter_succ']; exact heq.symm⟩

/-- Lemma 2.40, `⇒`. -/
theorem fineLex_of_lt : ∀ β : Ordinal.{0}, IsTheta0 Ω β → ∀ α, IsTheta0 Ω α → α < β →
    FineLexLT Ω α β := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH => ?_
  intro hβ α hα hαβ
  have hτ : Ω 0 < β := hα.2.2.1.trans_lt hαβ
  have hbT := bar_isTheta0 L hβ
  have hbβ := bar_lt L hβ hτ
  have hfl := fineLen_bar L hβ hτ
  have hfb : ∀ i ≤ fineLen Ω (bar Ω β), fineLoc Ω β i = fineLoc Ω (bar Ω β) i :=
    fun i hi => fineLoc_bar L hβ hτ hi
  rcases lt_trichotomy α (bar Ω β) with hlt | heq | hgt
  · rcases IH _ hbβ hbT α hα hlt with ⟨hl, hp⟩ | ⟨k, hkα, hkb, hbelow, hk⟩
    · exact Or.inl ⟨by omega, fun i hi => by rw [hp i hi, hfb i (by omega)]⟩
    · refine Or.inr ⟨k, hkα, by omega, fun i hi => ?_, ?_⟩
      · rw [hbelow i hi, hfb i (by omega)]
      · rw [hfb k hkb]; exact hk
  · subst heq
    exact Or.inl ⟨by omega, fun i hi => (hfb i hi).symm⟩
  · obtain ⟨j, hj1, hj2, hj3⟩ := fineChain_through L (Omega_le_bar L hβ)
      (fineGapAt L hβ hτ) α hα hgt hαβ
    have hlenα := fineLen_iter L hα j hj2
    rw [hj3] at hlenα
    refine Or.inr ⟨fineLen Ω (bar Ω β) + 1, by omega, by omega, fun i hi => ?_, ?_⟩
    · have := fineLoc_iter L hα hj2 (i := i) (by rw [hj3]; omega)
      rw [this, hj3, hfb i (by omega)]
    · have e : fineLen Ω (bar Ω β) + 1 = fineLen Ω β := hfl.symm
      rw [e, fineLoc_top]
      unfold fineLoc
      rw [show fineLen Ω α - fineLen Ω β = j - 1 by omega]
      exact (fineIter_le L hα (by omega)).trans_lt hαβ

/-- **Lemma 2.40** (= 5.9 of [16]): for `α, β ∈ [τ, τ^∞) ∩ P` (here: `ϑτ`-terms),
`α < β` iff the τ-fine-localization of `α` is lexicographically below that of `β`. -/
theorem lemma_2_40 {α β : Ordinal.{0}} (hα : IsTheta0 Ω α) (hβ : IsTheta0 Ω β) :
    α < β ↔ FineLexLT Ω α β := by
  refine ⟨fineLex_of_lt L β hβ α hα, fun h => ?_⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (FineLexLT.irrefl α)
  · exact absurd h (fineLex_of_lt L α hα β hβ hgt).asymm

/-- Lemma 2.40 with Wilken's hypotheses `α, β ∈ [τ, τ^∞) ∩ P`. -/
theorem lemma_2_40' {α β : Ordinal.{0}} (hαP : IsPrincipal (· + ·) α)
    (hβP : IsPrincipal (· + ·) β) (hα1 : Ω 0 ≤ α) (hβ1 : Ω 0 ≤ β) (hα2 : α < oneInf Ω)
    (hβ2 : β < oneInf Ω) : α < β ↔ FineLexLT Ω α β :=
  lemma_2_40 L (isTheta0_of_lt_oneInf L hαP hα1 hα2) (isTheta0_of_lt_oneInf L hβP hβ1 hβ2)

end Lex

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.add_mod_opow_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.principal_eq_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.dvd_add'
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.not_lt_end
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.unique
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.ne_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.lastSplit_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.append
#print axioms LogicUnity.CrossRepo.Wilken2021.IsSupPt.principal
#print axioms LogicUnity.CrossRepo.Wilken2021.fineGapAt_of_first
#print axioms LogicUnity.CrossRepo.Wilken2021.fineGapAt
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_add
#print axioms LogicUnity.CrossRepo.Wilken2021.FineLexLT.irrefl
#print axioms LogicUnity.CrossRepo.Wilken2021.FineLexLT.asymm
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLen_iter
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLoc_iter
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_le
#print axioms LogicUnity.CrossRepo.Wilken2021.fineChain_through
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLex_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_40
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_40'
