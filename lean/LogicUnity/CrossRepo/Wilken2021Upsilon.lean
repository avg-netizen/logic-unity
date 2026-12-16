import LogicUnity.CrossRepo.Wilken2021Chi
import LogicUnity.CrossRepo.Wilken2021R2Bridge

/-!
# Wilken 2021, Definition 1.5: the operator `τ ↦ τ^∞` on all of `Ord` and the `υ`-hierarchy

Clean-room, ordinal-only.

* `baseΩ τ` — a canonical ladder over any `τ ∈ E₁ = {1} ∪ E`: `Ω₀ = τ` and
  `Ωₖ₊₁ = (succ^[k+1] (max ℵ₀ |τ|)).ord`, the `(k+1)`-st regular successor cardinal above
  `max ℵ₀ |τ|` (`baseLadder`).  `baseΩ_one : baseΩ 1 = stdΩ` (W1's standard ladder), and for
  countable `τ` the ladder agrees with `stdΩ` above level `0` (`baseΩ_succ_of_lt_omega1`).
* `infOp τ := oneInf (baseΩ τ)` — Wilken's `τ^∞ = Tτ ∩ Ω₁` (Convention 2.20).
  `infOp_one`, `lt_infOp`, `opow_infOp` (`τ^∞ ∈ E`), `infOp_lt_baseΩ_one` and
  `infOp_lt_omega1` (`τ^∞` is countable for countable `τ`).  The ladder-level facts behind
  them (`oneInf_isPrincipal`, `opow_lt_oneInf`, `opow_oneInf`) hold for every ladder.
* `upsilon` — **Definition 1.5** by `Ordinal.limitRecOn`: `υ₀ = 0`, `υ₁ = 1^∞`,
  `υ_{ξ+1} = (υ_ξ)^∞` (`ξ > 0`), `υ_λ = sup_{ι<λ} υ_ι`.
  `upsilon_eps` (every `υ_ξ`, `ξ > 0`, is an epsilon number), `upsilon_strictMono`,
  `upsilon_isNormal`, `upsilon_segment` (unique `υ`-segment of every ordinal),
  `upsilon_no_between` (`(τ, τ^∞) ∩ Im(υ) = ∅` for `τ ∈ Im(υ)`), and `upsilonOmegaSq = υ_{ω²}`.

Wilken's literal clause `υ₁ = υ₀^∞ = 0^∞` is degenerate (`τ = 0` is not a ladder base); following
the paper's own reading `υ₁ = 1^∞` (Definition 1.5 / Theorem 1.8), the successor step uses
`max υ_ξ 1` as base, which is `1` at `ξ = 0` and `υ_ξ` otherwise.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Ladder-level facts about `τ^∞ = oneInf Ω` -/

section OneInf

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

/-- `τ^∞` is additively principal (`Tτ` is closed under `+`). -/
theorem oneInf_isPrincipal : IsPrincipal (· + ·) (oneInf Ω) := by
  intro a b ha hb
  have ha1 := ha.trans (oneInf_lt L)
  have hb1 := hb.trans (oneInf_lt L)
  have hT := TLim.add ((TLim_zero_iff_lt_oneInf L ha1).2 ha) ((TLim_zero_iff_lt_oneInf L hb1).2 hb)
  exact (TLim_zero_iff_lt_oneInf L (L.principal 1 ha1 hb1)).1 hT

/-- `τ^∞` is closed under `ω^·`: `ω^α ≤ ϑτ(α) ∈ Tτ ∩ Ω₁` for `α < τ^∞`. -/
theorem opow_lt_oneInf {a : Ordinal.{0}} (ha : a < oneInf Ω) : ω ^ a < oneInf Ω := by
  have ha1 : a < Ω 1 := ha.trans (oneInf_lt L)
  have hT : TLim Ω 0 a := (TLim_zero_iff_lt_oneInf L ha1).2 ha
  have hθT : TLim Ω 0 (thetaLim Ω 0 a) := TLim.high le_rfl (ha1.trans (L.lt_succ 1)) hT
  have hθ1 : thetaLim Ω 0 a < Ω 1 := thetaLim_lt L (ha1.trans (Omega_lt_thetaLimSup L 0))
  exact (opow_le_thetaLim L (m := 0) ha1).trans_lt ((TLim_zero_iff_lt_oneInf L hθ1).1 hθT)

theorem one_lt_oneInf : 1 < oneInf Ω :=
  (Order.one_le_iff_pos.2 (L.pos 0)).trans_lt (Omega_zero_lt_oneInf L)

omit L in
/-- A succ-limit closed under `ω^·` is an epsilon number. -/
theorem opow_eq_self_of_closed {x : Ordinal.{0}} (hx : Order.IsSuccLimit x)
    (h : ∀ a < x, ω ^ a < x) : ω ^ x = x :=
  le_antisymm ((opow_le_of_isSuccLimit omega0_ne_zero hx).2 fun a ha => (h a ha).le)
    (right_le_opow x one_lt_omega0)

/-- `τ^∞` is an epsilon number (`τ^∞ ∈ E`). -/
theorem opow_oneInf : ω ^ oneInf Ω = oneInf Ω :=
  opow_eq_self_of_closed (isSuccLimit_of_isPrincipal_add (one_lt_oneInf L) (oneInf_isPrincipal L))
    fun _ ha => opow_lt_oneInf L ha

end OneInf

/-! ### Epsilon numbers -/

/-- `τ ∈ E₁ = {1} ∪ E`. -/
def IsE1 (τ : Ordinal.{0}) : Prop := τ = 1 ∨ ω ^ τ = τ

theorem one_lt_of_eps {e : Ordinal.{0}} (h : ω ^ e = e) : 1 < e := by
  have he0 : e ≠ 0 := by rintro rfl; rw [opow_zero] at h; exact one_ne_zero h
  have h1 : (1 : Ordinal.{0}) ≤ e := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 he0)
  calc (1 : Ordinal.{0}) < ω := one_lt_omega0
    _ = ω ^ (1 : Ordinal.{0}) := (opow_one ω).symm
    _ ≤ ω ^ e := opow_le_opow_right omega0_pos h1
    _ = e := h

theorem isSuccLimit_of_eps {e : Ordinal.{0}} (h : ω ^ e = e) : Order.IsSuccLimit e :=
  isSuccLimit_of_isPrincipal_add (one_lt_of_eps h) (principal_of_eps h)

/-- An ordinal `x ≠ 0` such that every `a < x` lies below an epsilon number `e ≤ x` is itself
an epsilon number. -/
theorem opow_eq_self_of_cofinal {x : Ordinal.{0}} (hx : x ≠ 0)
    (h : ∀ a < x, ∃ e, ω ^ e = e ∧ a < e ∧ e ≤ x) : ω ^ x = x := by
  have hlim : Order.IsSuccLimit x := by
    rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨hx, fun a ha => ?_⟩
    obtain ⟨e, he, hae, hex⟩ := h a ha
    exact ((isSuccLimit_of_eps he).succ_lt hae).trans_le hex
  refine opow_eq_self_of_closed hlim fun a ha => ?_
  obtain ⟨e, he, hae, hex⟩ := h a ha
  calc ω ^ a < ω ^ e := (opow_lt_opow_iff_right one_lt_omega0).2 hae
    _ = e := he
    _ ≤ x := hex

theorem ord_add_one_ne_zero (ξ : Ordinal.{0}) : ξ + 1 ≠ 0 :=
  (zero_le.trans_lt (lt_add_one ξ)).ne'

theorem isE1_max {u : Ordinal.{0}} (h : u = 0 ∨ ω ^ u = u) : IsE1 (max u 1) := by
  rcases h with rfl | h
  · left; exact max_eq_right zero_le_one
  · right
    rw [max_eq_left (one_lt_of_eps h).le, h]

/-! ### The base ladder `baseΩ τ` -/

/-- `max ℵ₀ |τ|`, the cardinal above which `Ω₁, Ω₂, …` are taken. -/
noncomputable def baseCard (τ : Ordinal.{0}) : Cardinal.{0} := max ℵ₀ τ.card

/-- The canonical ladder over `τ`: `Ω₀ = τ`, `Ωₖ₊₁ = (succ^[k+1] (max ℵ₀ |τ|)).ord`. -/
noncomputable def baseΩ (τ : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => τ
  | k + 1 => (Order.succ^[k + 1] (baseCard τ)).ord

@[simp] theorem baseΩ_zero (τ : Ordinal.{0}) : baseΩ τ 0 = τ := rfl

theorem baseΩ_succ (τ : Ordinal.{0}) (k : ℕ) :
    baseΩ τ (k + 1) = (Order.succ^[k + 1] (baseCard τ)).ord := rfl

theorem le_iterate_succ (c : Cardinal.{0}) (k : ℕ) : c ≤ Order.succ^[k] c := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (Order.le_succ _)

theorem aleph0_le_iterate (τ : Ordinal.{0}) (k : ℕ) : ℵ₀ ≤ Order.succ^[k] (baseCard τ) :=
  (le_max_left _ _).trans (le_iterate_succ _ k)

/-- For `τ ∈ E₁`, `baseΩ τ` satisfies the hypotheses of Wilken 2021 §2.1. -/
theorem baseLadder {τ : Ordinal.{0}} (hτ : IsE1 τ) : Ladder (baseΩ τ) where
  zero_pos := by
    rcases hτ with rfl | h
    · exact zero_lt_one
    · rw [baseΩ_zero, ← h]; exact opow_pos _ omega0_pos
  principal_zero := by
    rcases hτ with rfl | h
    · exact isPrincipal_add_one
    · show IsPrincipal (· + ·) τ
      rw [← h]; exact isPrincipal_add_omega0_opow τ
  card_ord m := by rw [baseΩ_succ, card_ord]
  regular m := by
    rw [baseΩ_succ, card_ord, Function.iterate_succ_apply']
    exact isRegular_succ (aleph0_le_iterate τ m)
  aleph0_lt m := by
    rw [baseΩ_succ, card_ord, Function.iterate_succ_apply']
    exact (aleph0_le_iterate τ m).trans_lt (Order.lt_succ _)
  card_lt m := by
    cases m with
    | zero =>
      rw [baseΩ_zero, baseΩ_succ, card_ord, Function.iterate_succ_apply',
        Function.iterate_zero_apply]
      exact (le_max_right ℵ₀ τ.card).trans_lt (Order.lt_succ (baseCard τ))
    | succ m =>
      rw [baseΩ_succ, baseΩ_succ, card_ord, card_ord, Function.iterate_succ_apply' _ (m + 1)]
      exact Order.lt_succ _

theorem iterate_succ_aleph0 (k : ℕ) : Order.succ^[k] ℵ₀ = ℵ_ (k : Ordinal.{0}) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, aleph_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, succ_aleph, Nat.cast_succ]

theorem baseCard_of_card_le {τ : Ordinal.{0}} (h : τ.card ≤ ℵ₀) : baseCard τ = ℵ₀ :=
  max_eq_left h

/-- `baseΩ 1` is W1's standard ladder `stdΩ` (`Ω₀ = 1`, `Ωₖ₊₁ = ω_{k+1}`). -/
theorem baseΩ_one : baseΩ 1 = stdΩ := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    rw [baseΩ_succ, stdΩ_succ, baseCard_of_card_le (by rw [card_one]; exact one_le_aleph0),
      iterate_succ_aleph0, ord_aleph, Nat.cast_succ]

theorem card_le_aleph0_of_lt_omega1 {τ : Ordinal.{0}} (h : τ < ω₁) : τ.card ≤ ℵ₀ := by
  have h1 : τ.card < ℵ_ 1 := lt_omega_iff_card_lt.1 h
  rw [show (1 : Ordinal.{0}) = 0 + 1 from (zero_add 1).symm, ← succ_aleph, aleph_zero] at h1
  exact Order.lt_succ_iff.1 h1

/-- For countable `τ` the ladder over `τ` is `stdΩ` above level `0`: `Ωₖ₊₁ = ω_{k+1}`. -/
theorem baseΩ_succ_of_lt_omega1 {τ : Ordinal.{0}} (h : τ < ω₁) (k : ℕ) :
    baseΩ τ (k + 1) = stdΩ (k + 1) := by
  rw [← baseΩ_one, baseΩ_succ, baseΩ_succ, baseCard_of_card_le (card_le_aleph0_of_lt_omega1 h),
    baseCard_of_card_le (by rw [card_one]; exact one_le_aleph0)]

/-! ### `τ^∞` on all of `Ord` -/

/-- Wilken's `τ^∞ = Tτ ∩ Ω₁` (Convention 2.20), computed over the canonical ladder `baseΩ τ`. -/
noncomputable def infOp (τ : Ordinal.{0}) : Ordinal.{0} := oneInf (baseΩ τ)

theorem infOp_one : infOp 1 = oneInf stdΩ := by rw [infOp, baseΩ_one]

theorem lt_infOp {τ : Ordinal.{0}} (hτ : IsE1 τ) : τ < infOp τ :=
  Omega_zero_lt_oneInf (baseLadder hτ)

/-- `τ^∞` is an epsilon number. -/
theorem opow_infOp {τ : Ordinal.{0}} (hτ : IsE1 τ) : ω ^ infOp τ = infOp τ :=
  opow_oneInf (baseLadder hτ)

theorem isE1_infOp {τ : Ordinal.{0}} (hτ : IsE1 τ) : IsE1 (infOp τ) := Or.inr (opow_infOp hτ)

/-- `τ^∞ < (max ℵ₀ |τ|)⁺`, i.e. `|τ^∞| ≤ max ℵ₀ |τ|`. -/
theorem infOp_lt_baseΩ_one {τ : Ordinal.{0}} (hτ : IsE1 τ) :
    infOp τ < (Order.succ (max ℵ₀ τ.card)).ord :=
  oneInf_lt (baseLadder hτ)

/-- `τ^∞` is countable whenever `τ` is. -/
theorem infOp_lt_omega1 {τ : Ordinal.{0}} (hτ : IsE1 τ) (h : τ < ω₁) : infOp τ < ω₁ := by
  have := oneInf_lt (baseLadder hτ)
  rw [baseΩ_succ_of_lt_omega1 h 0] at this
  exact this.trans_eq stdΩ_one

/-! ### Definition 1.5: the `υ`-hierarchy -/

/-- **Definition 1.5** (modified 9.1 of [55]): `υ₀ = 0`, `υ_{ξ+1} = (max υ_ξ 1)^∞`
(`= 1^∞` at `ξ = 0`, `= (υ_ξ)^∞` for `ξ > 0`), `υ_λ = sup_{ι<λ} υ_ι`. -/
noncomputable def upsilon (ξ : Ordinal.{0}) : Ordinal.{0} :=
  @Ordinal.limitRecOn (fun _ => Ordinal.{0}) ξ 0 (fun _ u => infOp (max u 1))
    (fun o _ f => ⨆ ι : Iio o, f ι.1 ι.2)

theorem upsilon_zero : upsilon 0 = 0 := by
  unfold upsilon; exact limitRecOn_zero _ _ _

theorem upsilon_add_one (ξ : Ordinal.{0}) : upsilon (ξ + 1) = infOp (max (upsilon ξ) 1) := by
  unfold upsilon; rw [limitRecOn_add_one]

theorem upsilon_limit {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    upsilon o = ⨆ ι : Iio o, upsilon ι.1 := by
  unfold upsilon; rw [limitRecOn_limit _ _ _ _ ho]

/-- `υ₁ = 1^∞`. -/
theorem upsilon_one : upsilon 1 = infOp 1 := by
  have := upsilon_add_one 0
  rwa [zero_add, upsilon_zero, max_eq_right zero_le_one] at this

/-- `υ₁ = 1^∞ = oneInf stdΩ`. -/
theorem upsilon_one_eq : upsilon 1 = oneInf stdΩ := by rw [upsilon_one, infOp_one]

theorem upsilon_le_of_lt_limit {a o : Ordinal.{0}} (ho : Order.IsSuccLimit o) (h : a < o) :
    upsilon a ≤ upsilon o := by
  rw [upsilon_limit ho]
  exact Ordinal.le_iSup (fun ι : Iio o => upsilon ι.1) ⟨a, h⟩

theorem upsilon_lt_add_one {ξ : Ordinal.{0}} (h : upsilon ξ = 0 ∨ ω ^ upsilon ξ = upsilon ξ) :
    upsilon ξ < upsilon (ξ + 1) := by
  rw [upsilon_add_one]
  exact (le_max_left _ _).trans_lt (lt_infOp (isE1_max h))

/-- **Every `υ_ξ` with `ξ > 0` is an epsilon number.** -/
theorem upsilon_eps : ∀ ξ : Ordinal.{0}, ξ ≠ 0 → ω ^ upsilon ξ = upsilon ξ := by
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero => exact fun h => absurd rfl h
  | add_one o ih =>
    intro _
    rw [upsilon_add_one]
    refine opow_infOp (isE1_max ?_)
    by_cases ho : o = 0
    · left; rw [ho, upsilon_zero]
    · exact Or.inr (ih ho)
  | limit o ho ih =>
    intro hne
    have hzero : ∀ ι < o, upsilon ι = 0 ∨ ω ^ upsilon ι = upsilon ι := fun ι hι => by
      by_cases h0 : ι = 0
      · left; rw [h0, upsilon_zero]
      · exact Or.inr (ih ι hι h0)
    refine opow_eq_self_of_cofinal ?_ fun a ha => ?_
    · have h1 : (1 : Ordinal.{0}) < o := one_lt_of_isSuccLimit ho
      have := upsilon_le_of_lt_limit ho h1
      rw [upsilon_one] at this
      exact (zero_lt_one.trans ((lt_infOp (Or.inl rfl)).trans_le this)).ne'
    · rw [upsilon_limit ho] at ha
      obtain ⟨⟨ι, hι⟩, hι'⟩ := Ordinal.lt_iSup_iff.1 ha
      have hι1 : ι + 1 < o := by
        have := ho.succ_lt hι; rwa [Order.succ_eq_add_one] at this
      refine ⟨upsilon (ι + 1), ih (ι + 1) hι1 (ord_add_one_ne_zero ι), ?_,
        upsilon_le_of_lt_limit ho hι1⟩
      exact hι'.trans (upsilon_lt_add_one (hzero ι hι))

theorem upsilon_zero_or_eps (ξ : Ordinal.{0}) : upsilon ξ = 0 ∨ ω ^ upsilon ξ = upsilon ξ := by
  by_cases h : ξ = 0
  · left; rw [h, upsilon_zero]
  · exact Or.inr (upsilon_eps ξ h)

/-- Every successor `υ_{ξ+1}` is an epsilon number. -/
theorem upsilon_succ_eps (ξ : Ordinal.{0}) : ω ^ upsilon (ξ + 1) = upsilon (ξ + 1) :=
  upsilon_eps _ (ord_add_one_ne_zero ξ)

theorem isE1_upsilon {ξ : Ordinal.{0}} (h : ξ ≠ 0) : IsE1 (upsilon ξ) := Or.inr (upsilon_eps ξ h)

/-- `υ_{ξ+1} = (υ_ξ)^∞` for `ξ > 0`. -/
theorem upsilon_succ {ξ : Ordinal.{0}} (h : ξ ≠ 0) : upsilon (ξ + 1) = infOp (upsilon ξ) := by
  rw [upsilon_add_one, max_eq_left (one_lt_of_eps (upsilon_eps ξ h)).le]

theorem upsilon_strictMono : StrictMono upsilon := by
  intro a b
  induction b using Ordinal.limitRecOn generalizing a with
  | zero => exact fun h => absurd h (not_lt.2 zero_le)
  | add_one b ih =>
    intro h
    rcases (Order.lt_add_one_iff.1 h).lt_or_eq with h' | rfl
    · exact (ih h').trans (upsilon_lt_add_one (upsilon_zero_or_eps b))
    · exact upsilon_lt_add_one (upsilon_zero_or_eps a)
  | limit b hb _ =>
    intro h
    have ha1 : a + 1 < b := by
      have := hb.succ_lt h; rwa [Order.succ_eq_add_one] at this
    exact (upsilon_lt_add_one (upsilon_zero_or_eps a)).trans_le (upsilon_le_of_lt_limit hb ha1)

/-- **`υ` is a normal function on `Ord`.** -/
theorem upsilon_isNormal : Order.IsNormal upsilon := by
  rw [Order.isNormal_iff]
  refine ⟨upsilon_strictMono, fun o ho a ha => ?_⟩
  rw [upsilon_limit ho]
  exact Ordinal.iSup_le fun ι => ha ι.1 ι.2

theorem le_upsilon (ξ : Ordinal.{0}) : ξ ≤ upsilon ξ := upsilon_strictMono.le_apply

/-- **Unique `υ`-segment decomposition**: every ordinal `α` lies in exactly one segment
`[υ_ξ, υ_{ξ+1})`.  (This subsumes "`α = υ_λ` for a limit `λ`, or `α` lies in a unique
segment": the first alternative is the case `υ_ξ = α`, `ξ` limit.) -/
theorem upsilon_segment (α : Ordinal.{0}) : ∃! ξ, upsilon ξ ≤ α ∧ α < upsilon (ξ + 1) := by
  have hne : {ξ | α < upsilon ξ}.Nonempty :=
    ⟨α + 1, (lt_add_one α).trans_le (le_upsilon _)⟩
  set ξ₀ := sInf {ξ | α < upsilon ξ} with hξ₀
  have hmem : α < upsilon ξ₀ := csInf_mem hne
  have hmin : ∀ ξ, α < upsilon ξ → ξ₀ ≤ ξ := fun ξ h => csInf_le' h
  have huniq : ∀ ξ ξ', upsilon ξ ≤ α → α < upsilon (ξ + 1) →
      upsilon ξ' ≤ α → α < upsilon (ξ' + 1) → ¬ ξ < ξ' := by
    intro ξ ξ' _ h2 h3 _ hlt
    have := upsilon_strictMono.monotone (Order.add_one_le_of_lt hlt)
    exact absurd (h2.trans_le (this.trans h3)) (lt_irrefl _)
  rcases zero_or_succ_or_isSuccLimit ξ₀ with h0 | ⟨ξ, hξ⟩ | hl
  · rw [h0, upsilon_zero] at hmem; exact absurd hmem (not_lt.2 zero_le)
  · rw [← hξ, Order.succ_eq_add_one] at hmem hmin
    have hle : upsilon ξ ≤ α := by
      by_contra hc
      exact absurd (hmin ξ (not_le.1 hc)) (not_le.2 (lt_add_one ξ))
    refine ⟨ξ, ⟨hle, hmem⟩, fun ξ' h' => ?_⟩
    rcases lt_trichotomy ξ' ξ with hlt | heq | hgt
    · exact absurd hlt (huniq ξ' ξ h'.1 h'.2 hle hmem)
    · exact heq
    · exact absurd hgt (huniq ξ ξ' hle hmem h'.1 h'.2)
  · exfalso
    rw [upsilon_limit hl] at hmem
    obtain ⟨⟨ι, hι⟩, hι'⟩ := Ordinal.lt_iSup_iff.1 hmem
    exact absurd (hmin ι hι') (not_le.2 hι)

/-- The segment of `α`, made explicit: `α ∈ [0, 1^∞)` (index `0`) or
`α ∈ [υ_ξ, (υ_ξ)^∞)` for a unique `ξ > 0`. -/
theorem upsilon_segment_cases (α : Ordinal.{0}) :
    α < infOp 1 ∨ ∃! ξ, ξ ≠ 0 ∧ upsilon ξ ≤ α ∧ α < infOp (upsilon ξ) := by
  obtain ⟨ξ, ⟨h1, h2⟩, hu⟩ := upsilon_segment α
  by_cases h0 : ξ = 0
  · left
    rw [h0, zero_add, upsilon_one] at h2; exact h2
  · right
    refine ⟨ξ, ⟨h0, h1, by rwa [← upsilon_succ h0]⟩, fun ξ' h' => ?_⟩
    exact hu ξ' ⟨h'.2.1, by rw [upsilon_succ h'.1]; exact h'.2.2⟩

/-- `(τ, τ^∞) ∩ Im(υ) = ∅` for `τ = υ_ξ`, `ξ > 0` (the remark before Definition 3.15). -/
theorem upsilon_no_between {ξ ζ : Ordinal.{0}} (h : ξ ≠ 0) :
    ¬ (upsilon ξ < upsilon ζ ∧ upsilon ζ < infOp (upsilon ξ)) := by
  rintro ⟨h1, h2⟩
  rw [← upsilon_succ h] at h2
  have a := upsilon_strictMono.lt_iff_lt.1 h1
  have b := upsilon_strictMono.lt_iff_lt.1 h2
  exact absurd (Order.add_one_le_of_lt a) (not_le.2 b)

/-- `(υ_ξ)^∞ ∈ Im(υ)` and, iterating, Definition 3.15's `µ_{τ^∞} = (τ^∞)^∞`:
`((υ_ξ)^∞)^∞ = υ_{ξ+2}` for `ξ > 0`. -/
theorem infOp_infOp_upsilon {ξ : Ordinal.{0}} (h : ξ ≠ 0) :
    infOp (infOp (upsilon ξ)) = upsilon (ξ + 2) := by
  rw [← upsilon_succ h, ← upsilon_succ (ord_add_one_ne_zero ξ), add_assoc, one_add_one_eq_two]

/-- Countable stages stay countable at successors: `υ_ξ < ω₁ → υ_{ξ+1} < ω₁`. -/
theorem upsilon_add_one_lt_omega1 {ξ : Ordinal.{0}} (h : upsilon ξ < ω₁) :
    upsilon (ξ + 1) < ω₁ := by
  rw [upsilon_add_one]
  refine infOp_lt_omega1 (isE1_max (upsilon_zero_or_eps ξ)) (max_lt h ?_)
  rw [← stdΩ_one]; exact stdLadder.one_lt 0

/-- `υ_{ω²}`, the supremum of the `υ_ξ`, `ξ < ω²` (Wilken 2020's least `<₃`-source landmark
lies at this level; that identification is not formalized here). -/
noncomputable def upsilonOmegaSq : Ordinal.{0} := upsilon (ω ^ (2 : Ordinal.{0}))

theorem isSuccLimit_omega0_sq : Order.IsSuccLimit (ω ^ (2 : Ordinal.{0})) :=
  isSuccLimit_opow_left isSuccLimit_omega0 two_ne_zero

theorem upsilonOmegaSq_eq_iSup :
    upsilonOmegaSq = ⨆ ι : Iio (ω ^ (2 : Ordinal.{0})), upsilon ι.1 :=
  upsilon_limit isSuccLimit_omega0_sq

theorem opow_upsilonOmegaSq : ω ^ upsilonOmegaSq = upsilonOmegaSq :=
  upsilon_eps _ (opow_ne_zero _ omega0_ne_zero)

theorem upsilon_lt_upsilonOmegaSq {ξ : Ordinal.{0}} (h : ξ < ω ^ (2 : Ordinal.{0})) :
    upsilon ξ < upsilonOmegaSq :=
  upsilon_strictMono h

/-! ### Lemma 3.5(a) needs `τ ∈ E`: the `logend` clause fails at `τ = 1` -/

/-- For `τ = 1` and `δ = 1^∞` (an epsilon number below `Ω₁`), `α := ω^(δ+1) = ϑ₀(δ)` is a
principal number in `(τ, Ω₁)` with `χ₁(logend α) = χ₁(δ + 1) = χ₁(1) = 1` but
`χ₁(α) = χ₁(0) = 0` (`δ` is a sup point).  So the hypothesis `τ ∈ E` of Def 3.3 / Lemma 3.5
cannot be weakened to `τ ∈ E₁`. -/
theorem lemma_3_5a_logend_fails_at_one :
    ∃ α : Ordinal.{0}, IsPrincipal (· + ·) α ∧ stdΩ 0 < α ∧ α < stdΩ 1 ∧
      chi stdΩ (logend α) = 1 ∧ chi stdΩ α = 0 := by
  set δ := oneInf stdΩ with hδdef
  have hδ : ω ^ δ = δ := opow_oneInf stdLadder
  have hδ1 : δ < stdΩ 1 := oneInf_lt stdLadder
  have h1δ : (1 : Ordinal.{0}) < δ := one_lt_oneInf stdLadder
  have hlog : log ω (stdΩ 0) = 0 := by rw [stdΩ_zero, log_one_right]
  have hθ : thetaLim stdΩ 0 δ = ω ^ (δ + 1) := by
    rw [thetaLim_zero_eq_opow stdLadder δ hδ1, hlog,
      expoT_of_tail ⟨δ, 0, hδ, by rw [opow_zero]; exact h1δ, by rw [Nat.cast_zero, add_zero]⟩]
  have hP : IsPrincipal (· + ·) (ω ^ (δ + 1)) := isPrincipal_add_omega0_opow _
  have h0 : ω ^ (δ + 1) ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have hlt1 : ω ^ (δ + 1) < stdΩ 1 := by
    rw [← hθ]; exact thetaLim_lt stdLadder (hδ1.trans (Omega_lt_thetaLimSup stdLadder 0))
  refine ⟨ω ^ (δ + 1), hP, ?_, hlt1, ?_, ?_⟩
  · rw [stdΩ_zero]
    exact h1δ.trans_le ((right_le_opow δ one_lt_omega0).trans
      (opow_le_opow_right omega0_pos le_self_add))
  · have hl : logend (ω ^ (δ + 1)) = δ + 1 := by
      have h := opow_logend_of_principal hP h0
      calc logend (ω ^ (δ + 1)) = log ω (ω ^ logend (ω ^ (δ + 1))) :=
            (log_opow one_lt_omega0 _).symm
        _ = δ + 1 := by rw [h, log_opow one_lt_omega0]
    rw [hl, chi_add stdLadder δ one_ne_zero]
    exact chi_Omega0
  · have hS : IsSupPtAt stdΩ 0 0 δ := by
      intro σ hσ
      rw [zero_add, thetaLim_zero_eq_opow stdLadder σ (hσ.trans hδ1), hlog]
      refine le_of_lt ?_
      conv_rhs => rw [← hδ]
      refine (opow_lt_opow_iff_right one_lt_omega0).2 ?_
      by_cases hT : EpsTail (ω ^ (0 : Ordinal.{0})) σ
      · rw [expoT_of_tail hT]
        have hl := (isSuccLimit_of_eps hδ).succ_lt hσ
        rwa [Order.succ_eq_add_one] at hl
      · rw [expoT_of_not_tail hT, zero_add]; exact hσ
    have hd : (0 : Ordinal.{0}) + δ < thetaLimSup stdΩ (0 + 1) := by
      rw [zero_add]; exact hδ1.trans (Omega_lt_thetaLimSup stdLadder 0)
    have hne : (0 : Ordinal.{0}) + δ ≠ 0 := by
      rw [zero_add]; exact (zero_lt_one.trans h1δ).ne'
    rw [← hθ, ← zero_add δ, chi_theta stdLadder (dvd_zero _) hδ1 hd (fun _ => hne),
      if_pos (Or.inl hS)]
    exact chi_of_lt stdLadder.zero_pos

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.oneInf_isPrincipal
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_lt_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.one_lt_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_eq_self_of_closed
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.one_lt_of_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.isSuccLimit_of_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_eq_self_of_cofinal
#print axioms LogicUnity.CrossRepo.Wilken2021.ord_add_one_ne_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.isE1_max
#print axioms LogicUnity.CrossRepo.Wilken2021.baseΩ_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.baseΩ_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.le_iterate_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.aleph0_le_iterate
#print axioms LogicUnity.CrossRepo.Wilken2021.baseLadder
#print axioms LogicUnity.CrossRepo.Wilken2021.iterate_succ_aleph0
#print axioms LogicUnity.CrossRepo.Wilken2021.baseCard_of_card_le
#print axioms LogicUnity.CrossRepo.Wilken2021.baseΩ_one
#print axioms LogicUnity.CrossRepo.Wilken2021.card_le_aleph0_of_lt_omega1
#print axioms LogicUnity.CrossRepo.Wilken2021.baseΩ_succ_of_lt_omega1
#print axioms LogicUnity.CrossRepo.Wilken2021.infOp_one
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_infOp
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_infOp
#print axioms LogicUnity.CrossRepo.Wilken2021.isE1_infOp
#print axioms LogicUnity.CrossRepo.Wilken2021.infOp_lt_baseΩ_one
#print axioms LogicUnity.CrossRepo.Wilken2021.infOp_lt_omega1
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_add_one
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_limit
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_one
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_one_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_le_of_lt_limit
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_lt_add_one
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_zero_or_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_succ_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.isE1_upsilon
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_strictMono
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_isNormal
#print axioms LogicUnity.CrossRepo.Wilken2021.le_upsilon
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_segment
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_segment_cases
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_no_between
#print axioms LogicUnity.CrossRepo.Wilken2021.infOp_infOp_upsilon
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_add_one_lt_omega1
#print axioms LogicUnity.CrossRepo.Wilken2021.isSuccLimit_omega0_sq
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilonOmegaSq_eq_iSup
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_upsilonOmegaSq
#print axioms LogicUnity.CrossRepo.Wilken2021.upsilon_lt_upsilonOmegaSq
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_3_5a_logend_fails_at_one
