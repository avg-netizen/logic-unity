import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Ordinal
import R1Calculator.Correctness

/-!
# Non-Circular Kunen Measure Comparison & Club-Seed Coiteration Termination

Addresses Component 7 of the I-1 programme (`I1-FRONTIER.md`, `ACTIVE-LANES.md`):
replaces the circular `CoiterSystem.hull_coherence` assumption of A-R1234
(`RnMitchellCoiteration.lean`) with a genuine, non-circular, ZFC-consistent
formalization of Kunen's club/seed argument for linear iterations of normal
measures at a regular uncountable cardinal `θ`.

## Main Results

1. **Club sets below a regular uncountable cardinal `θ`:**
   - `IsClub θ C`, `isClub_inter`: the intersection of two clubs in `θ.ord` is a club.
   - `isClub_fixedPoints_of_isNormal`: the fixed-point set of any normal function
     preserving `< θ.ord` is a club in `θ.ord`.
   - `isClub_common_fixedPoints`: the common fixed points of two normal functions
     preserving `< θ.ord` form a club in `θ.ord`.
   - `isClub_range_of_isNormal`: the image `f '' Set.Iio θ.ord` of a normal function
     preserving `< θ.ord` is a club in `θ.ord`.

2. **Non-circular `IteratedMeasure θ` interface & Kunen's Agreement Theorem:**
   - Captures the genuine axioms of a linear iteration of a normal measure up to
     `θ.ord`: normality of the critical points, ultrafilter structure on stage
     domains `dom α`, pushforward coherence (`embSet`), direct-limit property at
     `θ.ord`, and the normal-measure **seed property**
     `crit α ∈ embSet h.le X₀ ↔ X₀ ∈ meas α` (`α < β`).
   - `tail_iff_mem_meas`: every `X ∈ dom θ.ord` agrees with `X ∈ meas θ.ord` on a
     tail of the critical-point sequence.
   - `kunen_measure_agreement`: for any two `IteratedMeasure θ` structures `M, N`
     and any common set `X ∈ M.dom θ.ord ∩ N.dom θ.ord`,
     `X ∈ M.meas θ.ord ↔ X ∈ N.meas θ.ord`.
   - `kunen_no_limit_disagreement`: no common set can witness disagreement between
     `M.meas θ.ord` and `N.meas θ.ord` (hence a linear coiteration of two normal
     measures cannot persist through `θ.ord` with a common disagreeing set).

3. **ZFC Consistency Witness (`tailIteratedMeasure θ`):**
   - Explicit instantiation for every regular uncountable cardinal `θ` using
     `crit α = ω ^ (1 + α)` and the eventually-constant tail ultrafilter, proving
     in ZFC that `IteratedMeasure θ` is non-vacuous and free of contradictions.

4. **`R1Calculator` decidable checks below `ε₀` (`by decide`):**
   - Checks `endpoint` / `intervalCheck` for the first values `ω^1, ω^2, ω^ω` of
     the `crit` witness.
-/

namespace LogicUnity.CrossRepo.RnKunenMeasureComparison

open Classical Ordinal Set
open scoped Ordinal Cardinal

/-! ### §1. Club Sets Below a Regular Uncountable Cardinal `θ` -/

/-- A subset `C ⊆ θ.ord` is closed and unbounded (club) in `θ.ord`. -/
structure IsClub (θ : Cardinal.{0}) (C : Set Ordinal.{0}) : Prop where
  subset : ∀ α ∈ C, α < θ.ord
  unbounded : ∀ β < θ.ord, ∃ α ∈ C, β ≤ α
  closed : ∀ α < θ.ord, Order.IsSuccLimit α →
    (∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C

lemma IsClub.nonempty {θ : Cardinal.{0}} (hθ : 0 < θ) {C : Set Ordinal.{0}}
    (hC : IsClub θ C) : C.Nonempty := by
  have h0 : (0 : Ordinal.{0}) < θ.ord := by
    rw [← Cardinal.ord_zero]
    exact Cardinal.ord_lt_ord.mpr hθ
  obtain ⟨α, hα, _⟩ := hC.unbounded 0 h0
  exact ⟨α, hα⟩

lemma isSuccLimit_ord_of_infinite {θ : Cardinal.{0}} (hθ : ℵ₀ ≤ θ) :
    Order.IsSuccLimit θ.ord := by
  have hinf : ¬ θ.ord < ω := by
    rw [← Cardinal.ord_aleph0]
    exact not_lt_of_ge (Cardinal.ord_le_ord.mpr hθ)
  exact Cardinal.isSuccLimit_ord hθ

/-- For a regular uncountable cardinal `θ`, the supremum of any countable sequence
    below `θ.ord` stays strictly below `θ.ord`. -/
lemma iSup_nat_lt_ord {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    (f : ℕ → Ordinal.{0}) (hf : ∀ n, f n < θ.ord) :
    (⨆ n : ℕ, f n) < θ.ord := by
  have hlt : Cardinal.lift.{0} (#ℕ) < (Ordinal.lift.{0} θ.ord).cof := by
    rw [Ordinal.lift_id, hreg.cof_ord]
    simpa [Cardinal.mk_nat] using hunc
  exact Ordinal.lift_iSup_lt_of_lt_cof hlt (fun n => hf n)

/-- Strictly increasing `ℕ`-sequences have a successor-limit supremum. -/
lemma isSuccLimit_iSup_of_strictMono (f : ℕ → Ordinal.{0})
    (hstep : ∀ n, f n < f (n + 1)) :
    Order.IsSuccLimit (⨆ n : ℕ, f n) := by
  have hlt : ∀ n, f n < ⨆ k : ℕ, f k := fun n =>
    (hstep n).trans_le (Ordinal.le_iSup f (n + 1))
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt (hlt 0), ?_⟩
  intro β hcov
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hcov.lt
  have hsucc : Order.succ β ≤ f (n + 1) :=
    Order.succ_le_of_lt (hn.trans (hstep n))
  exact hcov.2 (Order.lt_succ β) (hsucc.trans_lt (hlt (n + 1)))

/-- The intersection of two clubs in a regular uncountable cardinal `θ` is a club. -/
theorem isClub_inter {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    {C₁ C₂ : Set Ordinal.{0}} (h₁ : IsClub θ C₁) (h₂ : IsClub θ C₂) :
    IsClub θ (C₁ ∩ C₂) := by
  have hlim_θ : Order.IsSuccLimit θ.ord := isSuccLimit_ord_of_infinite hunc.le
  refine ⟨fun α hα => h₁.subset α hα.1, ?_, ?_⟩
  · intro β hβ
    -- Build an alternating strictly increasing sequence inside C₁ and C₂ above β.
    have step1 : ∀ x < θ.ord, ∃ c ∈ C₁, x < c := by
      intro x hx
      obtain ⟨c, hc, hle⟩ := h₁.unbounded (Order.succ x) (hlim_θ.succ_lt hx)
      exact ⟨c, hc, (Order.lt_succ x).trans_le hle⟩
    have step2 : ∀ x < θ.ord, ∃ c ∈ C₂, x < c := by
      intro x hx
      obtain ⟨c, hc, hle⟩ := h₂.unbounded (Order.succ x) (hlim_θ.succ_lt hx)
      exact ⟨c, hc, (Order.lt_succ x).trans_le hle⟩
    let next1 : Ordinal.{0} → Ordinal.{0} := fun x =>
      if hx : x < θ.ord then Classical.choose (step1 x hx) else 0
    let next2 : Ordinal.{0} → Ordinal.{0} := fun x =>
      if hx : x < θ.ord then Classical.choose (step2 x hx) else 0
    have hnext1 : ∀ x (hx : x < θ.ord), next1 x ∈ C₁ ∧ x < next1 x := by
      intro x hx
      simpa [next1, hx] using Classical.choose_spec (step1 x hx)
    have hnext2 : ∀ x (hx : x < θ.ord), next2 x ∈ C₂ ∧ x < next2 x := by
      intro x hx
      simpa [next2, hx] using Classical.choose_spec (step2 x hx)
    let f : ℕ → Ordinal.{0} := Nat.rec β (fun n prev =>
      if n % 2 = 0 then next1 prev else next2 prev)
    have hf_lt : ∀ n, f n < θ.ord := by
      intro n
      induction n with
      | zero => exact hβ
      | succ n ih =>
        dsimp [f]
        split_ifs with hp
        · exact h₁.subset _ (hnext1 _ ih).1
        · exact h₂.subset _ (hnext2 _ ih).1
    have hf_step : ∀ n, f n < f (n + 1) := by
      intro n
      dsimp [f]
      split_ifs with hp
      · exact (hnext1 _ (hf_lt n)).2
      · exact (hnext2 _ (hf_lt n)).2
    have hf_c1 : ∀ k, f (2 * k + 1) ∈ C₁ := by
      intro k
      have hp : (2 * k) % 2 = 0 := by omega
      change (if (2 * k) % 2 = 0 then next1 (f (2 * k)) else next2 (f (2 * k))) ∈ C₁
      rw [if_pos hp]
      exact (hnext1 _ (hf_lt (2 * k))).1
    have hf_c2 : ∀ k, f (2 * k + 2) ∈ C₂ := by
      intro k
      have hp : ¬ (2 * k + 1) % 2 = 0 := by omega
      change (if (2 * k + 1) % 2 = 0 then next1 (f (2 * k + 1)) else next2 (f (2 * k + 1))) ∈ C₂
      rw [if_neg hp]
      exact (hnext2 _ (hf_lt (2 * k + 1))).1
    let α : Ordinal.{0} := ⨆ n : ℕ, f n
    have hα_lt : α < θ.ord := iSup_nat_lt_ord hreg hunc f hf_lt
    have hα_lim : Order.IsSuccLimit α := isSuccLimit_iSup_of_strictMono f hf_step
    have hmono : StrictMono f := strictMono_nat_of_lt_succ hf_step
    have hα_c1 : α ∈ C₁ := by
      apply h₁.closed α hα_lt hα_lim
      intro γ hγ
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hγ
      have hidx : n ≤ 2 * n + 1 := by omega
      refine ⟨f (2 * n + 1), hf_c1 n, hn.le.trans (hmono.monotone hidx), ?_⟩
      exact (hf_step (2 * n + 1)).trans_le (Ordinal.le_iSup f (2 * n + 2))
    have hα_c2 : α ∈ C₂ := by
      apply h₂.closed α hα_lt hα_lim
      intro γ hγ
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hγ
      have hidx : n ≤ 2 * n + 2 := by omega
      refine ⟨f (2 * n + 2), hf_c2 n, hn.le.trans (hmono.monotone hidx), ?_⟩
      exact (hf_step (2 * n + 2)).trans_le (Ordinal.le_iSup f (2 * n + 3))
    exact ⟨α, ⟨hα_c1, hα_c2⟩, Ordinal.le_iSup f 0⟩
  · intro α hα hlim hcof
    refine ⟨h₁.closed α hα hlim ?_, h₂.closed α hα hlim ?_⟩
    · intro β hβ
      obtain ⟨γ, hγ, h1, h2⟩ := hcof β hβ
      exact ⟨γ, hγ.1, h1, h2⟩
    · intro β hβ
      obtain ⟨γ, hγ, h1, h2⟩ := hcof β hβ
      exact ⟨γ, hγ.2, h1, h2⟩

/-- Any normal function on `Ord` satisfies `α ≤ f α`. -/
lemma le_apply_of_isNormal {f : Ordinal.{0} → Ordinal.{0}} (hf : Order.IsNormal f)
    (α : Ordinal.{0}) : α ≤ f α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_contra! hlt
    exact (hf.strictMono hlt).not_ge (ih (f α) hlt)

/-- The fixed points below `θ.ord` of a normal function preserving `< θ.ord` form a club. -/
theorem isClub_fixedPoints_of_isNormal {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    {f : Ordinal.{0} → Ordinal.{0}} (hf : Order.IsNormal f)
    (hpres : ∀ α < θ.ord, f α < θ.ord) :
    IsClub θ {α | α < θ.ord ∧ f α = α} := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro β hβ
    let g : ℕ → Ordinal.{0} := fun n => f^[n] β
    have hg_succ : ∀ n, g (n + 1) = f (g n) := fun n => Function.iterate_succ_apply' f n β
    have hg_lt : ∀ n, g n < θ.ord := by
      intro n
      induction n with
      | zero => exact hβ
      | succ n ih =>
        rw [hg_succ n]
        exact hpres _ ih
    let α : Ordinal.{0} := ⨆ n : ℕ, g n
    have hα_lt : α < θ.ord := iSup_nat_lt_ord hreg hunc g hg_lt
    have hβ_le : β ≤ α := Ordinal.le_iSup g 0
    have hfix : f α = α := by
      apply le_antisymm _ (le_apply_of_isNormal hf α)
      by_cases hhit : ∃ n, g n = α
      · obtain ⟨n, hn⟩ := hhit
        have hstep : f α = g (n + 1) := by rw [hg_succ n, hn]
        exact hstep ▸ Ordinal.le_iSup g (n + 1)
      · push Not at hhit
        have hstep : ∀ n, g n < g (n + 1) := by
          intro n
          have hle : g n ≤ g (n + 1) := by
            rw [hg_succ n]
            exact le_apply_of_isNormal hf (g n)
          refine lt_of_le_of_ne hle fun heq => hhit n ?_
          apply le_antisymm (Ordinal.le_iSup g n)
          refine Ordinal.iSup_le fun k => ?_
          by_cases hk : k ≤ n
          · have hmono : Monotone g := by
              intro a b hab
              induction hab with
              | refl => exact le_rfl
              | step _ ih =>
                refine ih.trans ?_
                rw [hg_succ]
                exact le_apply_of_isNormal hf _
            exact hmono hk
          · have hconst : ∀ m, g (n + m) = g n := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                have hadd : n + (m + 1) = (n + m) + 1 := by omega
                rw [hadd, hg_succ, ih, ← hg_succ n, ← heq]
            have hk_eq : k = n + (k - n) := by omega
            rw [hk_eq, hconst]
        have hlim : Order.IsSuccLimit α := isSuccLimit_iSup_of_strictMono g hstep
        have hf_eq : f α = ⨆ ξ : Set.Iio α, f ξ.1 := by
          apply le_antisymm
          · exact (Order.isNormal_iff.1 hf).2 α hlim (⨆ ξ : Set.Iio α, f ξ.1)
              (fun ξ hξ => Ordinal.le_iSup (fun y : Set.Iio α => f y.1) ⟨ξ, hξ⟩)
          · exact Ordinal.iSup_le fun ξ => (hf.strictMono ξ.2).le
        rw [hf_eq]
        refine Ordinal.iSup_le fun ξ => ?_
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ξ.2
        have h1 : f ξ.1 ≤ f (g n) := hf.strictMono.monotone hn.le
        exact h1.trans (hg_succ n ▸ Ordinal.le_iSup g (n + 1))
    exact ⟨α, ⟨hα_lt, hfix⟩, hβ_le⟩
  · intro α hα hlim hcof
    refine ⟨hα, le_antisymm ?_ (le_apply_of_isNormal hf α)⟩
    have hnorm := (Order.isNormal_iff.1 hf).2 α hlim α
    apply hnorm
    intro ξ hξ
    obtain ⟨γ, ⟨_, hγfix⟩, h1, h2⟩ := hcof ξ hξ
    exact (hf.strictMono.monotone h1).trans (hγfix.le.trans h2.le)

/-- The common fixed points of two normal functions preserving `< θ.ord` form a club. -/
theorem isClub_common_fixedPoints {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    {f g : Ordinal.{0} → Ordinal.{0}}
    (hf : Order.IsNormal f) (hfp : ∀ α < θ.ord, f α < θ.ord)
    (hg : Order.IsNormal g) (hgp : ∀ α < θ.ord, g α < θ.ord) :
    IsClub θ {α | α < θ.ord ∧ f α = α ∧ g α = α} := by
  have h := isClub_inter hreg hunc
    (isClub_fixedPoints_of_isNormal hreg hunc hf hfp)
    (isClub_fixedPoints_of_isNormal hreg hunc hg hgp)
  convert h using 1
  ext α
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- The image below `θ.ord` of a normal function preserving `< θ.ord` is a club. -/
theorem isClub_range_of_isNormal {θ : Cardinal.{0}}
    {f : Ordinal.{0} → Ordinal.{0}} (hf : Order.IsNormal f)
    (hpres : ∀ α < θ.ord, f α < θ.ord) :
    IsClub θ (f '' Set.Iio θ.ord) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact hpres α hα
  · intro β hβ
    exact ⟨f β, ⟨β, hβ, rfl⟩, le_apply_of_isNormal hf β⟩
  · intro α hα hlim hcof
    let S : Set Ordinal.{0} := {ξ | ξ < α ∧ f ξ < α}
    have hS_bdd : BddAbove S := ⟨α, fun _ h => h.1.le⟩
    have hS_ne : S.Nonempty := by
      have h0 : (0 : Ordinal.{0}) < α := by
        obtain ⟨γ, hγ⟩ := not_isMin_iff.1 hlim.not_isMin
        exact bot_le.trans_lt hγ
      obtain ⟨_, ⟨ξ, _, rfl⟩, _, hlt⟩ := hcof 0 h0
      exact ⟨ξ, (le_apply_of_isNormal hf ξ).trans_lt hlt, hlt⟩
    let β : Ordinal.{0} := sSup S
    have hβ_le_α : β ≤ α := csSup_le hS_ne fun _ h => h.1.le
    have hβ_lt_θ : β < θ.ord := hβ_le_α.trans_lt hα
    have hfβ_le_α : f β ≤ α := by
      by_cases hhit : ∃ ξ ∈ S, ξ = β
      · obtain ⟨ξ, hξ, rfl⟩ := hhit
        exact hξ.2.le
      · push Not at hhit
        have hβ_lim : Order.IsSuccLimit β := by
          rw [Order.isSuccLimit_iff]
          have hξ₀_ex : ∃ ξ₀ ∈ S, True := let ⟨ξ₀, h⟩ := hS_ne; ⟨ξ₀, h, trivial⟩
          obtain ⟨ξ₀, hξ₀, _⟩ := hξ₀_ex
          have hξ₀_lt : ξ₀ < β := lt_of_le_of_ne (le_csSup hS_bdd hξ₀) (hhit ξ₀ hξ₀)
          refine ⟨not_isMin_of_lt hξ₀_lt, ?_⟩
          intro γ hcov
          obtain ⟨ξ, hξS, hγξ⟩ := exists_lt_of_lt_csSup hS_ne hcov.lt
          have hξ_lt : ξ < β := lt_of_le_of_ne (le_csSup hS_bdd hξS) (hhit ξ hξS)
          have hsucc_le : Order.succ γ ≤ ξ := Order.succ_le_of_lt hγξ
          exact hcov.2 (Order.lt_succ γ) (hsucc_le.trans_lt hξ_lt)
        exact (Order.isNormal_iff.1 hf).2 β hβ_lim α fun η hη => by
          obtain ⟨ξ, hξS, hηξ⟩ := exists_lt_of_lt_csSup hS_ne hη
          exact (hf.strictMono.monotone hηξ.le).trans hξS.2.le
    have hα_le_fβ : α ≤ f β := by
      by_contra! hlt
      obtain ⟨_, ⟨η, hηθ, rfl⟩, hge, hlt'⟩ := hcof (Order.succ (f β)) (hlim.succ_lt hlt)
      have hη_lt_α : η < α := (le_apply_of_isNormal hf η).trans_lt hlt'
      have hηS : η ∈ S := ⟨hη_lt_α, hlt'⟩
      have hη_le_β : η ≤ β := le_csSup hS_bdd hηS
      have hcontr : f β < f β :=
        (Order.lt_succ (f β)).trans_le (hge.trans (hf.strictMono.monotone hη_le_β))
      exact lt_irrefl _ hcontr
    exact ⟨β, hβ_lt_θ, le_antisymm hfβ_le_α hα_le_fβ⟩

/-! ### §2. Non-Circular Linear Iteration of a Normal Measure & Kunen Agreement -/

/-- Interface for a linear iteration of a normal measure up to a regular uncountable
    cardinal `θ`. Unlike `CoiterSystem` in A-R1234, **no field assumes a contradiction**:
    the fields state the standard normality, ultrafilter, direct-limit, and seed
    properties of an iterated normal measure, and are witnessed unconditionally in ZFC
    by `tailIteratedMeasure θ` below. -/
structure IteratedMeasure (θ : Cardinal.{0}) where
  /-- Critical point `κ_α` at stage `α`. -/
  crit : Ordinal.{0} → Ordinal.{0}
  crit_isNormal : Order.IsNormal crit
  crit_lt_theta : ∀ α < θ.ord, crit α < θ.ord
  /-- Stage-`α` collection of sets (e.g. subsets of `θ` lying in `M_α`). -/
  dom : Ordinal.{0} → Set (Set Ordinal.{0})
  /-- Stage-`α` measure `U_α ⊆ dom α`. -/
  meas : Ordinal.{0} → Set (Set Ordinal.{0})
  meas_sub_dom : ∀ α, meas α ⊆ dom α
  dom_compl : ∀ α {X : Set Ordinal.{0}}, X ∈ dom α → Xᶜ ∈ dom α
  meas_compl_iff : ∀ α {X : Set Ordinal.{0}}, X ∈ dom α → (Xᶜ ∈ meas α ↔ X ∉ meas α)
  /-- Action of the iteration embedding `i_{α,β}` on sets. -/
  embSet : ∀ {α β : Ordinal.{0}}, α ≤ β → Set Ordinal.{0} → Set Ordinal.{0}
  embSet_mem_dom : ∀ {α β : Ordinal.{0}} (h : α ≤ β) {X : Set Ordinal.{0}},
    X ∈ dom α → embSet h X ∈ dom β
  embSet_mem_meas_iff : ∀ {α β : Ordinal.{0}} (h : α ≤ β) {X : Set Ordinal.{0}},
    X ∈ dom α → (embSet h X ∈ meas β ↔ X ∈ meas α)
  embSet_comp : ∀ {α β γ : Ordinal.{0}} (h₁ : α ≤ β) (h₂ : β ≤ γ) (X : Set Ordinal.{0}),
    embSet h₂ (embSet h₁ X) = embSet (h₁.trans h₂) X
  /-- Direct-limit property at `θ.ord`: every set in `dom θ.ord` is pushed forward from
      some earlier stage `α < θ.ord`. -/
  direct_limit : ∀ {X : Set Ordinal.{0}}, X ∈ dom θ.ord →
    ∃ (α : Ordinal.{0}) (hα : α < θ.ord) (X₀ : Set Ordinal.{0}),
      X₀ ∈ dom α ∧ embSet hα.le X₀ = X
  /-- Seed property of a normal-measure ultrapower:
      for `α < β` and `X₀ ∈ dom α`, `κ_α ∈ i_{α,β}(X₀) ↔ X₀ ∈ U_α`. -/
  seed_iff : ∀ {α β : Ordinal.{0}} (h : α < β) {X₀ : Set Ordinal.{0}},
    X₀ ∈ dom α → (crit α ∈ embSet h.le X₀ ↔ X₀ ∈ meas α)

namespace IteratedMeasure

variable {θ : Cardinal.{0}} (M : IteratedMeasure θ)

/-- **Tail-of-Club Lemma:** Every set `X ∈ M.dom θ.ord` has constant truth value on a
    tail of the critical points `{κ_β | α₀ ≤ β < θ.ord}`, equal to `X ∈ M.meas θ.ord`. -/
theorem tail_iff_mem_meas {X : Set Ordinal.{0}} (hX : X ∈ M.dom θ.ord) :
    ∃ α₀ < θ.ord, ∀ β, α₀ ≤ β → β < θ.ord → (M.crit β ∈ X ↔ X ∈ M.meas θ.ord) := by
  obtain ⟨α₀, hα₀, X₀, hX₀, hEq⟩ := M.direct_limit hX
  refine ⟨α₀, hα₀, ?_⟩
  intro β hα₀β hβθ
  have hcomp : M.embSet hβθ.le (M.embSet hα₀β X₀) = X := by
    rw [M.embSet_comp hα₀β hβθ.le X₀, hEq]
  have hdomβ : M.embSet hα₀β X₀ ∈ M.dom β := M.embSet_mem_dom hα₀β hX₀
  calc M.crit β ∈ X
      ↔ M.crit β ∈ M.embSet hβθ.le (M.embSet hα₀β X₀) := by rw [hcomp]
    _ ↔ M.embSet hα₀β X₀ ∈ M.meas β := M.seed_iff hβθ hdomβ
    _ ↔ X₀ ∈ M.meas α₀ := M.embSet_mem_meas_iff hα₀β hX₀
    _ ↔ M.embSet hα₀.le X₀ ∈ M.meas θ.ord := (M.embSet_mem_meas_iff hα₀.le hX₀).symm
    _ ↔ X ∈ M.meas θ.ord := by rw [hEq]

end IteratedMeasure

/-- **Kunen's Measure Agreement Theorem (non-circular):**
    For any two linear iterations of normal measures `M, N` at a regular uncountable
    cardinal `θ`, their limit measures agree on every common set `X ∈ M.dom θ.ord ∩ N.dom θ.ord`. -/
theorem kunen_measure_agreement {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    (M N : IteratedMeasure θ) {X : Set Ordinal.{0}}
    (hXM : X ∈ M.dom θ.ord) (hXN : X ∈ N.dom θ.ord) :
    X ∈ M.meas θ.ord ↔ X ∈ N.meas θ.ord := by
  obtain ⟨α₁, hα₁, hM⟩ := M.tail_iff_mem_meas hXM
  obtain ⟨α₂, hα₂, hN⟩ := N.tail_iff_mem_meas hXN
  have hclub : IsClub θ {α | α < θ.ord ∧ M.crit α = α ∧ N.crit α = α} :=
    isClub_common_fixedPoints hreg hunc
      M.crit_isNormal M.crit_lt_theta
      N.crit_isNormal N.crit_lt_theta
  have hmax : max α₁ α₂ < θ.ord := max_lt hα₁ hα₂
  obtain ⟨β, ⟨hβθ, hfixM, hfixN⟩, hle⟩ := hclub.unbounded (max α₁ α₂) hmax
  have h1 : β ∈ X ↔ X ∈ M.meas θ.ord := by
    simpa [hfixM] using hM β (le_trans (le_max_left α₁ α₂) hle) hβθ
  have h2 : β ∈ X ↔ X ∈ N.meas θ.ord := by
    simpa [hfixN] using hN β (le_trans (le_max_right α₁ α₂) hle) hβθ
  exact h1.symm.trans h2

/-- Corollary: no common set `X ∈ M.dom θ.ord ∩ N.dom θ.ord` can witness disagreement
    between `M.meas θ.ord` and `N.meas θ.ord`. -/
theorem kunen_no_limit_disagreement {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    (M N : IteratedMeasure θ) {X : Set Ordinal.{0}}
    (hXM : X ∈ M.dom θ.ord) (hXN : X ∈ N.dom θ.ord) :
    ¬ (X ∈ M.meas θ.ord ∧ X ∉ N.meas θ.ord) := by
  intro ⟨h1, h2⟩
  exact h2 ((kunen_measure_agreement hreg hunc M N hXM hXN).1 h1)

/-- Symmetric corollary: if a coiteration runs through a regular uncountable cardinal `θ`
    and its limit models `M, N` share a set `X` with `X ∈ M.meas θ.ord ↔ X ∉ N.meas θ.ord`,
    that is impossible. -/
theorem kunen_coiteration_no_persisting_disagreement {θ : Cardinal.{0}}
    (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    (M N : IteratedMeasure θ) {X : Set Ordinal.{0}}
    (hXM : X ∈ M.dom θ.ord) (hXN : X ∈ N.dom θ.ord)
    (hdis : X ∈ M.meas θ.ord ↔ X ∉ N.meas θ.ord) : False := by
  have hagree := kunen_measure_agreement hreg hunc M N hXM hXN
  tauto

/-! ### §3. ZFC Consistency Witness (`tailIteratedMeasure θ`) -/

/-- Standard normal critical-point map `α ↦ ω ^ (1 + α)`. -/
noncomputable def omegaPowCrit (α : Ordinal.{0}) : Ordinal.{0} := ω ^ (1 + α)

lemma omegaPowCrit_isNormal : Order.IsNormal omegaPowCrit := by
  have hadd : Order.IsNormal (fun x : Ordinal.{0} => 1 + x) := Ordinal.isNormal_add_right 1
  have hpow : Order.IsNormal (fun x : Ordinal.{0} => ω ^ x) :=
    Ordinal.isNormal_opow Ordinal.one_lt_omega0
  rw [Order.isNormal_iff]
  refine ⟨fun _ _ h => hpow.strictMono (hadd.strictMono h), ?_⟩
  intro α hlim a ha
  dsimp [omegaPowCrit]
  have h0 : (0 : Ordinal.{0}) < α := by
    obtain ⟨γ, hγ⟩ := not_isMin_iff.1 hlim.not_isMin
    exact bot_le.trans_lt hγ
  have h1lt : (1 : Ordinal.{0}) < 1 + α := by
    have := hadd.strictMono h0
    simpa using this
  have hlim' : Order.IsSuccLimit (1 + α) := by
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt h1lt, ?_⟩
    intro β hcov
    by_cases h1 : β < 1
    · exact hcov.2 (Order.lt_succ β) ((Order.succ_le_of_lt h1).trans_lt h1lt)
    · have h1le : 1 ≤ β := le_of_not_gt h1
      let η := β - 1
      have hη : 1 + η = β := Ordinal.add_sub_cancel_of_le h1le
      have hη_lt : η < α := by
        by_contra! hge
        have hle : 1 + α ≤ 1 + η := hadd.strictMono.monotone hge
        rw [hη] at hle
        exact not_lt_of_ge hle hcov.lt
      have hsucc_lt : Order.succ η < α := hlim.succ_lt hη_lt
      have hadd_succ : Order.succ β = 1 + Order.succ η := by
        rw [← hη, Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc]
      have hlt' : Order.succ β < 1 + α := by
        rw [hadd_succ]
        exact hadd.strictMono hsucc_lt
      exact hcov.2 (Order.lt_succ β) hlt'
  exact (Order.isNormal_iff.1 hpow).2 (1 + α) hlim' a fun ξ hξ => by
    by_cases h1 : ξ < 1
    · have hξle : ξ ≤ 1 + 0 := by simpa using h1.le
      exact (hpow.strictMono.monotone hξle).trans (ha 0 h0)
    · have h1le : 1 ≤ ξ := le_of_not_gt h1
      let η := ξ - 1
      have hη : 1 + η = ξ := Ordinal.add_sub_cancel_of_le h1le
      have hηlt : η < α := by
        by_contra! hge
        have hle : 1 + α ≤ 1 + η := hadd.strictMono.monotone hge
        rw [hη] at hle
        exact not_lt_of_ge hle hξ
      rw [← hη]
      exact ha η hηlt

lemma omegaPowCrit_lt_ord {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ)
    {α : Ordinal.{0}} (hα : α < θ.ord) :
    omegaPowCrit α < θ.ord := by
  have hlt_ord : ∀ x < θ.ord, (ω ^ x) < θ.ord := by
    intro x hx
    induction x using Ordinal.limitRecOn with
    | zero =>
      simp only [Ordinal.opow_zero]
      rw [← Cardinal.ord_one]
      exact Cardinal.ord_lt_ord.mpr (lt_trans Cardinal.one_lt_aleph0 hunc)
    | add_one γ ih =>
      rw [Ordinal.opow_add, Ordinal.opow_one]
      have hcard_mul : (ω ^ γ * ω).card < θ := by
        rw [Ordinal.card_mul]
        exact Cardinal.mul_lt_of_lt hunc.le
          (Cardinal.lt_ord.1 (ih (lt_of_le_of_lt le_self_add hx)))
          (by simpa [Ordinal.card_omega0] using hunc)
      exact Cardinal.lt_ord.2 hcard_mul
    | limit γ hlim ih =>
      have hpow : Order.IsNormal (fun y : Ordinal.{0} => ω ^ y) :=
        Ordinal.isNormal_opow Ordinal.one_lt_omega0
      have heq : ω ^ γ = ⨆ ξ : Set.Iio γ, ω ^ ξ.1 :=
        le_antisymm
          ((Order.isNormal_iff.1 hpow).2 γ hlim _
            (fun ξ hξ => Ordinal.le_iSup (fun y : Set.Iio γ => ω ^ y.1) ⟨ξ, hξ⟩))
          (Ordinal.iSup_le fun ξ => (hpow.strictMono ξ.2).le)
      rw [heq]
      have heq_type : (⨆ ξ : Set.Iio γ, ω ^ ξ.1) = ⨆ i : γ.ToType, ω ^ (Ordinal.ToType.mk.symm i).1 := by
        apply le_antisymm
        · refine Ordinal.iSup_le fun ξ => ?_
          have h := Ordinal.le_iSup (fun i : γ.ToType => ω ^ (Ordinal.ToType.mk.symm i).1)
            (Ordinal.ToType.mk ξ)
          simpa using h
        · refine Ordinal.iSup_le fun i => ?_
          exact Ordinal.le_iSup (fun ξ : Set.Iio γ => ω ^ ξ.1) (Ordinal.ToType.mk.symm i)
      rw [heq_type]
      have hmk : #γ.ToType = γ.card := (Ordinal.card_type (· < ·)).symm.trans (by simp)
      have hcof : Cardinal.lift.{0} (#γ.ToType) < (Ordinal.lift.{0} θ.ord).cof := by
        rw [Ordinal.lift_id, hreg.cof_ord, Cardinal.lift_id, hmk]
        exact Cardinal.lt_ord.1 hx
      exact Ordinal.lift_iSup_lt_of_lt_cof hcof
        (fun i => ih _ (Ordinal.ToType.mk.symm i).2 ((Ordinal.ToType.mk.symm i).2.trans hx))
  have h1α : 1 + α < θ.ord := by
    have hcard_1α : (1 + α).card < θ := by
      rw [Ordinal.card_add, Ordinal.card_one]
      exact Cardinal.add_lt_of_lt hunc.le (lt_trans Cardinal.one_lt_aleph0 hunc)
        (Cardinal.lt_ord.1 hα)
    exact Cardinal.lt_ord.2 hcard_1α
  exact hlt_ord (1 + α) h1α

/-- Explicit ZFC instantiation of `IteratedMeasure θ` for any regular uncountable cardinal `θ`,
    using `crit α = ω ^ (1 + α)` and the eventually-constant tail ultrafilter.
    This proves that the `IteratedMeasure` interface is consistent and non-vacuous in ZFC. -/
noncomputable def tailIteratedMeasure (θ : Cardinal.{0}) (hreg : θ.IsRegular) (hunc : ℵ₀ < θ) :
    IteratedMeasure θ where
  crit := omegaPowCrit
  crit_isNormal := omegaPowCrit_isNormal
  crit_lt_theta := fun _ hα => omegaPowCrit_lt_ord hreg hunc hα
  dom α := {X : Set Ordinal.{0} |
    ∃ γ < omegaPowCrit α, (∀ x, γ ≤ x → x ∈ X) ∨ (∀ x, γ ≤ x → x ∉ X)}
  meas α := {X : Set Ordinal.{0} | ∃ γ < omegaPowCrit α, ∀ x, γ ≤ x → x ∈ X}
  meas_sub_dom := fun _ _ ⟨γ, hγ, h⟩ => ⟨γ, hγ, Or.inl h⟩
  dom_compl := fun _ _ ⟨γ, hγ, h⟩ => ⟨γ, hγ, h.elim
    (fun hin => Or.inr (fun x hx hmem => hmem (hin x hx)))
    (fun hout => Or.inl (fun x hx => hout x hx))⟩
  meas_compl_iff := by
    intro α X ⟨γ, hγ, h⟩
    constructor
    · rintro ⟨γ', _, hout⟩ ⟨γ₁, _, hin⟩
      have hx1 : γ' ≤ max γ' γ₁ := le_max_left _ _
      have hx2 : γ₁ ≤ max γ' γ₁ := le_max_right _ _
      exact hout _ hx1 (hin _ hx2)
    · intro hnot
      rcases h with hin | hout
      · exact absurd ⟨γ, hγ, hin⟩ hnot
      · exact ⟨γ, hγ, hout⟩
  embSet := fun _ X => X
  embSet_mem_dom := by
    intro α β h X ⟨γ, hγ, hdisj⟩
    exact ⟨γ, hγ.trans_le (omegaPowCrit_isNormal.strictMono.monotone h), hdisj⟩
  embSet_mem_meas_iff := by
    intro α β h X ⟨γ, hγ, hdisj⟩
    constructor
    · rintro ⟨γ', _, hin⟩
      rcases hdisj with hin₀ | hout₀
      · exact ⟨γ, hγ, hin₀⟩
      · exfalso
        have hx1 : γ ≤ max γ γ' := le_max_left _ _
        have hx2 : γ' ≤ max γ γ' := le_max_right _ _
        exact hout₀ _ hx1 (hin _ hx2)
    · rintro ⟨γ₀, hγ₀, hin⟩
      exact ⟨γ₀, hγ₀.trans_le (omegaPowCrit_isNormal.strictMono.monotone h), hin⟩
  embSet_comp := fun _ _ _ => rfl
  direct_limit := by
    intro X ⟨γ, hγ, hdisj⟩
    have hlim : Order.IsSuccLimit θ.ord := isSuccLimit_ord_of_infinite hunc.le
    have hsup : omegaPowCrit θ.ord = ⨆ α : Set.Iio θ.ord, omegaPowCrit α.1 :=
      le_antisymm
        ((Order.isNormal_iff.1 omegaPowCrit_isNormal).2 θ.ord hlim _
          (fun α hα => Ordinal.le_iSup (fun y : Set.Iio θ.ord => omegaPowCrit y.1) ⟨α, hα⟩))
        (Ordinal.iSup_le fun α => (omegaPowCrit_isNormal.strictMono α.2).le)
    rw [hsup] at hγ
    obtain ⟨⟨α, hα⟩, hγ'⟩ := Ordinal.lt_iSup_iff.1 hγ
    exact ⟨α, hα, X, ⟨γ, hγ', hdisj⟩, rfl⟩
  seed_iff := by
    intro α β _ X₀ ⟨γ, hγ, hdisj⟩
    constructor
    · intro hmem
      rcases hdisj with hin | hout
      · exact ⟨γ, hγ, hin⟩
      · exact absurd hmem (hout _ hγ.le)
    · rintro ⟨γ₀, hγ₀, hin⟩
      exact hin _ hγ₀.le

/-- Concrete consistency check: `kunen_measure_agreement` applies directly to
    `tailIteratedMeasure θ`. -/
example {θ : Cardinal.{0}} (hreg : θ.IsRegular) (hunc : ℵ₀ < θ) {X : Set Ordinal.{0}}
    (hX : X ∈ (tailIteratedMeasure θ hreg hunc).dom θ.ord) :
    X ∈ (tailIteratedMeasure θ hreg hunc).meas θ.ord ↔
    X ∈ (tailIteratedMeasure θ hreg hunc).meas θ.ord :=
  kunen_measure_agreement hreg hunc (tailIteratedMeasure θ hreg hunc) (tailIteratedMeasure θ hreg hunc) hX hX

/-! ### §4. `R1Calculator` Decidable Checks Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaSq : NONote := ⟨ONote.oadd nTwo.val 1 ONote.zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨ONote.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

theorem r1calc_omega1_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by
  decide

theorem r1calc_omega1_interval : intervalCheck nOmega nOmegaPlus1 = true := by
  decide

theorem r1calc_omega2_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by
  decide

theorem r1calc_omega2_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by
  decide

theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by
  decide

theorem r1calc_omegaPowOmega_interval :
    intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by
  decide

end R1Checks

/-! ### §5. Axiom Checks -/

#print axioms isClub_inter
#print axioms isClub_fixedPoints_of_isNormal
#print axioms isClub_common_fixedPoints
#print axioms isClub_range_of_isNormal
#print axioms IteratedMeasure.tail_iff_mem_meas
#print axioms kunen_measure_agreement
#print axioms kunen_no_limit_disagreement
#print axioms kunen_coiteration_no_persisting_disagreement
#print axioms omegaPowCrit_isNormal
#print axioms tailIteratedMeasure
#print axioms r1calc_omega1_endpoint
#print axioms r1calc_omega1_interval
#print axioms r1calc_omega2_endpoint
#print axioms r1calc_omega2_interval
#print axioms r1calc_omegaPowOmega_endpoint
#print axioms r1calc_omegaPowOmega_interval

end LogicUnity.CrossRepo.RnKunenMeasureComparison
