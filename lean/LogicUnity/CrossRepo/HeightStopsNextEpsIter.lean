import LogicUnity.CrossRepo.HeightStopsNextEpsTower
import LogicUnity.CrossRepo.HeightStopsSmallMuClosure
import LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
import LogicUnity.CrossRepo.HeightStopsChainTower
import LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
import R1Calculator

/-!
# HEIGHT (`Stops`): Transfinite `nextEpsIter` Closure, Iterated `nextEpsLimit` Stabilization,
and the Least Self-Exceeding Breakdown Theorem

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally
in pure `R₂` (`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`:

1. **Transfinite `nextEps` iteration `nextEpsIter α β`:**
   - Defined via `Ordinal.limitRecOn`: `nextEpsIter α 0 = α`,
     `nextEpsIter α (β + 1) = nextEps (nextEpsIter α β)`,
     `nextEpsIter α β = ⨆ γ : Iio β, nextEpsIter α γ.1` for `IsSuccLimit β`.
   - Proves `nextEpsIter_strictMono`, `nextEpsIter_monotone`, `le_nextEpsIter`,
     `nextEpsIter_isEps_of_pos`, `nextEpsIter_isEps`, `nextEpsIter_isEpsLimit`,
     `nextEpsIter_add`, `nextEpsIter_nat_eq_iterate`, `nextEpsIter_omega0_eq_nextEpsLimit`,
     `nextEpsLimit_nextEpsIter_eq`, and `nextEpsLimit_iterate_eq_mul_omega0`.

2. **Transfinite small-`μ` propagation along `nextEpsIter` and `nextEpsLimit^[n]`:**
   - `nextEpsIter_smallMu_kappa_fixed`: if `α < A` is a `κ`-fixed epsilon and every
     `γ < β` with `nextEpsIter α γ < A` has `muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ`,
     then every `γ ≤ β` with `nextEpsIter α γ < A` satisfies
     `kappaVal R (nextEpsIter α γ) = nextEpsIter α γ`, `Min1 (R 1)`, `OpenWall`, `Stops`,
     and `< coreBound`.
   - `nextEpsIter_smallMu_step_log_zero`: at every successor step `γ + 1 ≤ β` below `A`,
     `lhVal (nextEpsIter α γ) < nextEpsIter α (γ + 1)` and
     `Ordinal.log (nextEpsIter α (γ + 1)) (lhVal (nextEpsIter α γ)) = 0`.
   - `nextEpsLimit_iterate_stabilizes`: if `α < A` is a `κ`-fixed epsilon and
     `muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ` for all `γ < ω * n`, then
     `nextEpsLimit^[n] α` is `< A`, `κ`-fixed, `Min1`, `OpenWall`, `Stops`, and `< coreBound`.

3. **Least self-exceeding breakdown theorem:**
   - `least_self_exceeding_eps_is_kappa_fixed`: if `IsEpsLimit L ≤ A` fails
     `TerminalCapClosed R L` and `α < L` is a `κ`-fixed epsilon, then
     `{e : O | α ≤ e ∧ e < L ∧ (ω : O) ^ e = e ∧ e < muVal R e}` is nonempty, and its
     least element `β` is itself `κ`-fixed, `Min1`, `OpenWall`, `Stops`, and `< coreBound`,
     with every epsilon in `[α, β]` `κ`-fixed and `Stops`.

4. **Unconditional `α₁ = nativeChainIndex 1` `nextEpsLimit` dichotomy:**
   - `alpha1_nextEpsLimit_dichotomy`: for `L₁ := nextEpsLimit (nativeChainIndex 1) =
     nextEpsIter (nativeChainIndex 1) ω`, either `L₁ = nativeChainIndex 2` (with
     `nextEps L₁ ≤ muVal R L₁` and `TerminalCapClosed R (nativeChainIndex 2)`), or
     `L₁ < nativeChainIndex 2` (and whenever `muVal R L₁ ≤ L₁`, the entire next `ω`-orbit
     `nextEps^[k] L₁` and `nextEpsLimit L₁ = nextEpsIter α₁ (ω * 2)` are `κ`-fixed `Stops`
     points `≤ nativeChainIndex 2 < A`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsNextEpsIter

open Classical Ordinal OriginalProblems.Patterns Set
open Order (IsSuccLimit)
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion
  (kappaVal lhVal kappaVal_spec kappaVal_lt_coreBound le_kappaVal lhVal_lt_kappaVal_of_lt)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy
  (min1_iff_openWall stops_iff_min1_of_isSuccLimit)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (TerminalCapClosed nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy (IsEpsLimit)
open LogicUnity.CrossRepo.HeightStopsChainTower
  (nativeChainIndex_isEps nextEps_le_mu_nativeChainIndex_succ)
open LogicUnity.CrossRepo.HeightStopsKappaOrbits (nextEps_lt_A)
open LogicUnity.CrossRepo.HeightStopsUniformNextEpsLaw
  (kappaVal_nextEps_eq_self_iff_unconditional)
open LogicUnity.CrossRepo.HeightStopsSmallMuClosure
  (lhVal_lt_nextEps_of_mu_le_of_kappa_lt
   kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le
   eps_succ_or_isEpsLimit_of_gt
   smallMu_interval_propagation)
open LogicUnity.CrossRepo.HeightStopsNextEpsTower
  (nextEpsLimit nextEpsLimit_le_of_isEpsLimit nextEpsLimit_lt_A
   alpha1_nextEpsLimit_stops_tower nextEps_iter_lt_nextEpsLimit
   nextEpsLimit_fixed_and_stops nativeChainIndex_succ_isEpsLimit
   nextEps_iter_stabilizes)
open LogicUnity.CrossRepo.HeightWilkenRelativeTowerBridge
  (kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit)

/-! ### 1. Transfinite `nextEps` iteration -/

section NextEpsIterDef

private theorem omega0_pos' : (0 : O) < ω := Ordinal.omega0_pos

private theorem one_lt_omega0' : (1 : O) < ω := Ordinal.one_lt_omega0

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
    (zero_lt_one.trans (admissible_epsilon hE).1)

private theorem lt_add_one' (o : O) : o < o + 1 :=
  Order.lt_succ o |> fun h => by rwa [Order.succ_eq_add_one] at h

private theorem add_one_pos' (o : O) : 0 < o + 1 :=
  lt_of_le_of_lt (bot_le : (0 : O) ≤ o) (lt_add_one' o)

private theorem le_of_lt_add_one' {a b : O} (h : a < b + 1) : a ≤ b := by
  rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at h

private theorem isSuccLimit_add_left' {β δ : O} (hδ : IsSuccLimit δ) :
    IsSuccLimit (β + δ) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨?_, ?_⟩
  · intro hmin
    have hpos : 0 < β + δ := lt_of_lt_of_le hδ.pos le_add_self
    exact (hmin.not_lt hpos).elim
  · intro a ha
    have hlt : a < β + δ := ha.lt
    have hlt1 : a + 1 < β + δ := by
      by_cases hxb : a < β
      · have : a + 1 ≤ β := by
          rw [← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hxb
        exact this.trans_lt (by simpa using (Ordinal.isNormal_add_right β).strictMono hδ.pos)
      · have hle : β ≤ a := le_of_not_gt hxb
        have hsub : a - β < δ := by
          by_contra hge
          have : δ ≤ a - β := le_of_not_gt hge
          have := (add_le_add_right this β).trans_eq (Ordinal.add_sub_cancel_of_le hle)
          exact hlt.not_ge this
        have hsub1 : (a - β) + 1 < δ := hδ.add_one_lt hsub
        have heq : β + ((a - β) + 1) = a + 1 := by
          rw [← add_assoc, Ordinal.add_sub_cancel_of_le hle]
        rw [← heq]
        exact (Ordinal.isNormal_add_right β).strictMono hsub1
    exact ha.2 (lt_add_one' a) hlt1

/-- Transfinite iteration of `nextEps` starting from `α`. -/
noncomputable def nextEpsIter (α β : O) : O :=
  Ordinal.limitRecOn β
    α
    (fun _ x => nextEps x)
    (fun γ _ f => ⨆ δ : Iio γ, f δ.1 δ.2)

@[simp]
theorem nextEpsIter_zero (α : O) : nextEpsIter α 0 = α := by
  unfold nextEpsIter
  exact Ordinal.limitRecOn_zero _ _ _

theorem nextEpsIter_add_one (α β : O) :
    nextEpsIter α (β + 1) = nextEps (nextEpsIter α β) := by
  unfold nextEpsIter
  exact Ordinal.limitRecOn_add_one β _ _ _

theorem nextEpsIter_limit (α : O) {β : O} (hβ : IsSuccLimit β) :
    nextEpsIter α β = ⨆ γ : Iio β, nextEpsIter α γ.1 := by
  unfold nextEpsIter
  rw [Ordinal.limitRecOn_limit β _ _ _ hβ]

theorem nextEpsIter_strictMono (α : O) : StrictMono (nextEpsIter α) := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero => exact (not_lt_zero hab).elim
  | add_one c ih =>
    rw [nextEpsIter_add_one]
    rcases (le_of_lt_add_one' hab).eq_or_lt with rfl | hlt
    · exact lt_nextEps (nextEpsIter α a)
    · exact (ih hlt).trans (lt_nextEps (nextEpsIter α c))
  | limit c hc _ =>
    have hac : a + 1 < c := hc.add_one_lt hab
    rw [nextEpsIter_limit α hc]
    calc nextEpsIter α a
        < nextEps (nextEpsIter α a) := lt_nextEps (nextEpsIter α a)
      _ = nextEpsIter α (a + 1) := (nextEpsIter_add_one α a).symm
      _ ≤ ⨆ γ : Iio c, nextEpsIter α γ.1 :=
          Ordinal.le_iSup (fun γ : Iio c => nextEpsIter α γ.1) ⟨a + 1, hac⟩

theorem nextEpsIter_monotone (α : O) : Monotone (nextEpsIter α) :=
  (nextEpsIter_strictMono α).monotone

theorem le_nextEpsIter (α β : O) : α ≤ nextEpsIter α β := by
  simpa [nextEpsIter_zero] using nextEpsIter_monotone α (bot_le : (0 : O) ≤ β)

theorem nextEpsIter_isEps_of_pos (α : O) {β : O} (hβ : 0 < β) :
    (ω : O) ^ nextEpsIter α β = nextEpsIter α β := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl 0 hβ).elim
  | add_one γ _ =>
    rw [nextEpsIter_add_one]
    exact nextEps_isEps (nextEpsIter α γ)
  | limit γ hγ ih =>
    rw [nextEpsIter_limit α hγ]
    have hLlim : IsSuccLimit (⨆ δ : Iio γ, nextEpsIter α δ.1) := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, ?_⟩
      · intro hmin
        have hpos : 0 < ⨆ δ : Iio γ, nextEpsIter α δ.1 := by
          have h1 : 0 < nextEpsIter α (0 + 1) :=
            zero_lt_one.trans (admissible_epsilon (by
              rw [nextEpsIter_add_one]; exact nextEps_isEps _)).1
          exact h1.trans_le (Ordinal.le_iSup (fun δ : Iio γ => nextEpsIter α δ.1)
            ⟨0 + 1, hγ.add_one_lt hγ.pos⟩)
        exact (hmin.not_lt hpos).elim
      · intro x hx
        obtain ⟨δ, hδ⟩ := Ordinal.lt_iSup_iff.1 hx.lt
        have hδ1 : δ.1 + 1 < γ := hγ.add_one_lt δ.2
        have hlt1 : x + 1 < nextEpsIter α (δ.1 + 1) := by
          have hx' : x < nextEpsIter α (δ.1 + 1) :=
            hδ.trans (nextEpsIter_strictMono α (lt_add_one' δ.1))
          exact (eps_isSuccLimit (ih (δ.1 + 1) hδ1 (add_one_pos' δ.1))).add_one_lt hx'
        exact hx.2 (lt_add_one' x)
          (hlt1.trans_le (Ordinal.le_iSup (fun η : Iio γ => nextEpsIter α η.1) ⟨δ.1 + 1, hδ1⟩))
    apply le_antisymm
    · rw [(Ordinal.isNormal_opow one_lt_omega0').apply_of_isSuccLimit hLlim]
      refine Ordinal.iSup_le fun x => ?_
      obtain ⟨δ, hδ⟩ := Ordinal.lt_iSup_iff.1 x.2
      have hδ1 : δ.1 + 1 < γ := hγ.add_one_lt δ.2
      have hδ1_pos : 0 < δ.1 + 1 := add_one_pos' δ.1
      calc (ω : O) ^ x.1
          ≤ (ω : O) ^ nextEpsIter α (δ.1 + 1) :=
            Ordinal.opow_le_opow_right omega0_pos'
              (hδ.le.trans (nextEpsIter_monotone α (lt_add_one' δ.1).le))
        _ = nextEpsIter α (δ.1 + 1) := ih (δ.1 + 1) hδ1 hδ1_pos
        _ ≤ ⨆ η : Iio γ, nextEpsIter α η.1 :=
            Ordinal.le_iSup (fun η : Iio γ => nextEpsIter α η.1) ⟨δ.1 + 1, hδ1⟩
    · exact Ordinal.right_le_opow _ one_lt_omega0'

theorem nextEpsIter_isEps {α : O} (hα : (ω : O) ^ α = α) (β : O) :
    (ω : O) ^ nextEpsIter α β = nextEpsIter α β := by
  by_cases hβ : β = 0
  · subst hβ; simpa [nextEpsIter_zero] using hα
  · exact nextEpsIter_isEps_of_pos α (pos_iff_ne_zero.2 hβ)

theorem nextEpsIter_isEpsLimit (α : O) {β : O} (hβ : IsSuccLimit β) :
    IsEpsLimit (nextEpsIter α β) := by
  refine ⟨nextEpsIter_isEps_of_pos α hβ.pos, fun x hx => ?_⟩
  rw [nextEpsIter_limit α hβ] at hx ⊢
  obtain ⟨δ, hδ⟩ := Ordinal.lt_iSup_iff.1 hx
  have hδ1 : δ.1 + 1 < β := hβ.add_one_lt δ.2
  have hδ2 : (δ.1 + 1) + 1 < β := hβ.add_one_lt hδ1
  have hnx : nextEps x ≤ nextEpsIter α (δ.1 + 1) :=
    nextEps_le_of_lt_eps (hδ.trans (nextEpsIter_strictMono α (lt_add_one' δ.1)))
      (nextEpsIter_isEps_of_pos α (add_one_pos' δ.1))
  exact (hnx.trans_lt (nextEpsIter_strictMono α (lt_add_one' (δ.1 + 1)))).trans_le
    (Ordinal.le_iSup (fun η : Iio β => nextEpsIter α η.1) ⟨(δ.1 + 1) + 1, hδ2⟩)

theorem nextEpsIter_add (α β γ : O) :
    nextEpsIter α (β + γ) = nextEpsIter (nextEpsIter α β) γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp [nextEpsIter_zero]
  | add_one δ ih =>
    rw [← add_assoc, nextEpsIter_add_one, ih, nextEpsIter_add_one]
  | limit δ hδ ih =>
    have hbd : IsSuccLimit (β + δ) := isSuccLimit_add_left' hδ
    rw [nextEpsIter_limit α hbd, nextEpsIter_limit (nextEpsIter α β) hδ]
    apply le_antisymm
    · refine Ordinal.iSup_le fun x => ?_
      have hx : x.1 < β + δ := x.2
      by_cases hxb : x.1 < β
      · calc nextEpsIter α x.1
            ≤ nextEpsIter α β := nextEpsIter_monotone α hxb.le
          _ = nextEpsIter (nextEpsIter α β) 0 := (nextEpsIter_zero _).symm
          _ ≤ ⨆ η : Iio δ, nextEpsIter (nextEpsIter α β) η.1 :=
              Ordinal.le_iSup (fun η : Iio δ => nextEpsIter (nextEpsIter α β) η.1) ⟨0, hδ.pos⟩
      · have hle : β ≤ x.1 := le_of_not_gt hxb
        have hsub : x.1 - β < δ := by
          by_contra hge
          have : δ ≤ x.1 - β := le_of_not_gt hge
          have := (add_le_add_right this β).trans_eq (Ordinal.add_sub_cancel_of_le hle)
          exact hx.not_ge this
        have heq : x.1 = β + (x.1 - β) := (Ordinal.add_sub_cancel_of_le hle).symm
        rw [heq, ih (x.1 - β) hsub]
        exact Ordinal.le_iSup (fun η : Iio δ => nextEpsIter (nextEpsIter α β) η.1)
          ⟨x.1 - β, hsub⟩
    · refine Ordinal.iSup_le fun η => ?_
      rw [← ih η.1 η.2]
      exact Ordinal.le_iSup (fun x : Iio (β + δ) => nextEpsIter α x.1)
        ⟨β + η.1, (Ordinal.isNormal_add_right β).strictMono η.2⟩

theorem nextEpsIter_nat_eq_iterate (α : O) (n : ℕ) :
    nextEpsIter α n = nextEps^[n] α := by
  induction n with
  | zero => simp [nextEpsIter_zero]
  | succ k ih =>
    rw [Nat.cast_succ, nextEpsIter_add_one, ih, Function.iterate_succ_apply']

theorem nextEpsIter_omega0_eq_nextEpsLimit (α : O) :
    nextEpsIter α ω = nextEpsLimit α := by
  rw [nextEpsIter_limit α Ordinal.isSuccLimit_omega0]
  unfold nextEpsLimit
  apply le_antisymm
  · refine Ordinal.iSup_le fun x => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 x.2
    rw [hn, nextEpsIter_nat_eq_iterate]
    exact Ordinal.le_iSup (fun k : ℕ => nextEps^[k] α) n
  · refine Ordinal.iSup_le fun n => ?_
    rw [← nextEpsIter_nat_eq_iterate α n]
    exact Ordinal.le_iSup (fun x : Iio ω => nextEpsIter α x.1) ⟨n, Ordinal.natCast_lt_omega0 n⟩

theorem nextEpsLimit_nextEpsIter_eq (α β : O) :
    nextEpsLimit (nextEpsIter α β) = nextEpsIter α (β + ω) := by
  rw [← nextEpsIter_omega0_eq_nextEpsLimit, ← nextEpsIter_add]

theorem nextEpsLimit_iterate_eq_mul_omega0 (α : O) (n : ℕ) :
    nextEpsLimit^[n] α = nextEpsIter α (ω * n) := by
  induction n with
  | zero => simp [nextEpsIter_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nextEpsLimit_nextEpsIter_eq, Nat.cast_succ,
      mul_add, mul_one]

end NextEpsIterDef

/-! ### 2. Transfinite small-`μ` propagation along `nextEpsIter` and `nextEpsLimit^[n]` -/

section SmallMuPropagation

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- **Transfinite small-`μ` propagation along `nextEpsIter`:**
If `α < A` is a `κ`-fixed epsilon and `muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ`
holds for every `γ < β` with `nextEpsIter α γ < A`, then every `γ ≤ β` with
`nextEpsIter α γ < A` satisfies `kappaVal R (nextEpsIter α γ) = nextEpsIter α γ`,
`Min1 (R 1)`, `OpenWall`, `Stops`, and `< coreBound`. -/
theorem nextEpsIter_smallMu_kappa_fixed {α β : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hαfix : kappaVal R α = α)
    (hμ : ∀ γ < β, nextEpsIter α γ < A → muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ) :
    ∀ γ ≤ β, nextEpsIter α γ < A →
      kappaVal R (nextEpsIter α γ) = nextEpsIter α γ ∧
      Min1 (R 1) (nextEpsIter α γ) ∧
      OpenWall R (nextEpsIter α γ) ∧
      Stops R (nextEpsIter α γ) ∧
      nextEpsIter α γ < coreBound := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro _ _
    simp only [nextEpsIter_zero]
    have hmin : Min1 (R 1) α := by simpa [hαfix] using (kappaVal_spec hR hαA).1
    exact ⟨hαfix, hmin, (min1_iff_openWall hR α).1 hmin,
      (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit hαep)).2 hmin,
      hαfix ▸ kappaVal_lt_coreBound hR hαA⟩
  | add_one δ ih =>
    intro hle hA
    have hδlt : δ < β := (lt_add_one' δ).trans_le hle
    have hδA : nextEpsIter α δ < A :=
      (nextEpsIter_strictMono α (lt_add_one' δ)).trans hA
    have hδfix : kappaVal R (nextEpsIter α δ) = nextEpsIter α δ :=
      (ih hδlt.le hδA).1
    have hδep : (ω : O) ^ nextEpsIter α δ = nextEpsIter α δ :=
      nextEpsIter_isEps hαep δ
    have hδμ : muVal R (nextEpsIter α δ) ≤ nextEpsIter α δ :=
      hμ δ hδlt hδA
    have hres := kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le
      hR hδA hδep hδμ hδfix
    rw [nextEpsIter_add_one]
    have hmin : Min1 (R 1) (nextEps (nextEpsIter α δ)) := by
      have hA' : nextEps (nextEpsIter α δ) < A := by rwa [← nextEpsIter_add_one]
      simpa [hres.2.1] using (kappaVal_spec hR hA').1
    exact ⟨hres.2.1, hmin, hres.2.2.1, hres.2.2.2,
      hres.2.1 ▸ kappaVal_lt_coreBound hR (by rwa [← nextEpsIter_add_one])⟩
  | limit δ hδ ih =>
    intro hle hA
    have hsup : nextEpsIter α δ = ⨆ η : Iio δ, nextEpsIter α η.1 :=
      nextEpsIter_limit α hδ
    have hfix : kappaVal R (nextEpsIter α δ) = nextEpsIter α δ := by
      have hle_self : nextEpsIter α δ ≤ kappaVal R (nextEpsIter α δ) :=
        le_kappaVal hR hA
      have hκ_le : kappaVal R (nextEpsIter α δ) ≤ nextEpsIter α δ := by
        rw [kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit hR (nextEpsIter_isEpsLimit α hδ) hA]
        refine Ordinal.iSup_le fun e => ?_
        have he_lt' : e.1 < ⨆ η : Iio δ, nextEpsIter α η.1 :=
          lt_of_lt_of_eq e.2.1 hsup
        obtain ⟨η, hη⟩ := Ordinal.lt_iSup_iff.1 he_lt'
        have hη1_lt : η.1 + 1 < δ := hδ.add_one_lt η.2
        have hη1_A : nextEpsIter α (η.1 + 1) < A :=
          (nextEpsIter_strictMono α hη1_lt).trans hA
        have hη1_fix : kappaVal R (nextEpsIter α (η.1 + 1)) =
            nextEpsIter α (η.1 + 1) :=
          (ih (η.1 + 1) hη1_lt (hη1_lt.le.trans hle) hη1_A).1
        have hlh_lt : lhVal e.1 < nextEpsIter α (η.1 + 1) := by
          have he_lt_succ : e.1 < nextEpsIter α (η.1 + 1) :=
            hη.trans (nextEpsIter_strictMono α (lt_add_one' η.1))
          have := lhVal_lt_kappaVal_of_lt hR he_lt_succ hη1_A
          rwa [hη1_fix] at this
        exact hlh_lt.le.trans (nextEpsIter_strictMono α hη1_lt).le
      exact le_antisymm hκ_le hle_self
    have hmin : Min1 (R 1) (nextEpsIter α δ) := by
      simpa [hfix] using (kappaVal_spec hR hA).1
    exact ⟨hfix, hmin, (min1_iff_openWall hR (nextEpsIter α δ)).1 hmin,
      (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit (nextEpsIter_isEps hαep δ))).2 hmin,
      hfix ▸ kappaVal_lt_coreBound hR hA⟩

/-- At every successor step of a small-`μ` `nextEpsIter` tower below `A`, the wall stays
strictly below the next epsilon and its base-`nextEps` logarithm is `0`. -/
theorem nextEpsIter_smallMu_step_log_zero {α β γ : O}
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hαfix : kappaVal R α = α)
    (hμ : ∀ δ < β, nextEpsIter α δ < A → muVal R (nextEpsIter α δ) ≤ nextEpsIter α δ)
    (hγ : γ < β) (hA : nextEpsIter α (γ + 1) < A) :
    lhVal (nextEpsIter α γ) < nextEpsIter α (γ + 1) ∧
    Ordinal.log (nextEpsIter α (γ + 1)) (lhVal (nextEpsIter α γ)) = 0 := by
  have hγA : nextEpsIter α γ < A :=
    (nextEpsIter_strictMono α (lt_add_one' γ)).trans hA
  have hγfix : kappaVal R (nextEpsIter α γ) = nextEpsIter α γ :=
    (nextEpsIter_smallMu_kappa_fixed hR hαA hαep hαfix hμ γ hγ.le hγA).1
  have hγep : (ω : O) ^ nextEpsIter α γ = nextEpsIter α γ :=
    nextEpsIter_isEps hαep γ
  have hKlt : kappaVal R (nextEpsIter α γ) < nextEps (nextEpsIter α γ) := by
    rw [hγfix]; exact lt_nextEps _
  have hlh : lhVal (nextEpsIter α γ) < nextEpsIter α (γ + 1) := by
    rw [nextEpsIter_add_one]
    exact (lhVal_lt_nextEps_of_mu_le_of_kappa_lt hR hγA hγep (hμ γ hγ hγA) hKlt).1
  have hlog : Ordinal.log (nextEpsIter α (γ + 1)) (lhVal (nextEpsIter α γ)) = 0 := by
    rw [nextEpsIter_add_one]
    exact (kappaVal_nextEps_eq_self_iff_unconditional hR hγA hγep).2.1
      (by rwa [← nextEpsIter_add_one])
  exact ⟨hlh, hlog⟩

/-- **Iterated `nextEpsLimit` stabilization:**
For any `n : ℕ`, if `α < A` is a `κ`-fixed epsilon and `muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ`
for all `γ < ω * n`, then `nextEpsLimit^[n] α` is `< A`, `κ`-fixed, `Min1`, `OpenWall`, `Stops`,
and `< coreBound`. -/
theorem nextEpsLimit_iterate_stabilizes {α : O} (n : ℕ)
    (hαA : α < A) (hαep : (ω : O) ^ α = α) (hαfix : kappaVal R α = α)
    (hμ : ∀ γ < (ω : O) * n, muVal R (nextEpsIter α γ) ≤ nextEpsIter α γ) :
    nextEpsLimit^[n] α < A ∧
    kappaVal R (nextEpsLimit^[n] α) = nextEpsLimit^[n] α ∧
    Min1 (R 1) (nextEpsLimit^[n] α) ∧
    OpenWall R (nextEpsLimit^[n] α) ∧
    Stops R (nextEpsLimit^[n] α) ∧
    nextEpsLimit^[n] α < coreBound := by
  have hltA_all : ∀ k : ℕ, nextEpsLimit^[k] α < A := by
    intro k
    induction k with
    | zero => simpa using hαA
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact nextEpsLimit_lt_A hR ih
  have hltA : nextEpsLimit^[n] α < A := hltA_all n
  have hltA' : nextEpsIter α (ω * n) < A := by
    rwa [← nextEpsLimit_iterate_eq_mul_omega0]
  have hres := nextEpsIter_smallMu_kappa_fixed hR hαA hαep hαfix
    (fun γ hγ _ => hμ γ hγ) (ω * n) le_rfl hltA'
  rw [← nextEpsLimit_iterate_eq_mul_omega0] at hres
  exact ⟨hltA, hres⟩

end SmallMuPropagation

/-! ### 3. Least self-exceeding breakdown theorem -/

section LeastBreakdown

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- **Least self-exceeding breakdown theorem:**
Let `L ≤ A` be an `IsEpsLimit` failing `TerminalCapClosed R L`, and let `α < L` be a
`κ`-fixed epsilon. Then there exists a **least** epsilon `β ∈ [α, L)` with `β < muVal R β`,
every epsilon `e ∈ [α, β]` is `κ`-fixed (`Min1`, `OpenWall`, `Stops`, `< coreBound`),
and in particular `β` itself is `κ`-fixed and `Stops`. -/
theorem least_self_exceeding_eps_is_kappa_fixed {L α : O}
    (hL : IsEpsLimit L) (hLA : L ≤ A) (hfail : ¬ TerminalCapClosed R L)
    (hαL : α < L) (hαep : (ω : O) ^ α = α) (hαfix : kappaVal R α = α) :
    ∃ β : O,
      IsLeast {e : O | α ≤ e ∧ e < L ∧ (ω : O) ^ e = e ∧ e < muVal R e} β ∧
      (∀ e : O, α ≤ e → e ≤ β → (ω : O) ^ e = e →
        kappaVal R e = e ∧ Min1 (R 1) e ∧ OpenWall R e ∧ Stops R e ∧ e < coreBound) := by
  let S : Set O := {e : O | α ≤ e ∧ e < L ∧ (ω : O) ^ e = e ∧ e < muVal R e}
  have hSne : S.Nonempty := by
    by_contra hempty
    have hall : ∀ e : O, α ≤ e → e < L → (ω : O) ^ e = e → muVal R e ≤ e := by
      intro e hαe heL heep
      by_contra hlt
      exact hempty ⟨e, hαe, heL, heep, lt_of_not_ge hlt⟩
    have hprop := smallMu_interval_propagation hR hαep hαL hLA hαfix hall
    exact hfail (hprop.2 hL).1
  obtain ⟨β, hβ⟩ := WellFounded.has_min Ordinal.lt_wf S hSne
  have hβ_least : IsLeast S β :=
    ⟨hβ.1, fun e he => le_of_not_gt (hβ.2 e he)⟩
  have hβ_small : ∀ e : O, α ≤ e → e < β → (ω : O) ^ e = e → muVal R e ≤ e := by
    intro e hαe heβ heep
    by_contra hlt
    exact hβ.2 e ⟨hαe, heβ.trans hβ.1.2.1, heep, lt_of_not_ge hlt⟩ heβ
  have hclosed : ∀ e : O, α ≤ e → e ≤ β → (ω : O) ^ e = e →
      kappaVal R e = e ∧ Min1 (R 1) e ∧ OpenWall R e ∧ Stops R e ∧ e < coreBound := by
    intro e hαe heβ heep
    have heA : e < A := (heβ.trans_lt hβ.1.2.1).trans_le hLA
    rcases eq_or_lt_of_le hαe with rfl | hα_lt_e
    · have hmin : Min1 (R 1) α := by simpa [hαfix] using (kappaVal_spec hR heA).1
      exact ⟨hαfix, hmin, (min1_iff_openWall hR α).1 hmin,
        (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit heep)).2 hmin,
        hαfix ▸ kappaVal_lt_coreBound hR heA⟩
    · have hsub : ∀ x : O, α ≤ x → x < e → (ω : O) ^ x = x → muVal R x ≤ x :=
        fun x hαx hxe hxep => hβ_small x hαx (hxe.trans_le heβ) hxep
      have hprop := smallMu_interval_propagation hR hαep hα_lt_e heA.le hαfix hsub
      rcases eps_succ_or_isEpsLimit_of_gt hαep heep hα_lt_e with
        ⟨p, hαp, hpe, hpep, hnext⟩ | hlim
      · have hpA : p < A := hpe.trans heA
        have hpfix : kappaVal R p = p := (hprop.1 p hαp hpe hpep).1
        have hpμ : muVal R p ≤ p := hsub p hαp hpe hpep
        have hres := kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le hR hpA hpep hpμ hpfix
        rw [← hnext]
        have hmin : Min1 (R 1) (nextEps p) := by
          have hA' : nextEps p < A := by rwa [hnext]
          simpa [hres.2.1] using (kappaVal_spec hR hA').1
        exact ⟨hres.2.1, hmin, hres.2.2.1, hres.2.2.2,
          hres.2.1 ▸ kappaVal_lt_coreBound hR (by rwa [hnext])⟩
      · have hfix : kappaVal R e = e := by
          have hκ_le : kappaVal R e ≤ e := by
            rw [kappaVal_eq_iSup_eps_lhVal_of_isEpsLimit hR hlim heA]
            refine Ordinal.iSup_le fun x => ?_
            have hlt_e : lhVal x.1 < e := by
              by_cases hxα : x.1 < α
              · have := lhVal_lt_kappaVal_of_lt hR hxα (hα_lt_e.trans heA)
                rw [hαfix] at this
                exact this.trans hα_lt_e
              · have hαx : α ≤ x.1 := le_of_not_gt hxα
                have hlh_lt : lhVal x.1 < nextEps x.1 :=
                  (hprop.1 x.1 hαx x.2.1 x.2.2).2.1
                exact hlh_lt.trans (hlim.2 x.1 x.2.1)
            exact hlt_e.le
          exact le_antisymm hκ_le (le_kappaVal hR heA)
        have hmin : Min1 (R 1) e := by simpa [hfix] using (kappaVal_spec hR heA).1
        exact ⟨hfix, hmin, (min1_iff_openWall hR e).1 hmin,
          (stops_iff_min1_of_isSuccLimit hR (eps_isSuccLimit heep)).2 hmin,
          hfix ▸ kappaVal_lt_coreBound hR heA⟩
  exact ⟨β, hβ_least, hclosed⟩

end LeastBreakdown

/-! ### 4. Unconditional `α₁ = nativeChainIndex 1` `nextEpsLimit` dichotomy -/

section Alpha1Dichotomy

variable {R : Rows} (hR : presents (· ≤ 2) false R)
include hR

/-- **Unconditional `α₁` `nextEpsLimit` dichotomy:**
Let `α₁ := nativeChainIndex 1` and `L₁ := nextEpsLimit α₁ = nextEpsIter α₁ ω`.
Unconditionally `L₁` is a `κ`-fixed `IsEpsLimit` `TerminalCapClosed` / `OpenWall` / `Stops`
point strictly above `chainValue 3` and `≤ nativeChainIndex 2 < A`, and one of two cases holds:
1. `L₁ = nativeChainIndex 2` (so `nextEps L₁ ≤ muVal R L₁` and
   `TerminalCapClosed R (nativeChainIndex 2)`), OR
2. `L₁ < nativeChainIndex 2` (and whenever `muVal R L₁ ≤ L₁`, the entire next `ω`-orbit
   `nextEps^[k] L₁` and `nextEpsLimit L₁ = nextEpsIter α₁ (ω * 2)` are `κ`-fixed `Stops`
   points `≤ nativeChainIndex 2 < A`). -/
theorem alpha1_nextEpsLimit_dichotomy :
    let α₁ := nativeChainIndex 1
    let L₁ := nextEpsLimit α₁
    L₁ = nextEpsIter α₁ ω ∧
    ((L₁ = nativeChainIndex 2 ∧
      nextEps L₁ ≤ muVal R L₁ ∧
      TerminalCapClosed R (nativeChainIndex 2)) ∨
    (L₁ < nativeChainIndex 2 ∧
      (muVal R L₁ ≤ L₁ →
        (∀ k : ℕ, kappaVal R (nextEps^[k] L₁) = nextEps^[k] L₁ ∧
          Stops R (nextEps^[k] L₁) ∧
          nextEps^[k] L₁ < nextEpsLimit L₁) ∧
        nextEpsLimit L₁ = nextEpsIter α₁ (ω * 2) ∧
        nextEpsLimit L₁ ≤ nativeChainIndex 2 ∧
        IsEpsLimit (nextEpsLimit L₁) ∧
        kappaVal R (nextEpsLimit L₁) = nextEpsLimit L₁ ∧
        Stops R (nextEpsLimit L₁)))) := by
  intro α₁ L₁
  have hTow := alpha1_nextEpsLimit_stops_tower hR
  dsimp only at hTow
  obtain ⟨-, hL1le, hL1A, hL1isLim, hL1fix, hL1TCC, -, -, -, hL1stops, -⟩ := hTow
  have hL1eq : L₁ = nextEpsIter α₁ ω := (nextEpsIter_omega0_eq_nextEpsLimit α₁).symm
  refine ⟨hL1eq, ?_⟩
  rcases eq_or_lt_of_le hL1le with heq | hlt
  · left
    refine ⟨heq, ?_, ?_⟩
    · change nextEps (nextEpsLimit (nativeChainIndex 1)) ≤ muVal R (nextEpsLimit (nativeChainIndex 1))
      rw [heq]; exact nextEps_le_mu_nativeChainIndex_succ hR 1
    · simpa [heq] using hL1TCC
  · right
    refine ⟨hlt, fun hμ => ?_⟩
    have hL1ep : (ω : O) ^ L₁ = L₁ := hL1isLim.1
    have h1 := kappaVal_nextEps_eq_self_of_kappa_fixed_of_mu_le hR hL1A hL1ep hμ hL1fix
    have hK0lt : kappaVal R (nextEps L₁) < nextEps (nextEps L₁) := by
      rw [h1.2.1]; exact lt_nextEps _
    have hLim2 := nextEpsLimit_fixed_and_stops hR hL1A hK0lt
    dsimp only at hLim2
    obtain ⟨-, -, hLim2isLim, hLim2fix, -, -, -, -, hLim2stops, -⟩ := hLim2
    have hL2eq : nextEpsLimit L₁ = nextEpsIter α₁ (ω * 2) := by
      show nextEpsLimit (nextEpsLimit α₁) = nextEpsIter α₁ (ω * (2 : ℕ))
      exact nextEpsLimit_iterate_eq_mul_omega0 α₁ 2
    have hL2le : nextEpsLimit L₁ ≤ nativeChainIndex 2 :=
      nextEpsLimit_le_of_isEpsLimit (nativeChainIndex_succ_isEpsLimit hR 1) hlt
    have hstep : ∀ k : ℕ, kappaVal R (nextEps^[k] L₁) = nextEps^[k] L₁ ∧
        Stops R (nextEps^[k] L₁) ∧
        nextEps^[k] L₁ < nextEpsLimit L₁ := by
      intro k
      match k with
      | 0 => exact ⟨hL1fix, hL1stops, nextEps_iter_lt_nextEpsLimit L₁ 0⟩
      | 1 => exact ⟨h1.2.1, h1.2.2.2, nextEps_iter_lt_nextEpsLimit L₁ 1⟩
      | k + 2 =>
        have hst := nextEps_iter_stabilizes hR hL1A hK0lt k
        exact ⟨hst.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, nextEps_iter_lt_nextEpsLimit L₁ (k + 2)⟩
    exact ⟨hstep, hL2eq, hL2le, hLim2isLim, hLim2fix, hLim2stops⟩

end Alpha1Dichotomy

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaPowOmegaSq : NONote := ⟨.oadd nOmegaSq.val 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω^(ω^2)) = ω^(ω^2) + ω^2 + 2` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaSq :
    endpoint nOmegaPowOmegaSq.val =
      .oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val) := by decide

theorem r1calc_interval_omegaPowOmegaSq_at_wall :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 nTwo.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmegaSq_past_wall :
    intervalCheck nOmegaPowOmegaSq
      ⟨.oadd nOmegaSq.val 1 (.oadd nTwo.val 1 (.oadd .zero 3 .zero)), by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsNextEpsIter

#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_zero
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_add_one
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_limit
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_strictMono
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_isEps_of_pos
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_isEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_add
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_omega0_eq_nextEpsLimit
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsLimit_iterate_eq_mul_omega0
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_smallMu_kappa_fixed
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsIter_smallMu_step_log_zero
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.nextEpsLimit_iterate_stabilizes
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.least_self_exceeding_eps_is_kappa_fixed
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.alpha1_nextEpsLimit_dichotomy
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.r1calc_endpoint_omegaPowOmegaSq
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.r1calc_interval_omegaPowOmegaSq_at_wall
#print axioms LogicUnity.CrossRepo.HeightStopsNextEpsIter.r1calc_interval_omegaPowOmegaSq_past_wall
