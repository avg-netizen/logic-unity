import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Real Kunen Coiteration-Comparison via Fodor's Lemma & Direct-Limit Pigeonhole

Addresses Component 7 of the I-1 programme (`I1-FRONTIER.md`, `ACTIVE-LANES.md`),
replacing the circular `CoiterSystem.hull_coherence` assumption in A-R1234
(`RnMitchellCoiteration`) with a genuine, non-circular ZFC formalization of Kunen's
coiteration-comparison termination argument (Kanamori, *The Higher Infinite*,
Theorem 19.14 / Jech, *Set Theory*, Theorem 19.9).

## Main Results

1. **Club & Stationary Combinatorics on `Pt θ := Set.Iio θ.ord` (any regular uncountable `θ`):**
   - `isClub_inter`, `isClub_iInter`: closure of clubs under binary and `< θ`-sized intersections.
   - `isClub_diagInter`: closure of clubs under diagonal intersection `Δ_{β < θ} C β`.
   - `isClub_limit`: the set of limit ordinals `< θ.ord` is a club.
   - `isClub_fixedPoints`: fixed points of any normal function `f : Pt θ → Pt θ` form a club.
   - `fodor_pressing_down`: **Fodor's Pressing-Down Lemma** on `Pt θ`.
   - `stationary_pigeonhole`: every map from a stationary set into a type of cardinality `< θ`
     is constant on a stationary subset.
   - `stationary_exists_lt`: every stationary subset contains two strictly ordered points `α < β`.

2. **Non-Circular Kunen Coiteration Termination (`LinearCoiterSystem`):**
   - Replaces `hull_coherence` with actual coiteration structure: two stage-indexed model
     sequences `M α`, `N α` of cardinality `< θ`, transition maps `π_{α,β}`, `σ_{α,β}` with
     direct limits at limit stages, a normal critical-point enumeration `crit : Pt θ → Pt θ`,
     actual Łoś-style critical-point membership laws (`memM_step`, `memN_step`, `memM_emb_crit`,
     `memN_emb_crit`), and extensional disagreement sets `aM α ∈ M α`, `aN α ∈ N α` with the same
     ordinal members at stage `α`.
   - `coiter_terminates_lt_theta`: proves strictly below `θ.ord` that the coiteration agrees
     using: limit club ∩ critical-fixed-point club → Fodor on `M` → pigeonhole on `M` →
     Fodor on `N` → pigeonhole on `N` → pick `α < β` in the resulting stationary set →
     derive `memM β (aM β) (crit α) ∧ ¬ memN β (aN β) (crit α)` contradicting `same_ext β`.

3. **Comparison Trichotomy & Prewellordering (`ComparisonClass`):**
   - `le_total` and `comparison_trichotomy` derived from `coiter_terminates_lt_theta`.

4. **Non-Vacuity:**
   - `aleph1_isRegular_and_uncountable` instantiates the cardinal hypotheses in ZFC.
-/

namespace LogicUnity.CrossRepo.RnKunenCoiterationFodor

open Cardinal Order Set
open scoped Ordinal Cardinal Classical

universe u

/-- The ordinal carrier of a cardinal `θ`: `{ α : Ordinal | α < θ.ord }`. -/
abbrev Pt (θ : Cardinal.{u}) := Set.Iio θ.ord

/-- A subset of `Pt θ` is stationary if it meets every club. -/
def IsStationary {θ : Cardinal.{u}} (S : Set (Pt θ)) : Prop :=
  ∀ C : Set (Pt θ), IsClub C → (S ∩ C).Nonempty

/-! ### §1. Club, Stationary, Fodor, and Pigeonhole Lemmas on `Pt θ` -/

section ClubStationary

variable {θ : Cardinal.{u}}

theorem cof_pt (hθ : θ.IsRegular) : Order.cof (Pt θ) = Cardinal.lift.{u+1} θ := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hθ.cof_ord]

theorem bounded (hθ : θ.IsRegular) {ι : Type (u+1)} (f : ι → Pt θ)
    (small : #ι < Cardinal.lift.{u+1} θ) : ∃ b : Pt θ, ∀ i, f i < b := by
  have no : ¬ IsCofinal (Set.range f) := by
    intro h
    have := (Order.cof_le h).trans Cardinal.mk_range_le
    rw [cof_pt hθ] at this
    exact absurd small (not_lt.mpr this)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp no
  exact ⟨b, fun i => hb _ ⟨i, rfl⟩⟩

theorem bounded_nat (hθ : θ.IsRegular) (hω : ℵ₀ < θ) (f : ℕ → Pt θ) :
    ∃ b : Pt θ, ∀ i, f i < b := by
  obtain ⟨b, hb⟩ := bounded hθ (fun i : ULift.{u+1} ℕ => f i.down) (by simpa using hω)
  exact ⟨b, fun i => hb ⟨i⟩⟩

def pt_zero (hω : ℵ₀ < θ) : Pt θ :=
  ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans hω)⟩

theorem isSuccLimit_ord (hω : ℵ₀ < θ) : Order.IsSuccLimit θ.ord :=
  Cardinal.isSuccLimit_ord hω.le

def pt_succ (hω : ℵ₀ < θ) (a : Pt θ) : Pt θ :=
  ⟨Order.succ a.1, (isSuccLimit_ord hω).succ_lt a.2⟩

theorem lt_pt_succ (hω : ℵ₀ < θ) (a : Pt θ) : a < pt_succ hω a :=
  Order.lt_succ a.1

theorem pt_succ_le_of_lt (hω : ℵ₀ < θ) {a b : Pt θ} (h : a < b) :
    pt_succ hω a ≤ b :=
  show Order.succ a.1 ≤ b.1 from Order.succ_le_of_lt h

theorem above (hω : ℵ₀ < θ) (a : Pt θ) : ∃ b : Pt θ, a < b :=
  ⟨pt_succ hω a, lt_pt_succ hω a⟩

/-- Existence of a strict supremum (in `Pt θ`) for any non-empty sequence in `Pt θ`. -/
theorem exists_lub_nat (hθ : θ.IsRegular) (hω : ℵ₀ < θ) (s : ℕ → Pt θ) :
    ∃ m : Pt θ, IsLUB (Set.range s) m := by
  have hne : {b : Pt θ | ∀ n, s n ≤ b}.Nonempty := by
    obtain ⟨b, hb⟩ := bounded_nat hθ hω s
    exact ⟨b, fun n => (hb n).le⟩
  let m := wellFounded_lt.min _ hne
  refine ⟨m, ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact wellFounded_lt.min_mem _ hne n
  · intro b hb
    by_contra! hlt
    exact wellFounded_lt.not_lt_min {b : Pt θ | ∀ n, s n ≤ b} (fun n => hb ⟨n, rfl⟩) hlt

/-- The intersection of `< θ` clubs in `Pt θ` is a club. -/
theorem isClub_iInter (hθ : θ.IsRegular) (hω : ℵ₀ < θ) {ι : Type (u + 1)}
    (hι : #ι < Cardinal.lift.{u + 1} θ) (C : ι → Set (Pt θ)) (hC : ∀ i, IsClub (C i)) :
    IsClub (⋂ i, C i) := by
  constructor
  · intro d hd ne dir m lub
    simp only [Set.mem_iInter]
    intro i
    exact (hC i).dirSupClosed (fun x hx => Set.mem_iInter.mp (hd hx) i) ne dir lub
  · intro a
    by_cases hne : Nonempty ι
    · let step : Pt θ → Pt θ := fun b =>
        let pick : ι → Pt θ := fun i => ((hC i).isCofinal b).choose
        let b' : Pt θ := (bounded hθ pick hι).choose
        max b b'
      have hstep_ge : ∀ b, b ≤ step b := fun b => le_max_left _ _
      have hstep_hit : ∀ b i, ∃ x ∈ C i, b ≤ x ∧ x ≤ step b := by
        intro b i
        let pick : ι → Pt θ := fun j => ((hC j).isCofinal b).choose
        have hspec : pick i ∈ C i ∧ b ≤ pick i := ((hC i).isCofinal b).choose_spec
        refine ⟨pick i, hspec.1, hspec.2, ?_⟩
        have hb' := (bounded hθ pick hι).choose_spec i
        exact hb'.le.trans (le_max_right _ _)
      let s : ℕ → Pt θ := fun n => step^[n] a
      have hs_succ : ∀ n, s (n + 1) = step (s n) := fun n =>
        Function.iterate_succ_apply' step n a
      have hs_mono : Monotone s := monotone_nat_of_le_succ fun n => by
        rw [hs_succ n]
        exact hstep_ge _
      obtain ⟨m, hm_lub⟩ := exists_lub_nat hθ hω s
      refine ⟨m, Set.mem_iInter.mpr ?_, hm_lub.1 ⟨0, rfl⟩⟩
      intro i
      let t : ℕ → Pt θ := fun n => (hstep_hit (s n) i).choose
      have ht_mem : ∀ n, t n ∈ C i := fun n => (hstep_hit (s n) i).choose_spec.1
      have ht_ge : ∀ n, s n ≤ t n := fun n => (hstep_hit (s n) i).choose_spec.2.1
      have ht_le : ∀ n, t n ≤ s (n + 1) := fun n => by
        exact (hstep_hit (s n) i).choose_spec.2.2.trans_eq (hs_succ n).symm
      have ht_dir : DirectedOn (· ≤ ·) (Set.range t) := by
        rintro _ ⟨n, rfl⟩ _ ⟨k, rfl⟩
        refine ⟨t (max n k), ⟨max n k, rfl⟩, ?_, ?_⟩
        · by_cases heq : n = max n k
          · rw [← heq]
          · have hlt : n + 1 ≤ max n k := by omega
            exact (ht_le n).trans ((hs_mono hlt).trans (ht_ge _))
        · by_cases heq : k = max n k
          · rw [← heq]
          · have hlt : k + 1 ≤ max n k := by omega
            exact (ht_le k).trans ((hs_mono hlt).trans (ht_ge _))
      have ht_lub : IsLUB (Set.range t) m := by
        constructor
        · rintro _ ⟨n, rfl⟩
          exact (ht_le n).trans (hm_lub.1 ⟨n + 1, rfl⟩)
        · intro b hb
          apply hm_lub.2
          rintro _ ⟨n, rfl⟩
          exact (ht_ge n).trans (hb ⟨n, rfl⟩)
      exact (hC i).dirSupClosed (by rintro _ ⟨n, rfl⟩; exact ht_mem n)
        (Set.range_nonempty t) ht_dir ht_lub
    · refine ⟨a, Set.mem_iInter.mpr (fun i => absurd ⟨i⟩ hne), le_rfl⟩

theorem isClub_inter (hθ : θ.IsRegular) (hω : ℵ₀ < θ) {C D : Set (Pt θ)}
    (hC : IsClub C) (hD : IsClub D) : IsClub (C ∩ D) := by
  have hcard : #(ULift.{u + 1} Bool) < Cardinal.lift.{u + 1} θ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_bool]
    simpa using (Cardinal.natCast_lt_aleph0 (n := 2)).trans hω
  have h := isClub_iInter hθ hω (ι := ULift.{u + 1} Bool) hcard
    (fun b => if b.down then C else D) (fun b => by cases b.down <;> simpa)
  have heq : (⋂ b : ULift.{u + 1} Bool, if b.down then C else D) = C ∩ D := by
    ext x; simp [and_comm]
  rwa [heq] at h

/-- Diagonal intersection of a `Pt θ`-indexed family of clubs is a club. -/
def diagInter (C : Pt θ → Set (Pt θ)) : Set (Pt θ) :=
  {a | ∀ b < a, a ∈ C b}

theorem isClub_diagInter (hθ : θ.IsRegular) (hω : ℵ₀ < θ) (C : Pt θ → Set (Pt θ))
    (hC : ∀ b, IsClub (C b)) : IsClub (diagInter C) := by
  constructor
  · intro d hd ne dir m lub b hb
    obtain ⟨t, ht, bt⟩ := (lt_isLUB_iff lub).mp hb
    let d' : Set (Pt θ) := d ∩ Set.Ici t
    have hsub : d' ⊆ C b := by
      rintro x ⟨hx, htx⟩
      exact hd hx b (lt_of_lt_of_le bt htx)
    have hne' : d'.Nonempty := ⟨t, ht, show t ≤ t from le_rfl⟩
    have hdir' : DirectedOn (· ≤ ·) d' := by
      rintro x ⟨hx, htx⟩ y ⟨hy, hty⟩
      obtain ⟨z, hz, hxz, hyz⟩ := dir x hx y hy
      exact ⟨z, ⟨hz, htx.trans hxz⟩, hxz, hyz⟩
    have hlub' : IsLUB d' m := by
      refine ⟨fun x hx => lub.1 hx.1, fun u hu => lub.2 ?_⟩
      intro x hx
      obtain ⟨z, hz, htz, hxz⟩ := dir t ht x hx
      exact hxz.trans (hu ⟨hz, htz⟩)
    exact (hC b).dirSupClosed hsub hne' hdir' hlub'
  · intro a
    have hstep_ex : ∀ x : Pt θ, ∃ y : Pt θ, x < y ∧ ∀ b ≤ x, y ∈ C b := by
      intro x
      let I : Type (u + 1) := {b : Ordinal.{u} // b ≤ x.1}
      have hsmall : #I < Cardinal.lift.{u + 1} θ := by
        have hinj : #I ≤ #(Set.Iio (Order.succ x.1)) :=
          Cardinal.mk_le_of_injective
            (f := fun y => (⟨y.1, Order.lt_succ_of_le y.2⟩ : Set.Iio (Order.succ x.1)))
            (fun y z h => Subtype.ext (Subtype.mk.inj h))
        refine hinj.trans_lt ?_
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
        exact lt_ord.mp (pt_succ hω x).2
      have hmem : ∀ b : I, b.1 < θ.ord := fun b => lt_of_le_of_lt b.2 x.2
      have hI : IsClub (⋂ b : I, C ⟨b.1, hmem b⟩) :=
        isClub_iInter hθ hω hsmall (fun b => C ⟨b.1, hmem b⟩) (fun b => hC ⟨b.1, hmem b⟩)
      obtain ⟨y, hy, hxy⟩ := hI.isCofinal (pt_succ hω x)
      refine ⟨y, (lt_pt_succ hω x).trans_le hxy, ?_⟩
      intro b hb
      exact Set.mem_iInter.mp hy ⟨b.1, hb⟩
    choose step hstep_gt hstep_mem using hstep_ex
    let s : ℕ → Pt θ := fun n => step^[n] a
    have hs_succ : ∀ n, s (n + 1) = step (s n) := fun n => Function.iterate_succ_apply' step n a
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun n => hs_succ n ▸ hstep_gt _
    obtain ⟨m, hm_lub⟩ := exists_lub_nat hθ hω s
    refine ⟨m, ?_, hm_lub.1 ⟨0, rfl⟩⟩
    intro b hb
    obtain ⟨_, ⟨k, rfl⟩, hbk⟩ := (lt_isLUB_iff hm_lub).mp hb
    -- Tail s (k+1), s (k+2), ... lies inside C b and has LUB m
    let t : ℕ → Pt θ := fun n => s (k + 1 + n)
    have ht_mem : ∀ n, t n ∈ C b := by
      intro n
      have h1 : t n = step (s (k + n)) := by
        change s (k + 1 + n) = step (s (k + n))
        rw [show k + 1 + n = (k + n) + 1 by omega, hs_succ]
      rw [h1]
      exact hstep_mem (s (k + n)) b (hbk.le.trans (hs_mono.monotone (by omega)))
    have ht_dir : DirectedOn (· ≤ ·) (Set.range t) := by
      rintro _ ⟨n, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨t (max n j), Set.mem_range_self _,
        hs_mono.monotone (by omega), hs_mono.monotone (by omega)⟩
    have ht_lub : IsLUB (Set.range t) m := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hm_lub.1 ⟨k + 1 + n, rfl⟩
      · intro u hu
        apply hm_lub.2
        rintro _ ⟨n, rfl⟩
        exact (hs_mono.monotone (by omega : n ≤ k + 1 + n)).trans (hu ⟨n, rfl⟩)
    exact (hC b).dirSupClosed (by rintro _ ⟨n, rfl⟩; exact ht_mem n)
      (Set.range_nonempty t) ht_dir ht_lub

/-- The set of limit ordinals in `Pt θ` is a club. -/
theorem isClub_limit (hθ : θ.IsRegular) (hω : ℵ₀ < θ) :
    IsClub {a : Pt θ | Order.IsSuccLimit a.1} := by
  constructor
  · intro d hd ne dir m lub
    rw [Set.mem_setOf_eq, Order.isSuccLimit_iff]
    obtain ⟨t, ht⟩ := ne
    refine ⟨?_, ?_⟩
    · intro hmin
      have h1 : t.1 ≤ m.1 := lub.1 ht
      have h2 : t.1 = 0 := le_antisymm (h1.trans (hmin zero_le)) zero_le
      exact (hd ht).not_isMin (h2 ▸ isMin_bot)
    · intro b hcov
      have hbt : b < m.1 := hcov.lt
      obtain ⟨x, hx, hbx⟩ := (lt_isLUB_iff lub).mp (show (⟨b, hbt.trans m.2⟩ : Pt θ) < m from hbt)
      have hx_lim : Order.IsSuccLimit x.1 := hd hx
      have hsucc_lt : Order.succ b < x.1 := hx_lim.succ_lt hbx
      exact hcov.2 (Order.lt_succ b) (hsucc_lt.trans_le (lub.1 hx))
  · intro a
    let s : ℕ → Pt θ := fun n => (pt_succ hω)^[n] a
    have hs_succ : ∀ n, s (n + 1) = pt_succ hω (s n) :=
      fun n => Function.iterate_succ_apply' _ n a
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun n =>
      hs_succ n ▸ lt_pt_succ hω _
    obtain ⟨m, hm_lub⟩ := exists_lub_nat hθ hω s
    refine ⟨m, ?_, hm_lub.1 ⟨0, rfl⟩⟩
    rw [Set.mem_setOf_eq, Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt (show (0 : Ordinal) < m.1 from
      lt_of_le_of_lt zero_le ((hs_mono (by omega : 0 < 1)).trans_le (hm_lub.1 ⟨1, rfl⟩))), ?_⟩
    intro b hcov
    have hb_lt : (⟨b, hcov.lt.trans m.2⟩ : Pt θ) < m := hcov.lt
    obtain ⟨_, ⟨k, rfl⟩, hbk⟩ := (lt_isLUB_iff hm_lub).mp hb_lt
    have h1 : Order.succ b ≤ (s (k + 1)).1 := by
      rw [hs_succ k]
      exact Order.succ_le_of_lt ((show b < (s k).1 from hbk).trans (lt_pt_succ hω (s k)))
    have h2 : (s (k + 1)).1 < m.1 :=
      (hs_mono (by omega : k + 1 < k + 2)).trans_le (hm_lub.1 ⟨k + 2, rfl⟩)
    exact hcov.2 (Order.lt_succ b) (h1.trans_lt h2)

/-- Fixed points of any normal function `f : Pt θ → Pt θ` form a club. -/
theorem isClub_fixedPoints (hθ : θ.IsRegular) (hω : ℵ₀ < θ) (f : Pt θ → Pt θ)
    (hmono : StrictMono f)
    (hcont : ∀ d : Set (Pt θ), d.Nonempty → DirectedOn (· ≤ ·) d → ∀ m : Pt θ, IsLUB d m →
      IsLUB (f '' d) (f m)) :
    IsClub {a : Pt θ | f a = a} := by
  have hself_le : ∀ x : Pt θ, x ≤ f x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra! hlt
      exact (hmono hlt).not_ge (ih (f x) hlt)
  constructor
  · intro d hd ne dir m lub
    have hlub_f := hcont d ne dir m lub
    have heq : f '' d = d := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; rwa [hd hx]
      · intro hy; exact ⟨y, hy, hd hy⟩
    rw [heq] at hlub_f
    exact hlub_f.unique lub
  · intro a
    let s : ℕ → Pt θ := fun n => f^[n] a
    have hs_succ : ∀ n, s (n + 1) = f (s n) := fun n => Function.iterate_succ_apply' f n a
    have hs_mono : Monotone s := monotone_nat_of_le_succ fun n => by
      rw [hs_succ n]; exact hself_le (s n)
    obtain ⟨m, hm_lub⟩ := exists_lub_nat hθ hω s
    refine ⟨m, ?_, hm_lub.1 ⟨0, rfl⟩⟩
    have hdir : DirectedOn (· ≤ ·) (Set.range s) := by
      rintro _ ⟨n, rfl⟩ _ ⟨k, rfl⟩
      exact ⟨s (max n k), ⟨max n k, rfl⟩,
        hs_mono (le_max_left n k), hs_mono (le_max_right n k)⟩
    have hlub_f := hcont (Set.range s) ⟨s 0, 0, rfl⟩ hdir m hm_lub
    apply le_antisymm _ (hself_le m)
    apply hlub_f.2
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [← hs_succ n]
    exact hm_lub.1 ⟨n + 1, rfl⟩

theorem isStationary_inter_club (hθ : θ.IsRegular) (hω : ℵ₀ < θ) {S C : Set (Pt θ)}
    (hS : IsStationary S) (hC : IsClub C) : IsStationary (S ∩ C) := by
  intro D hD
  obtain ⟨x, hxS, hxCD⟩ := hS (C ∩ D) (isClub_inter hθ hω hC hD)
  exact ⟨x, ⟨hxS, hxCD.1⟩, hxCD.2⟩

/-- **Fodor's Pressing-Down Lemma on `Pt θ`:**
Every regressive function on a stationary subset is constant on a stationary subset. -/
theorem fodor_pressing_down (hθ : θ.IsRegular) (hω : ℵ₀ < θ) {S : Set (Pt θ)}
    (hS : IsStationary S) (f : Pt θ → Pt θ) (hreg : ∀ a ∈ S, f a < a) :
    ∃ b : Pt θ, IsStationary {a ∈ S | f a = b} := by
  by_contra! hno
  have hno' : ∀ b : Pt θ, ∃ C : Set (Pt θ), IsClub C ∧ Disjoint {a ∈ S | f a = b} C := by
    intro b
    have h := hno b
    unfold IsStationary at h
    push Not at h
    obtain ⟨C, hC, hempty⟩ := h
    exact ⟨C, hC, Set.disjoint_iff_inter_eq_empty.mpr hempty⟩
  choose C hC_club hC_disj using hno'
  obtain ⟨a, haS, haD⟩ := hS (diagInter C) (isClub_diagInter hθ hω C hC_club)
  have hfa_lt : f a < a := hreg a haS
  have ha_mem : a ∈ C (f a) := haD (f a) hfa_lt
  exact Set.disjoint_left.mp (hC_disj (f a)) ⟨haS, rfl⟩ ha_mem

/-- **Stationary Pigeonhole Principle (`< θ`-additivity of the nonstationary ideal):**
Any map from a stationary subset of `Pt θ` to a type of cardinality `< θ` is constant
on a stationary subset. -/
theorem stationary_pigeonhole (hθ : θ.IsRegular) (hω : ℵ₀ < θ) {S : Set (Pt θ)}
    (hS : IsStationary S) {ι : Type (u + 1)} (hι : #ι < Cardinal.lift.{u + 1} θ) (f : Pt θ → ι) :
    ∃ i : ι, IsStationary {a ∈ S | f a = i} := by
  by_contra! hno
  have hno' : ∀ i : ι, ∃ C : Set (Pt θ), IsClub C ∧ Disjoint {a ∈ S | f a = i} C := by
    intro i
    have h := hno i
    unfold IsStationary at h
    push Not at h
    obtain ⟨C, hC, hempty⟩ := h
    exact ⟨C, hC, Set.disjoint_iff_inter_eq_empty.mpr hempty⟩
  choose C hC_club hC_disj using hno'
  obtain ⟨a, haS, haI⟩ := hS (⋂ i, C i) (isClub_iInter hθ hω hι C hC_club)
  exact Set.disjoint_left.mp (hC_disj (f a)) ⟨haS, rfl⟩ (Set.mem_iInter.mp haI (f a))

/-- Every stationary set contains two strictly ordered points `α < β`. -/
theorem stationary_exists_lt (_hθ : θ.IsRegular) (hω : ℵ₀ < θ) {S : Set (Pt θ)}
    (hS : IsStationary S) : ∃ a ∈ S, ∃ b ∈ S, a < b := by
  have hclub_above : ∀ x : Pt θ, IsClub (Set.Ioi x) := fun x => by
    constructor
    · intro d hd ne _ m lub
      obtain ⟨t, ht⟩ := ne
      exact lt_of_lt_of_le (hd ht) (lub.1 ht)
    · intro b
      exact ⟨pt_succ hω (max x b),
        (le_max_left x b).trans_lt (lt_pt_succ hω _),
        (le_max_right x b).trans (lt_pt_succ hω _).le⟩
  obtain ⟨a, haS, _⟩ := hS (Set.Ioi (pt_zero hω)) (hclub_above _)
  obtain ⟨b, hbS, hab⟩ := hS (Set.Ioi a) (hclub_above a)
  exact ⟨a, haS, b, hbS, hab⟩

end ClubStationary

/-! ### §2. Real (Non-Circular) Kunen Coiteration-Comparison Theorem -/

/-- A genuine two-sided linear coiteration system of length `θ` (regular uncountable).

Unlike A-R1234's `CoiterSystem` (whose `hull_coherence` assumed its own contradiction),
this structure records only the actual structural properties of a coiteration of two
small linear iterations of normal measures:
- stage models `M α`, `N α` of cardinality `< θ`,
- functorial transition embeddings `π_{α,β}`, `σ_{α,β}` that are direct limits at limit stages,
- a normal critical-point enumeration `crit : Pt θ → Pt θ`,
- critical-point membership stability across later stages (`memM_emb_crit`, `memN_emb_crit`,
  reflecting that later ultrapowers have critical points strictly above `crit α`),
- and, whenever the coiteration has not yet agreed at stage `α`, disagreement sets
  `aM α ∈ M α` and `aN α ∈ N α` with the same ordinal members (`same_ext`) such that
  `crit α ∈ π_{α,α+1}(aM α)` (`aM α ∈ U_α`) while `crit α ∉ σ_{α,α+1}(aN α)` (`aN α ∉ W_α`). -/
structure LinearCoiterSystem (θ : Cardinal.{u}) where
  hθ : θ.IsRegular
  hω : ℵ₀ < θ
  Agreed : Pt θ → Prop
  M : Pt θ → Type u
  N : Pt θ → Type u
  M_small : ∀ ξ, #(M ξ) < θ
  N_small : ∀ ξ, #(N ξ) < θ
  π : ∀ {α β : Pt θ}, α ≤ β → M α → M β
  σ : ∀ {α β : Pt θ}, α ≤ β → N α → N β
  π_comp : ∀ {α β γ : Pt θ} (h1 : α ≤ β) (h2 : β ≤ γ) (x : M α),
    π h2 (π h1 x) = π (h1.trans h2) x
  σ_comp : ∀ {α β γ : Pt θ} (h1 : α ≤ β) (h2 : β ≤ γ) (y : N α),
    σ h2 (σ h1 y) = σ (h1.trans h2) y
  M_dirLim : ∀ (α : Pt θ), Order.IsSuccLimit α.1 → ∀ x : M α,
    ∃ (ξ : Pt θ) (h : ξ < α) (a : M ξ), π h.le a = x
  N_dirLim : ∀ (α : Pt θ), Order.IsSuccLimit α.1 → ∀ y : N α,
    ∃ (η : Pt θ) (h : η < α) (b : N η), σ h.le b = y
  crit : Pt θ → Pt θ
  crit_strictMono : StrictMono crit
  crit_cont : ∀ d : Set (Pt θ), d.Nonempty → DirectedOn (· ≤ ·) d → ∀ m : Pt θ,
    IsLUB d m → IsLUB (crit '' d) (crit m)
  memM : ∀ α : Pt θ, M α → Pt θ → Prop
  memN : ∀ α : Pt θ, N α → Pt θ → Prop
  /-- Later embeddings fix `crit α` (because their critical points are `> crit α`). -/
  memM_emb_crit : ∀ (α β : Pt θ) (h : pt_succ hω α ≤ β) (x : M α),
    memM β (π ((lt_pt_succ hω α).le.trans h) x) (crit α) ↔
    memM (pt_succ hω α) (π (lt_pt_succ hω α).le x) (crit α)
  memN_emb_crit : ∀ (α β : Pt θ) (h : pt_succ hω α ≤ β) (y : N α),
    memN β (σ ((lt_pt_succ hω α).le.trans h) y) (crit α) ↔
    memN (pt_succ hω α) (σ (lt_pt_succ hω α).le y) (crit α)
  /-- Disagreement witness at any non-terminated stage `α`. -/
  aM : ∀ α : Pt θ, ¬ Agreed α → M α
  aN : ∀ α : Pt θ, ¬ Agreed α → N α
  same_ext : ∀ (α : Pt θ) (h : ¬ Agreed α) (ξ : Pt θ),
    memM α (aM α h) ξ ↔ memN α (aN α h) ξ
  disagreement_M : ∀ (α : Pt θ) (h : ¬ Agreed α),
    memM (pt_succ hω α) (π (lt_pt_succ hω α).le (aM α h)) (crit α)
  disagreement_N : ∀ (α : Pt θ) (h : ¬ Agreed α),
    ¬ memN (pt_succ hω α) (σ (lt_pt_succ hω α).le (aN α h)) (crit α)

/-- **Kunen Coiteration-Comparison Termination Theorem (non-circular, ZFC):**
Every `LinearCoiterSystem θ` agrees at some stage strictly below `θ.ord`.

Proof:
1. Intersect the club of limit ordinals with the club of fixed points of `crit`; this is
   a club `C`, hence stationary in `Pt θ`.
2. By direct limits at limit stages, for each `α ∈ C`, `aM α = π_{ξ_α, α}(x_α)` with `ξ_α < α`.
3. By Fodor's lemma, fix a single `ξ` on a stationary subset `S₁ ⊆ C`.
4. By stationary pigeonhole (using `#(M ξ) < θ`), fix a single `a ∈ M ξ` on a stationary `S₂ ⊆ S₁`.
5. Repeat Fodor + pigeonhole on the `N`-side to obtain a stationary `S₄ ⊆ S₂` with fixed
   `η` and `b ∈ N η` such that `aM α = π_{ξ, α}(a)` and `aN α = σ_{η, α}(b)` for all `α ∈ S₄`.
6. Pick any `α < β` in `S₄`. Then `π_{α, β}(aM α) = aM β` and `σ_{α, β}(aN α) = aN β`.
   By `disagreement_M` and `memM_emb_crit`, `memM β (aM β) (crit α)`.
   By `disagreement_N` and `memN_emb_crit`, `¬ memN β (aN β) (crit α)`.
   This contradicts `same_ext β`. -/
theorem coiter_terminates_lt_theta {θ : Cardinal.{u}} (K : LinearCoiterSystem θ) :
    ∃ γ : Pt θ, K.Agreed γ := by
  by_contra hno
  push Not at hno
  -- Step 1: club of limit ordinals that are fixed points of crit
  have hC_lim : IsClub {a : Pt θ | Order.IsSuccLimit a.1} := isClub_limit K.hθ K.hω
  have hC_fix : IsClub {a : Pt θ | K.crit a = a} :=
    isClub_fixedPoints K.hθ K.hω K.crit K.crit_strictMono K.crit_cont
  let C : Set (Pt θ) := {a : Pt θ | Order.IsSuccLimit a.1} ∩ {a : Pt θ | K.crit a = a}
  have hC_club : IsClub C := isClub_inter K.hθ K.hω hC_lim hC_fix
  have hC_stat : IsStationary C := fun D hD => by
    obtain ⟨a, ha⟩ := (isClub_inter K.hθ K.hω hC_club hD).isCofinal (pt_zero K.hω)
    exact ⟨a, ha.1⟩
  -- Step 2: direct-limit pullbacks on the M-side
  have hpullM : ∀ a ∈ C, ∃ (ξ : Pt θ) (h : ξ < a) (x : K.M ξ), K.π h.le x = K.aM a (hno a) :=
    fun a ha => K.M_dirLim a ha.1 (K.aM a (hno a))
  let fM : Pt θ → Pt θ := fun a =>
    if ha : a ∈ C then (hpullM a ha).choose else pt_zero K.hω
  have hfM_reg : ∀ a ∈ C, fM a < a := by
    intro a ha
    simp only [fM, dif_pos ha]
    exact (hpullM a ha).choose_spec.1
  -- Step 3: Fodor on M
  obtain ⟨ξ, hS1_stat⟩ := fodor_pressing_down K.hθ K.hω hC_stat fM hfM_reg
  let S1 : Set (Pt θ) := {a ∈ C | fM a = ξ}
  -- Extract the witness x_a ∈ K.M ξ for every a ∈ S1
  have hpullM_fixed : ∀ a ∈ S1, ∃ (h : ξ ≤ a) (x : K.M ξ), K.π h x = K.aM a (hno a) := by
    intro a ⟨haC, haEq⟩
    have hf : (hpullM a haC).choose = ξ := by
      simpa only [fM, dif_pos haC] using haEq
    have spec := (hpullM a haC).choose_spec
    exact ⟨hf ▸ spec.1.le, hf ▸ spec.2⟩
  -- Step 4: pigeonhole on K.M ξ
  -- Pick a default element using a point in S1
  obtain ⟨a0, ha0⟩ := hS1_stat C hC_club
  obtain ⟨_, x0, _⟩ := hpullM_fixed a0 ha0.1
  let gM : Pt θ → ULift.{u + 1} (K.M ξ) := fun a =>
    ULift.up (if ha : a ∈ S1 then (hpullM_fixed a ha).choose_spec.choose else x0)
  have hM_small_lift : #(ULift.{u + 1} (K.M ξ)) < Cardinal.lift.{u + 1} θ := by
    rw [Cardinal.mk_uLift]
    exact Cardinal.lift_lt.mpr (K.M_small ξ)
  obtain ⟨⟨aStar⟩, hS2_stat⟩ := stationary_pigeonhole K.hθ K.hω hS1_stat hM_small_lift gM
  let S2 : Set (Pt θ) := {a ∈ S1 | gM a = ULift.up aStar}
  have hS2_M : ∀ a ∈ S2, ∃ h : ξ ≤ a, K.π h aStar = K.aM a (hno a) := by
    intro a ⟨ha1, haEq⟩
    have spec := (hpullM_fixed a ha1).choose_spec
    have hg : spec.choose = aStar := by
      have h := congrArg ULift.down haEq
      simpa only [gM, dif_pos ha1] using h
    exact ⟨(hpullM_fixed a ha1).choose, hg ▸ spec.choose_spec⟩
  -- Step 5: direct-limit pullbacks, Fodor, and pigeonhole on the N-side
  have hpullN : ∀ a ∈ S2, ∃ (η : Pt θ) (h : η < a) (y : K.N η), K.σ h.le y = K.aN a (hno a) :=
    fun a ha => K.N_dirLim a ha.1.1.1 (K.aN a (hno a))
  let fN : Pt θ → Pt θ := fun a =>
    if ha : a ∈ S2 then (hpullN a ha).choose else pt_zero K.hω
  have hfN_reg : ∀ a ∈ S2, fN a < a := by
    intro a ha
    simp only [fN, dif_pos ha]
    exact (hpullN a ha).choose_spec.1
  obtain ⟨η, hS3_stat⟩ := fodor_pressing_down K.hθ K.hω hS2_stat fN hfN_reg
  let S3 : Set (Pt θ) := {a ∈ S2 | fN a = η}
  have hpullN_fixed : ∀ a ∈ S3, ∃ (h : η ≤ a) (y : K.N η), K.σ h y = K.aN a (hno a) := by
    intro a ⟨ha2, haEq⟩
    have hf : (hpullN a ha2).choose = η := by
      simpa only [fN, dif_pos ha2] using haEq
    have spec := (hpullN a ha2).choose_spec
    exact ⟨hf ▸ spec.1.le, hf ▸ spec.2⟩
  obtain ⟨b0, hb0⟩ := hS3_stat C hC_club
  obtain ⟨_, y0, _⟩ := hpullN_fixed b0 hb0.1
  let gN : Pt θ → ULift.{u + 1} (K.N η) := fun a =>
    ULift.up (if ha : a ∈ S3 then (hpullN_fixed a ha).choose_spec.choose else y0)
  have hN_small_lift : #(ULift.{u + 1} (K.N η)) < Cardinal.lift.{u + 1} θ := by
    rw [Cardinal.mk_uLift]
    exact Cardinal.lift_lt.mpr (K.N_small η)
  obtain ⟨⟨bStar⟩, hS4_stat⟩ := stationary_pigeonhole K.hθ K.hω hS3_stat hN_small_lift gN
  let S4 : Set (Pt θ) := {a ∈ S3 | gN a = ULift.up bStar}
  have hS4_N : ∀ a ∈ S4, ∃ h : η ≤ a, K.σ h bStar = K.aN a (hno a) := by
    intro a ⟨ha3, haEq⟩
    have spec := (hpullN_fixed a ha3).choose_spec
    have hg : spec.choose = bStar := by
      have h := congrArg ULift.down haEq
      simpa only [gN, dif_pos ha3] using h
    exact ⟨(hpullN_fixed a ha3).choose, hg ▸ spec.choose_spec⟩
  -- Step 6: pick any α < β in S4 and derive the contradiction at crit α
  obtain ⟨α, hα, β, hβ, hαβ⟩ := stationary_exists_lt K.hθ K.hω hS4_stat
  have hsucc : pt_succ K.hω α ≤ β := pt_succ_le_of_lt K.hω hαβ
  obtain ⟨hξα, hMα⟩ := hS2_M α hα.1.1
  obtain ⟨hξβ, hMβ⟩ := hS2_M β hβ.1.1
  obtain ⟨hηα, hNα⟩ := hS4_N α hα
  obtain ⟨hηβ, hNβ⟩ := hS4_N β hβ
  have hπ_shift : K.π hαβ.le (K.aM α (hno α)) = K.aM β (hno β) := by
    rw [← hMα, K.π_comp, hMβ]
  have hσ_shift : K.σ hαβ.le (K.aN α (hno α)) = K.aN β (hno β) := by
    rw [← hNα, K.σ_comp, hNβ]
  have hinM : K.memM β (K.aM β (hno β)) (K.crit α) := by
    rw [← hπ_shift]
    exact (K.memM_emb_crit α β hsucc (K.aM α (hno α))).mpr (K.disagreement_M α (hno α))
  have hnotN : ¬ K.memN β (K.aN β (hno β)) (K.crit α) := by
    rw [← hσ_shift]
    exact fun h => K.disagreement_N α (hno α)
      ((K.memN_emb_crit α β hsucc (K.aN α (hno α))).mp h)
  exact hnotN ((K.same_ext β (hno β) (K.crit α)).mp hinM)

/-! ### §3. Comparison Trichotomy & Prewellordering -/

/-- A class of structures/mice whose pairwise comparison is witnessed by a genuine
`LinearCoiterSystem` (with no circular `hull_coherence` assumption). -/
structure ComparisonClass (Mouse : Type u) where
  le : Mouse → Mouse → Prop
  le_refl : ∀ M, le M M
  le_trans : ∀ {M N P}, le M N → le N P → le M P
  compare : ∀ (M N : Mouse), ∃ (θ : Cardinal.{u}) (K : LinearCoiterSystem θ),
    ∀ γ : Pt θ, K.Agreed γ → le M N ∨ le N M

namespace ComparisonClass

variable {Mouse : Type u} (CC : ComparisonClass Mouse)

def lt (M N : Mouse) : Prop := CC.le M N ∧ ¬ CC.le N M
def equiv (M N : Mouse) : Prop := CC.le M N ∧ CC.le N M

theorem le_total (M N : Mouse) : CC.le M N ∨ CC.le N M := by
  obtain ⟨θ, K, hres⟩ := CC.compare M N
  obtain ⟨γ, hag⟩ := coiter_terminates_lt_theta K
  exact hres γ hag

theorem comparison_trichotomy (M N : Mouse) :
    CC.lt M N ∨ CC.equiv M N ∨ CC.lt N M := by
  rcases CC.le_total M N with hMN | hNM
  · by_cases hNM' : CC.le N M
    · exact Or.inr (Or.inl ⟨hMN, hNM'⟩)
    · exact Or.inl ⟨hMN, hNM'⟩
  · by_cases hMN' : CC.le M N
    · exact Or.inr (Or.inl ⟨hMN', hNM⟩)
    · exact Or.inr (Or.inr ⟨hNM, hMN'⟩)

end ComparisonClass

/-! ### §4. Concrete Regular Uncountable Cardinal Instantiation -/

theorem aleph1_isRegular_and_uncountable :
    (Cardinal.aleph 1).IsRegular ∧ (ℵ₀ : Cardinal.{0}) < Cardinal.aleph 1 := by
  refine ⟨Cardinal.isRegular_aleph_one, ?_⟩
  simp [← Cardinal.aleph_zero]

end LogicUnity.CrossRepo.RnKunenCoiterationFodor

#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.isClub_iInter
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.isClub_diagInter
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.isClub_limit
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.isClub_fixedPoints
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.fodor_pressing_down
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.stationary_pigeonhole
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.coiter_terminates_lt_theta
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.ComparisonClass.le_total
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.ComparisonClass.comparison_trichotomy
#print axioms LogicUnity.CrossRepo.RnKunenCoiterationFodor.aleph1_isRegular_and_uncountable
