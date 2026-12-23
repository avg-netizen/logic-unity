import LogicUnity.CrossRepo.RoadCrossRootMainMeasRank
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCanon
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# How many measures lie below a normal measure, and names from `W` alone

`Ω` is a well-order that carries a normal measure.

* `two_pow_segment_lt`: `2 ^ #(points below x) < #Ω`.
* `card_measures_lt`: fewer than `#Ω` normal measures on the points below `x`.
* `card_names_le`, `card_pred_le`: at most `2 ^ #Ω` names, so at most `2 ^ #Ω` measures below `U`.
* `rank_lt`: `o U` is below the successor of `2 ^ #Ω`.
* `no_absolute_name`: in a directed set of more than `2 ^ #Ω` normal measures, some `W` has no name that is right
  for all measures above `W`. `no_absolute_name_linear`: the same if Mitchell's order is linear.
* `common_name_card`: for at most `#Ω` measures above `W` there is such a name.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellRankTransfinite (o o_lt_of_mitchellLT)
open Cardinal

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-- A segment has fewer subsets than there are points. -/
theorem two_pow_segment_lt (U : NormalMeasure Ω) (x : Ω) : (2 : Cardinal.{u}) ^ #(Set.Iio x) < #Ω := by
  by_contra no
  rw [not_lt, ← mk_set] at no
  obtain ⟨i⟩ := no
  let B : Set (Set.Iio x) := {a | {y | a ∈ i y} ∈ U.U}
  have big : {y | i y = B} ∈ U.U := by
    refine Filter.mem_of_superset (Filter.inter_mem (U.tail x)
      (U.diag (fun a => {y | ∀ h : a < x, (⟨a, h⟩ ∈ i y ↔ ⟨a, h⟩ ∈ B)}) fun a => ?_)) ?_
    · by_cases h : a < x
      · exact Filter.mem_of_superset (ae_iff_limit U fun y => (⟨a, h⟩ : Set.Iio x) ∈ i y)
          fun y hy _ => hy
      · exact Filter.mem_of_superset Filter.univ_mem fun y _ h' => absurd h' h
    · rintro y ⟨xy, hy⟩
      ext a
      exact hy a.1 (a.2.trans xy) a.2
  obtain ⟨y, hy, _⟩ := U.above big x
  obtain ⟨z, hz, yz⟩ := U.above big y
  exact yz.ne (i.injective (hy.trans hz.symm))

theorem infinite_of_measure (U : NormalMeasure Ω) : ℵ₀ ≤ #Ω := by
  haveI := TriplesMeasureSeeds.nonempty_of_normalMeasure U
  haveI : NoMaxOrder Ω := ⟨fun a => by
    obtain ⟨b, _, h⟩ := U.above Filter.univ_mem a
    exact ⟨b, h⟩⟩
  exact Cardinal.aleph0_le_mk Ω

section WellOrder

variable [WellFoundedLT Ω]

/-- Some segment is as large as the set of subsets of the segment below `x`. -/
theorem exists_segment (U : NormalMeasure Ω) (x : Ω) :
    ∃ y : Ω, (2 : Cardinal.{u}) ^ #(Set.Iio x) ≤ #(Set.Iio y) := by
  by_contra no
  push Not at no
  refine (two_pow_segment_lt U x).not_ge ?_
  have : Ordinal.type (α := Ω) (· < ·) ≤ ((2 : Cardinal.{u}) ^ #(Set.Iio x)).ord := by
    refine le_of_forall_lt fun γ hγ => ?_
    obtain ⟨y, rfl⟩ := Ordinal.typein_surj (α := Ω) (· < ·) hγ
    rw [Cardinal.lt_ord, Ordinal.card_typein]
    exact no y
  have c := Ordinal.card_le_card this
  rwa [Ordinal.card_type, Cardinal.card_ord] at c

/-- There are fewer normal measures on a segment than points. -/
theorem card_measures_lt (U : NormalMeasure Ω) (x : Ω) : #(NormalMeasure (Set.Iio x)) < #Ω := by
  obtain ⟨y, hy⟩ := exists_segment U x
  have inj : Function.Injective fun N : NormalMeasure (Set.Iio x) => {B | B ∈ N.U} :=
    fun M N h => measure_ext fun A => Set.ext_iff.mp h A
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_set, mk_set]
  exact (power_le_power_left two_ne_zero hy).trans_lt (two_pow_segment_lt U y)

/-- There are at most `2 ^ #Ω` names. -/
theorem card_names_le (U : NormalMeasure Ω) : #(DepMeasureName Ω) ≤ 2 ^ #Ω := by
  classical
  have inf := infinite_of_measure U
  let f : DepMeasureName Ω → ∀ x : Ω, Option (NormalMeasure (Set.Iio x)) := fun w x =>
    if h : x ∈ w.dom then some (w.localM x h) else none
  have inj : Function.Injective f := by
    rintro ⟨d, m⟩ ⟨e, n⟩ h
    have hd : d = e := by
      ext x
      have := congrFun h x
      by_cases a : x ∈ d <;> by_cases b : x ∈ e <;> simp_all [f]
    subst hd
    have hm : m = n := by
      funext x hx
      have := congrFun h x
      simpa [f, hx] using this
    rw [hm]
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_pi]
  refine (prod_le_prod _ (fun _ => #Ω) fun x => ?_).trans ?_
  · rw [mk_option]
    exact add_le_of_le inf (card_measures_lt U x).le (one_le_aleph0.trans inf)
  · rw [prod_const, lift_id]
    exact (power_self_eq inf).le

/-- **At most `2 ^ #Ω` measures lie below `U`.** -/
theorem card_pred_le (U : NormalMeasure Ω) : #(Pred U) ≤ 2 ^ #Ω :=
  ((mk_le_of_surjective (value_surjective U)).trans (mk_subtype_le _)).trans (card_names_le U)

/-- The rank of `U` has at most `2 ^ #Ω` elements. -/
theorem card_rank_le (U : NormalMeasure Ω) : (o U).card ≤ 2 ^ #Ω := by
  have h : Function.Surjective fun W : Pred U =>
      (⟨o W.1, o_lt_of_mitchellLT W.2⟩ : Set.Iio (o U)) := by
    rintro ⟨β, hβ⟩
    obtain ⟨W, hW, e⟩ := exists_rank_eq U β hβ
    exact ⟨⟨W, hW⟩, Subtype.ext e⟩
  have c := mk_le_of_surjective (α := ULift.{u + 1} (Pred U)) (h.comp ULift.down_surjective)
  rw [mk_uLift, Cardinal.mk_Iio_ordinal, lift_le] at c
  exact c.trans (card_pred_le U)

theorem rank_lt (U : NormalMeasure Ω) : o U < (Order.succ ((2 : Cardinal.{u}) ^ #Ω)).ord :=
  Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr (card_rank_le U))

/-! ### Names from `W` alone -/

/-- A name that represents `W` over every measure above `W`. -/
def Absolute (W : NormalMeasure Ω) (w : DepMeasureName Ω) : Prop :=
  ∀ U, MitchellLT W U → RepresentedBy W U w

omit [WellFoundedLT Ω] in
/-- An absolute name of two measures with a common upper bound decides them. -/
theorem absolute_unique {W₁ W₂ U : NormalMeasure Ω} {w : DepMeasureName Ω}
    (h₁ : MitchellLT W₁ U) (h₂ : MitchellLT W₂ U) (a₁ : Absolute W₁ w) (a₂ : Absolute W₂ w) :
    W₁ = W₂ :=
  measure_ext fun A => ((a₁ U h₁).2 A).trans ((a₂ U h₂).2 A).symm

/-- **There is no canonical name from `W` alone in general.** Let `S` be a set of more than `2 ^ #Ω`
normal measures, any two of which lie below a common measure. Then some `W` in `S` has no name that
represents it over all measures above it. -/
theorem no_absolute_name (S : Set (NormalMeasure Ω))
    (dir : ∀ W₁ ∈ S, ∀ W₂ ∈ S, ∃ U, MitchellLT W₁ U ∧ MitchellLT W₂ U)
    (big : 2 ^ #Ω < #S) : ∃ W ∈ S, ∀ w, ¬ Absolute W w := by
  by_contra no
  push Not at no
  choose f hf using no
  have inj : Function.Injective fun W : S => f W.1 W.2 := by
    intro W₁ W₂ h
    obtain ⟨U, h₁, h₂⟩ := dir _ W₁.2 _ W₂.2
    refine Subtype.ext (absolute_unique h₁ h₂ (hf _ W₁.2) ?_)
    rw [show f W₁.1 W₁.2 = f W₂.1 W₂.2 from h]
    exact hf _ W₂.2
  obtain ⟨W⟩ : Nonempty S := mk_ne_zero_iff.mp (bot_le.trans_lt big).ne'
  exact big.not_ge ((mk_le_of_injective inj).trans (card_names_le W.1))

/-- The case of a linear Mitchell order with more than `2 ^ #Ω` measures. -/
theorem no_absolute_name_linear
    (lin : ∀ W₁ W₂ : NormalMeasure Ω, MitchellLT W₁ W₂ ∨ W₁ = W₂ ∨ MitchellLT W₂ W₁)
    (big : 2 ^ #Ω < #(NormalMeasure Ω)) :
    ∃ W : NormalMeasure Ω, (∃ U, MitchellLT W U) ∧ ∀ w, ¬ Absolute W w := by
  have up : ∀ W : NormalMeasure Ω, ∃ U, MitchellLT W U := by
    intro W
    by_contra top
    push Not at top
    have all : ∀ V : NormalMeasure Ω, V ∈ insert W {V | MitchellLT V W} := fun V => by
      rcases lin V W with h | h | h
      exacts [Or.inr h, Or.inl h, absurd h (top V)]
    have inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #Ω :=
      (infinite_of_measure W).trans (cantor _).le
    refine big.not_ge ?_
    rw [← mk_univ, ← Set.eq_univ_of_forall all]
    exact (mk_insert_le).trans (add_le_of_le inf (card_pred_le W) (one_le_aleph0.trans inf))
  obtain ⟨W, _, h⟩ := no_absolute_name (Ω := Ω) Set.univ (fun W₁ _ W₂ _ => by
    rcases lin W₁ W₂ with h | h | h
    · obtain ⟨U, hU⟩ := up W₂
      exact ⟨U, mitchellLT_trans h hU, hU⟩
    · obtain ⟨U, hU⟩ := up W₂
      exact ⟨U, h ▸ hU, hU⟩
    · obtain ⟨U, hU⟩ := up W₁
      exact ⟨U, hU, mitchellLT_trans h hU⟩) (by rwa [mk_univ])
  exact ⟨W, up W, h⟩

omit [WellFoundedLT Ω] in
/-- **For at most `#Ω` measures above `W` there is one name.** -/
theorem common_name_card {W : NormalMeasure Ω} (S : Set (NormalMeasure Ω)) (small : #S ≤ #Ω)
    (h : ∀ U ∈ S, MitchellLT W U) : ∃ w : DepMeasureName Ω, ∀ U ∈ S, RepresentedBy W U w := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨U₀, h₀⟩
  · exact ⟨⟨∅, fun _ k => absurd k (Set.notMem_empty _)⟩, fun _ k => absurd k (Set.notMem_empty _)⟩
  · haveI : Nonempty S := ⟨⟨U₀, h₀⟩⟩
    obtain ⟨i⟩ := small
    have sur := Function.invFun_surjective i.injective
    obtain ⟨w, hw⟩ := common_name_of (fun a => (Function.invFun i a).1) fun a =>
      h _ (Function.invFun i a).2
    refine ⟨w, fun U hU => ?_⟩
    obtain ⟨a, ha⟩ := sur ⟨U, hU⟩
    have := hw a
    rwa [ha] at this

end WellOrder

end LogicUnity.CrossRepo.MainMeas
