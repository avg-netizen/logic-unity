import LogicUnity.CrossRepo.MeasuredPoints
import LogicUnity.CrossRepo.MeasureDependentMitchell

/-! The Mitchell order is strictly monotone in the length of the ultrapower.

`Ult1 M`: the ultrapower of `Ω` by one normal measure `M` (the iteration along a one-point
index set).

`mitchell_embed`: if `W ◁ U` (`MitchellLT W U`), there is a strictly increasing map from
`Ult1 W` into `Ult1 U` whose values all lie below one element.  `mitchell_length`: so the
order type of `Ult1 W` is strictly smaller than the order type of `Ult1 U`.

By A-R1560 no first-order formula over order and facts distinguishes `W` from `U`.  The length
of the ultrapower does.

Proof.  `W` is represented by measures `W_x` on the orders below `x`, for `U`-almost every `x`.
The ultrapower of the order below `x` by `W_x` embeds into `Ω` with a bound (`small_ult`,
from `MeasuredChain.chain_iso`).  Send the class of `f` modulo `W` to the class modulo `U` of
`x ↦` the image of the class of `f` restricted below `x` modulo `W_x`. -/

namespace LogicUnity.CrossRepo.MitchellLength

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MixedIter LogicUnity.CrossRepo.MeasuredChain
open LogicUnity.CrossRepo.MeasureDependentMitchell

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The ultrapower by one normal measure. -/
abbrev Ult1 (M : NormalMeasure Ω) : Type u := Ult (fun _ : PUnit.{u + 1} => M)

/-- Sets of one-coordinate sample points are large exactly when their values are. -/
theorem ae_one_iff (M : NormalMeasure Ω) (T : Set (PUnit.{u + 1} → Ω)) :
    AE (fun _ : PUnit.{u + 1} => M) T ↔ {x | (fun _ => x) ∈ T} ∈ M.U := by
  have hS : Sup ({PUnit.unit} : Finset PUnit.{u + 1}) T := by
    intro s s' a hs
    have e : s = s' := funext fun i => a i (by simp)
    rw [← e]
    exact hs
  have el : srt ({PUnit.unit} : Finset PUnit.{u + 1}) = [PUnit.unit] :=
    (srt_unique (List.pairwise_singleton _ _) (by simp)).symm
  have upd : ∀ (b : PUnit.{u + 1} → Ω) (x : Ω), Function.update b PUnit.unit x = fun _ => x :=
    fun b x => funext fun i => by simp
  constructor
  · intro h
    obtain ⟨d⟩ := TriplesMeasureSeeds.nonempty_of_normalMeasure M
    have q := h.at hS (fun _ => d)
    rw [el] at q
    refine Filter.mem_of_superset q fun x hx => ?_
    have hx' : Function.update (fun _ : PUnit.{u + 1} => d) PUnit.unit x ∈ T := hx
    rw [upd] at hx'
    exact hx'
  · intro h
    refine ae_of_sup hS fun b => ?_
    rw [el]
    refine Filter.mem_of_superset h fun x hx => ?_
    change Function.update b PUnit.unit x ∈ T
    rw [upd]
    exact hx

/-- The class of a function. -/
def cls (M : NormalMeasure Ω) (φ : Ω → Ω) : Ult1 M :=
  mk _ ⟨fun s => φ (s PUnit.unit), {PUnit.unit}, fun s s' a => by
    rw [a _ (Finset.mem_singleton_self _)]⟩

theorem cls_lt (M : NormalMeasure Ω) {φ ψ : Ω → Ω} :
    cls M φ < cls M ψ ↔ {x | φ x < ψ x} ∈ M.U :=
  (mk_lt _).trans (ae_one_iff M _)

/-- A function representing an element. -/
noncomputable def fn (M : NormalMeasure Ω) (p : Ult1 M) : Ω → Ω :=
  fun x => val _ p (fun _ => x)

theorem lt_iff_fn (M : NormalMeasure Ω) {p q : Ult1 M} :
    p < q ↔ {x | fn M p x < fn M q x} ∈ M.U :=
  (lt_iff_ae _ p q).trans (ae_one_iff M _)

/-- The closure points of a function have measure one. -/
theorem closure_mem (U : NormalMeasure Ω) (φ : Ω → Ω) : {x | ∀ y < x, φ y < x} ∈ U.U :=
  U.diag (fun y => Set.Ioi (φ y)) fun y => U.tail _

/-- **The ultrapower of a proper initial segment by a measure on it embeds into the measured
order, with a bound.** -/
theorem small_ult (U : NormalMeasure Ω) {x : Ω} (N : NormalMeasure (Set.Iio x)) :
    ∃ (e : Ult1 N → Ω) (t : Ω), StrictMono e ∧ ∀ q, e q < t := by
  have hι : StrictMono (Subtype.val : Set.Iio x → Ω) := fun _ _ l => l
  have rng : ∀ y, y ∈ Set.range (Subtype.val : Set.Iio x → Ω) ↔ y < x := fun y =>
    ⟨by rintro ⟨z, rfl⟩; exact z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  obtain ⟨h, -⟩ := chain_iso U (fun _ : Ω => N) hι rng
  obtain ⟨i0⟩ := TriplesMeasureSeeds.nonempty_of_normalMeasure U
  obtain ⟨j, -, hj⟩ := U.above Filter.univ_mem i0
  have hσ : StrictMono (fun _ : PUnit.{u + 1} => i0) := fun a b l => absurd l (by
    cases a
    cases b
    exact lt_irrefl _)
  let em := emb (fun _ : PUnit.{u + 1} => N) (fun _ : Ω => N) hσ (fun _ => rfl)
  refine ⟨fun q => h (em q), h (seed _ j),
    h.strictMono.comp (emb_strictMono _ _ hσ (fun _ => rfl)), fun q => h.strictMono ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, q = mk _ g := ⟨out _ q, (mk_out _ q).symm⟩
  change emb (fun _ : PUnit.{u + 1} => N) (fun _ : Ω => N) hσ (fun _ => rfl) (mk _ g) < seed _ j
  rw [emb_mk]
  refine lt_seed_of_sup _ fun k hk => ?_
  obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hk
  exact hj

/-- A function cut down to the points below `x`. -/
noncomputable def res (φ : Ω → Ω) (x : Ω) : Set.Iio x → Set.Iio x := by
  classical
  exact fun y => if h : φ y.1 < x then ⟨φ y.1, h⟩ else y

theorem res_lt {φ ψ : Ω → Ω} {x : Ω} (cφ : ∀ y < x, φ y < x) (cψ : ∀ y < x, ψ y < x)
    {y : Set.Iio x} (l : φ y.1 < ψ y.1) : res φ x y < res ψ x y := by
  unfold res
  rw [dif_pos (cφ y.1 y.2), dif_pos (cψ y.1 y.2)]
  exact l

/-- **A Mitchell-smaller measure has a strictly shorter ultrapower**: a strictly increasing map
with a bound. -/
theorem mitchell_embed {W U : NormalMeasure Ω} (lt : MitchellLT W U) :
    ∃ (Φ : Ult1 W → Ult1 U) (θ : Ult1 U), StrictMono Φ ∧ ∀ p, Φ p < θ := by
  classical
  obtain ⟨w, hdom, hrep⟩ := lt
  choose e t he ht using fun (x : Ω) (hx : x ∈ w.dom) => small_ult U (w.localM x hx)
  let φ : Ult1 W → Ω → Ω := fun p x =>
    if hx : x ∈ w.dom then e x hx (cls (w.localM x hx) (res (fn W p) x)) else x
  let τ : Ω → Ω := fun x => if hx : x ∈ w.dom then t x hx else x
  refine ⟨fun p => cls U (φ p), cls U τ, fun p q pq => ?_, fun p => ?_⟩
  · refine (cls_lt U).mpr ?_
    have hY : pullback w {y | fn W p y < fn W q y} ∈ U.U := (hrep _).mp ((lt_iff_fn W).mp pq)
    refine Filter.mem_of_superset
      (U.U.inter_mem hY (U.U.inter_mem (closure_mem U (fn W p)) (closure_mem U (fn W q)))) ?_
    rintro x ⟨⟨hx, hr⟩, cp, cq⟩
    change φ p x < φ q x
    simp only [φ, dif_pos hx]
    refine he x hx ((cls_lt (w.localM x hx)).mpr (Filter.mem_of_superset hr fun y hy => ?_))
    exact res_lt cp cq hy
  · refine (cls_lt U).mpr (Filter.mem_of_superset hdom fun x hx => ?_)
    change φ p x < τ x
    simp only [φ, τ, dif_pos hx]
    exact ht x hx _

/-- **The Mitchell order is strictly monotone in the length of the ultrapower.** -/
theorem mitchell_length {W U : NormalMeasure Ω} (lt : MitchellLT W U) :
    Ordinal.type (α := Ult1 W) (· < ·) < Ordinal.type (α := Ult1 U) (· < ·) := by
  obtain ⟨Φ, θ, mono, bound⟩ := mitchell_embed lt
  have f : ((· < ·) : Ult1 W → Ult1 W → Prop) ↪r Subrel (· < ·) (· < θ) :=
    ⟨⟨fun p => ⟨Φ p, bound p⟩, fun p q e => mono.injective (congrArg Subtype.val e)⟩,
      fun {p q} => mono.lt_iff_lt⟩
  have le : Ordinal.type (α := Ult1 W) (· < ·) ≤
      Ordinal.typein (α := Ult1 U) (· < ·) θ := by
    rw [← Ordinal.type_subrel]
    exact RelEmbedding.ordinal_type_le f
  exact le.trans_lt (Ordinal.typein_lt_type (α := Ult1 U) (· < ·) θ)

/-- Two measures with `W ◁ U` are told apart by the lengths of their ultrapowers, although
they contain the same definable sets (`MeasuresAgree.definable_mem`). -/
theorem mitchell_length_ne {W U : NormalMeasure Ω} (lt : MitchellLT W U) :
    Ordinal.type (α := Ult1 W) (· < ·) ≠ Ordinal.type (α := Ult1 U) (· < ·) :=
  ne_of_lt (mitchell_length lt)

end LogicUnity.CrossRepo.MitchellLength

#print axioms LogicUnity.CrossRepo.MitchellLength.small_ult
#print axioms LogicUnity.CrossRepo.MitchellLength.mitchell_embed
#print axioms LogicUnity.CrossRepo.MitchellLength.mitchell_length
