import LogicUnity.CrossRepo.RoadCrossRootMainMeasTwoAbs

/-!
# One name for all measures above `W`: it reflects to the segments, and so it can fail

`Absolute W w`: the name `w` represents `W` over every normal measure above `W`.

* `Absolute.reflect`: then over each `U` above `W`, for almost all `x`, the part of `w` below `x` is such a name for the measure `w x` on the points below `x`.
* `no_absolute_of_segments`: so if the measures `w x` have no such name for almost all `x`, the measure of `w` below `U` has none.
* `no_absolute_below`: `α` is a rank with a function `f` for all normal measures (`Canon`), for example `α` at most the successor cardinal of `#Ω`. If for almost all `x` more
  than `2 ^ #(points below x)` normal measures below `x` have rank `f x`, any two below a common one, then some measure below `U` of rank `α` has no such name.
* `gap_fails`: the same if all measures of rank `α` lie below `U`; then there are at most `2 ^ #Ω` of them. `gap_fails_zero`: rank zero.
* `gap_fails_linear`: the same with linear orders on the segments.

No measure is shown to exist, and it is not shown that the hypotheses can hold together.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellRankTransfinite (o)
open Cardinal

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-- The composition of names represents. -/
theorem represented_comp {W V U : NormalMeasure Ω} {w v : DepMeasureName Ω} (h : RepresentedBy W V w) (k : RepresentedBy V U v) :
    RepresentedBy W U (compDepName w v) :=
  ⟨(k.2 _).mp h.1, fun A => by rw [pullback_compDepName, ← k.2, ← h.2]⟩

/-- **A name for all measures above `W` reflects**: over each `U` above `W`, for almost all `x`, its part below `x` is a name of `w x` for all normal measures
above `w x` on the points below `x`. -/
theorem Absolute.reflect {W U : NormalMeasure Ω} {w : DepMeasureName Ω} (h : Absolute W w) (lt : MitchellLT W U) :
    {x | ∃ k : x ∈ w.dom, Absolute (w.localM x k) (restrictDepName w x)} ∈ U.U := by
  by_contra no
  have bad : {x | ∃ N : NormalMeasure (Set.Iio x), ∃ k : x ∈ w.dom, MitchellLT (w.localM x k) N ∧
      ¬ RepresentedBy (w.localM x k) N (restrictDepName w x)} ∈ U.U := by
    refine Filter.mem_of_superset (Filter.inter_mem (h U lt).1 (Ultrafilter.compl_mem_iff_notMem.mpr no)) ?_
    rintro x ⟨k, n⟩
    have n : ¬ Absolute (w.localM x k) (restrictDepName w x) := fun a => n ⟨k, a⟩
    unfold Absolute at n
    push Not at n
    obtain ⟨N, a, b⟩ := n
    exact ⟨N, k, a, b⟩
  obtain ⟨n, hn⟩ := exists_name U (fun x N => ∃ k : x ∈ w.dom, MitchellLT (w.localM x k) N ∧ ¬ RepresentedBy (w.localM x k) N (restrictDepName w x)) bad
  have rn := value_represented U n
  have up : MitchellLT W (value U n).1 := (below_iff (h U lt) rn).mpr
    (Filter.mem_of_superset n.2 fun x hx => ⟨(hn x hx).choose, hx, (hn x hx).choose_spec.1⟩)
  have ag := (represented_agree (h U lt)).mp (represented_comp (h _ up) rn)
  obtain ⟨x, a, b, e⟩ := U.U.nonempty_of_mem ag
  obtain ⟨k, -, c⟩ := hn x b.1
  refine c ⟨b.2, fun A => ?_⟩
  have e : w.localM x k = decodeMeasure (n.1.localM x b.1) (restrictDepName w x) b.2 := e
  rw [e]
  exact Iff.rfl

/-- **Failure goes up**: if almost all measures `w x` on the segments have no name for all measures above them, the measure of `w` below `U` has none. -/
theorem no_absolute_of_segments {U : NormalMeasure Ω} (w : Name U)
    (h : {x | ∃ k : x ∈ w.1.dom, ∀ v, ¬ Absolute (w.1.localM x k) v} ∈ U.U) (v : DepMeasureName Ω) : ¬ Absolute (value U w).1 v := by
  intro a
  have ag := (represented_agree (value_represented U w)).mp (a U (value U w).2)
  obtain ⟨x, ⟨k, hx⟩, ⟨b, c, e⟩, ⟨d, r⟩⟩ := U.U.nonempty_of_mem (Filter.inter_mem h (Filter.inter_mem ag (a.reflect (value U w).2)))
  exact hx _ (e ▸ r)

section WellOrder
variable [WellFoundedLT Ω]

/-- More than `2 ^ #(points below x)` normal measures below `x` of rank `β`, any two below a common one. -/
def Crowded (x : Ω) (β : Ordinal.{u}) : Prop :=
  (2 : Cardinal.{u}) ^ #(Set.Iio x) < #{N : NormalMeasure (Set.Iio x) | o N = β} ∧
    ∀ N₁ N₂ : NormalMeasure (Set.Iio x), o N₁ = β → o N₂ = β → ∃ N, MitchellLT N₁ N ∧ MitchellLT N₂ N

/-- **Failure below one measure.** At most `2 ^ #Ω` normal measures lie below `U` (`card_pred_le`), and still one of rank `α` among them has no name for all measures above it. -/
theorem no_absolute_below {U : NormalMeasure Ω} {α : Ordinal.{u}} {f : Ω → Ordinal.{u}} (c : Canon α f) (many : {x | Crowded x (f x)} ∈ U.U) :
    ∃ W : NormalMeasure Ω, MitchellLT W U ∧ o W = α ∧ ∀ w, ¬ Absolute W w := by
  obtain ⟨n, hn⟩ := exists_name U (fun x N => o N = f x ∧ ∀ v, ¬ Absolute N v)
    (Filter.mem_of_superset many fun x hx => no_absolute_of_rank (f x) hx.2 hx.1)
  exact ⟨(value U n).1, (value U n).2, (c.eq_iff U n).mpr (Filter.mem_of_superset n.2 fun x hx => ⟨hx, (hn x hx).1⟩),
    no_absolute_of_segments n (Filter.mem_of_superset n.2 fun x hx => ⟨hx, (hn x hx).2⟩)⟩

/-- **Failure between the two bounds.** All measures of rank `α` lie below `U`. Then there are at most `2 ^ #Ω` of them, and if almost all segments are crowded one of them has no name for all
measures above it. -/
theorem gap_fails {U : NormalMeasure Ω} {α : Ordinal.{u}} {f : Ω → Ordinal.{u}} (c : Canon α f) (many : {x | Crowded x (f x)} ∈ U.U)
    (all : ∀ W : NormalMeasure Ω, o W = α → MitchellLT W U) :
    #{W : NormalMeasure Ω | o W = α} ≤ 2 ^ #Ω ∧ ∃ W : NormalMeasure Ω, o W = α ∧ (∃ V, MitchellLT W V) ∧ ∀ w, ¬ Absolute W w := by
  refine ⟨(mk_le_mk_of_subset all).trans (card_pred_le U), ?_⟩
  obtain ⟨W, a, b, d⟩ := no_absolute_below c many
  exact ⟨W, b, ⟨U, a⟩, d⟩

theorem canon_zero : Canon (Ω := Ω) 0 fun _ => 0 := fun _ w =>
  iff_of_true bot_le (Filter.mem_of_superset w.2 fun _ h => ⟨h, bot_le⟩)

/-- Rank zero. -/
theorem gap_fails_zero {U : NormalMeasure Ω} (many : {x : Ω | Crowded x 0} ∈ U.U) (all : ∀ W : NormalMeasure Ω, o W = 0 → MitchellLT W U) :
    #{W : NormalMeasure Ω | o W = 0} ≤ 2 ^ #Ω ∧ ∃ W : NormalMeasure Ω, o W = 0 ∧ (∃ V, MitchellLT W V) ∧ ∀ w, ¬ Absolute W w :=
  gap_fails canon_zero many all

/-- **Few measures of a rank are not enough either**, without a function for the rank. If almost all segments have a linear Mitchell order with more than `2 ^ #(points below x)` measures,
some measure below `U` has no name for all measures above it. -/
theorem gap_fails_linear {U : NormalMeasure Ω} (many : {x : Ω | (2 : Cardinal.{u}) ^ #(Set.Iio x) < #(NormalMeasure (Set.Iio x)) ∧
      ∀ N₁ N₂ : NormalMeasure (Set.Iio x), MitchellLT N₁ N₂ ∨ N₁ = N₂ ∨ MitchellLT N₂ N₁} ∈ U.U) :
    ∃ W : NormalMeasure Ω, MitchellLT W U ∧ ∀ w, ¬ Absolute W w := by
  obtain ⟨n, hn⟩ := exists_name U (fun x N => ∀ v, ¬ Absolute N v) (Filter.mem_of_superset many fun x hx => by
    obtain ⟨N, -, h⟩ := no_absolute_name_linear hx.2 hx.1
    exact ⟨N, h⟩)
  exact ⟨_, (value U n).2, no_absolute_of_segments n (Filter.mem_of_superset n.2 fun x hx => ⟨hx, hn x hx⟩)⟩

end WellOrder

end LogicUnity.CrossRepo.MainMeas
