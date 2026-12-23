import LogicUnity.CrossRepo.RoadCrossRootMainMeasTwoRank

/-!
# Measures with one name that is right over all measures above them

`Absolute W w`: the name `w` represents `W` over every `U` with `W ◁ U`. `Ω` is a well-order.

* `absolute_iff_compatible`: such a name exists iff names over the measures above `W` can be chosen that agree
  wherever two of them are defined.
* `absolute_rank`: necessary: one function gives the rank of `W` over all measures above it (`AbsRank`).
* `absolute_of_set`: sufficient: `AbsRank`, and a set in `W` that no other measure of the same rank contains.
* `absolute_iff_rank`: if `W` is the only measure of its rank, the necessary condition is exact.
* `absolute_of_few`: rank at most the successor cardinal of `#Ω`, and at most `#Ω` measures of this rank.
* `no_absolute_of_rank`: more than `2 ^ #Ω` measures of rank `α`, any two below a common one: one of them has none.
* `absolute_linear`, `no_absolute_high`: a linear Mitchell order.
-/

namespace LogicUnity.CrossRepo.MainMeas

open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
open LogicUnity.CrossRepo.MitchellRankTransfinite (o o_lt_of_mitchellLT)
open Cardinal

set_option autoImplicit false

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-- **Compatible names.** One name for all measures above `W` exists iff names can be chosen, one for each
measure above `W`, such that any two agree at every point where both are defined. -/
theorem absolute_iff_compatible (W : NormalMeasure Ω) :
    (∃ w, Absolute W w) ↔ ∃ n : ∀ U, MitchellLT W U → DepMeasureName Ω,
      (∀ U h, RepresentedBy W U (n U h)) ∧
      ∀ U h V k x (a : x ∈ (n U h).dom) (b : x ∈ (n V k).dom),
        (n U h).localM x a = (n V k).localM x b := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨fun _ _ => w, hw, fun _ _ _ _ _ _ _ => rfl⟩
  · rintro ⟨n, rep, eq⟩
    let w : DepMeasureName Ω := ⟨{x | ∃ U h, x ∈ (n U h).dom},
      fun x hx => (n hx.choose hx.choose_spec.choose).localM x hx.choose_spec.choose_spec⟩
    refine ⟨w, fun U h => (represented_agree (rep U h)).mpr
      (Filter.mem_of_superset (rep U h).1 fun x hx => ⟨hx, ⟨U, h, hx⟩, ?_⟩)⟩
    exact eq _ _ _ _ x _ _

/-- **A property of measures on the segments that picks out `W`** below every measure above `W` gives a
name for all of them. -/
theorem absolute_of_property {W : NormalMeasure Ω} (P : ∀ x : Ω, NormalMeasure (Set.Iio x) → Prop)
    (has : ∀ U (n : Name U), (value U n).1 = W → {x | ∃ h : x ∈ n.1.dom, P x (n.1.localM x h)} ∈ U.U)
    (only : ∀ U (n : Name U), MitchellLT W U → (∀ x h, P x (n.1.localM x h)) → (value U n).1 = W) :
    ∃ w, Absolute W w := by
  let w : DepMeasureName Ω := ⟨{x | ∃ N, P x N}, fun _ h => h.choose⟩
  refine ⟨w, fun U h => ?_⟩
  obtain ⟨n, hn⟩ := value_surjective U ⟨W, h⟩
  have large : w.dom ∈ U.U := Filter.mem_of_superset (has U n (congrArg Subtype.val hn))
    fun x ⟨_, p⟩ => ⟨_, p⟩
  have e := only U ⟨w, large⟩ h fun _ k => k.choose_spec
  exact e ▸ value_represented U ⟨w, large⟩

/-- A measure outside a family of at most `#Ω` measures has a set that is in none of them. -/
theorem exists_set_apart (W : NormalMeasure Ω) (S : Set (NormalMeasure Ω)) (small : #S ≤ #Ω)
    (h : W ∉ S) : ∃ A ∈ W.U, ∀ V ∈ S, A ∉ V.U := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨V₀, h₀⟩
  · exact ⟨Set.univ, Filter.univ_mem, fun _ k => absurd k (Set.notMem_empty _)⟩
  · haveI : Nonempty S := ⟨⟨V₀, h₀⟩⟩
    obtain ⟨i⟩ := small
    have sur := Function.invFun_surjective i.injective
    choose A hA using fun a : Ω => exists_sep
      (show W ≠ (Function.invFun i a).1 from fun e => h (e ▸ (Function.invFun i a).2))
    refine ⟨_, W.diag A fun a => (hA a).1, fun V hV m => ?_⟩
    obtain ⟨a, ha⟩ := sur ⟨V, hV⟩
    have n := (hA a).2
    rw [ha] at n
    exact n (Filter.mem_of_superset (Filter.inter_mem m (V.tail a)) fun x hx => hx.1 a hx.2)

section Rank

variable [WellFoundedLT Ω]

/-- `f` gives the rank of `W` over every measure above `W`. -/
def AbsRank (W : NormalMeasure Ω) (f : Ω → Ordinal.{u}) : Prop :=
  ∀ U (n : Name U), (value U n).1 = W → {x | ∃ h : x ∈ n.1.dom, o (n.1.localM x h) = f x} ∈ U.U

/-- **Necessary**: the ranks of an absolute name. -/
theorem absolute_rank {W : NormalMeasure Ω} {w : DepMeasureName Ω} (h : Absolute W w) :
    AbsRank W (rankFn w) := by
  intro U n e
  have rn : RepresentedBy W U n.1 := e ▸ value_represented U n
  have lt : MitchellLT W U := ⟨_, rn⟩
  refine Filter.mem_of_superset ((represented_agree rn).mp (h U lt)) ?_
  rintro x ⟨a, b, q⟩
  exact ⟨a, by rw [rankFn_of_mem b, q]⟩

/-- Every measure of rank at most the successor cardinal of `#Ω` satisfies the necessary condition. -/
theorem exists_absRank {W : NormalMeasure Ω} (h : o W ≤ (Order.succ #Ω).ord) :
    ∃ f, AbsRank W f := by
  obtain ⟨f, hf⟩ := exists_canon_le h
  exact ⟨f, fun U n e => (hf.eq_iff U n).mp (congrArg o e)⟩

/-- **Sufficient**: one function for the rank, and a set in `W` that is in no other measure of the same
rank below a measure above `W`. -/
theorem absolute_of_set {W : NormalMeasure Ω} {f : Ω → Ordinal.{u}} (hf : AbsRank W f)
    {A : Set Ω} (hA : A ∈ W.U)
    (only : ∀ U V, MitchellLT W U → MitchellLT V U → A ∈ V.U → o V = o W → V = W) :
    ∃ w, Absolute W w := by
  refine absolute_of_property (fun x N => restrictTo A x ∈ N.U ∧ o N = f x) ?_ ?_
  · intro U n e
    have m : pullback n.1 A ∈ U.U := by
      rw [← e] at hA
      exact hA
    refine Filter.mem_of_superset (Filter.inter_mem m (hf U n e)) ?_
    rintro x ⟨⟨h, a⟩, ⟨_, b⟩⟩
    exact ⟨h, a, b⟩
  · intro U n lt hn
    obtain ⟨z, hz⟩ := value_surjective U ⟨W, lt⟩
    have hz' : (value U z).1 = W := congrArg Subtype.val hz
    have m : pullback n.1 A ∈ U.U :=
      Filter.mem_of_superset n.2 fun x hx => ⟨hx, (hn x hx).1⟩
    refine only U _ lt (value U n).2 m ?_
    rw [← hz']
    have same := Filter.inter_mem n.2 (hf U z hz')
    refine le_antisymm (rank_le_iff.mpr (Filter.mem_of_superset same ?_))
      (rank_le_iff.mpr (Filter.mem_of_superset same ?_))
    · rintro x ⟨a, b, e⟩
      exact ⟨a, b, ((hn x a).2.trans e.symm).le⟩
    · rintro x ⟨a, b, e⟩
      exact ⟨b, a, (e.trans (hn x a).2.symm).le⟩

/-- **The exact condition for a measure that is alone in its rank**, below every measure above it. -/
theorem absolute_iff_rank {W : NormalMeasure Ω}
    (only : ∀ U V, MitchellLT W U → MitchellLT V U → o V = o W → V = W) :
    (∃ w, Absolute W w) ↔ ∃ f, AbsRank W f :=
  ⟨fun ⟨_, h⟩ => ⟨_, absolute_rank h⟩, fun ⟨_, hf⟩ =>
    absolute_of_set hf Filter.univ_mem fun U V a b _ e => only U V a b e⟩

/-- **Few measures of a low rank.** If the rank of `W` is at most the successor cardinal of `#Ω` and at most
`#Ω` normal measures have this rank, then `W` has a name for all measures above it. -/
theorem absolute_of_few {W : NormalMeasure Ω} (low : o W ≤ (Order.succ #Ω).ord)
    (few : #{V : NormalMeasure Ω | o V = o W} ≤ #Ω) : ∃ w, Absolute W w := by
  obtain ⟨f, hf⟩ := exists_absRank low
  obtain ⟨A, hA, apart⟩ := exists_set_apart W {V | o V = o W ∧ V ≠ W}
    ((mk_le_mk_of_subset fun _ h => h.1).trans few) fun h => h.2 rfl
  refine absolute_of_set hf hA fun U V _ _ m e => ?_
  by_contra ne
  exact apart V ⟨e, ne⟩ m

/-- **Many measures of one rank.** Among more than `2 ^ #Ω` normal measures of rank `α`, any two of them
below a common measure, one has no name for all measures above it. -/
theorem no_absolute_of_rank (α : Ordinal.{u})
    (dir : ∀ W₁ W₂ : NormalMeasure Ω, o W₁ = α → o W₂ = α → ∃ U, MitchellLT W₁ U ∧ MitchellLT W₂ U)
    (big : 2 ^ #Ω < #{W : NormalMeasure Ω | o W = α}) :
    ∃ W : NormalMeasure Ω, o W = α ∧ ∀ w, ¬ Absolute W w :=
  no_absolute_name {W | o W = α} (fun W₁ h₁ W₂ h₂ => dir W₁ W₂ h₁ h₂) big

section Linear

variable (lin : ∀ W₁ W₂ : NormalMeasure Ω, MitchellLT W₁ W₂ ∨ W₁ = W₂ ∨ MitchellLT W₂ W₁)
include lin

theorem rank_injective {V W : NormalMeasure Ω} (e : o V = o W) : V = W := by
  rcases lin V W with h | h | h
  · exact absurd e (o_lt_of_mitchellLT h).ne
  · exact h
  · exact absurd e (o_lt_of_mitchellLT h).ne'

/-- In a linear Mitchell order: a name for all measures above `W` exists iff one function gives the rank
of `W` over all of them. -/
theorem absolute_iff_rank_linear (W : NormalMeasure Ω) :
    (∃ w, Absolute W w) ↔ ∃ f, AbsRank W f :=
  absolute_iff_rank fun _ _ _ _ e => rank_injective lin e

/-- In a linear Mitchell order every measure of rank at most the successor cardinal of `#Ω` has a name for
all measures above it. -/
theorem absolute_linear {W : NormalMeasure Ω} (low : o W ≤ (Order.succ #Ω).ord) :
    ∃ w, Absolute W w :=
  (absolute_iff_rank_linear lin W).mpr (exists_absRank low)

/-- In a linear order with more than `2 ^ #Ω` measures some measure has no such name, and its rank is above
the successor cardinal of `#Ω`; no function gives its rank over all measures above it. -/
theorem no_absolute_high (big : 2 ^ #Ω < #(NormalMeasure Ω)) :
    ∃ W : NormalMeasure Ω, (Order.succ #Ω).ord < o W ∧ (∀ w, ¬ Absolute W w) ∧
      ∀ f, ¬ AbsRank W f := by
  obtain ⟨W, _, h⟩ := no_absolute_name_linear lin big
  refine ⟨W, ?_, h, fun f hf => ?_⟩
  · by_contra n
    obtain ⟨w, hw⟩ := absolute_linear lin (not_lt.mp n)
    exact h w hw
  · obtain ⟨w, hw⟩ := (absolute_iff_rank_linear lin W).mpr ⟨f, hf⟩
    exact h w hw

end Linear

end Rank

end LogicUnity.CrossRepo.MainMeas
