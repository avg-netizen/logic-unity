import LogicUnity.CrossRepo.SigmaPlusDiagramNest

/-! # Stabilization of positive theories in D⁺, and what it does and does not give

Positive patterns. A `Pat K` is a finite configuration: `n` strictly
increasing points, some of them pinned to named parameters (`K`, read
through a valuation `ν`), and a finite list of row atoms on them. It is
realized in the view at cap `d` (mode `high`) if some increasing tuple at
most `d` satisfies the pins and every atom is visible there (`Vis`). The
set `Th ν R high d` of realized patterns is the positive-existential theory
of the view with parameters `ν`, up to the usual normal form (a positive
existential formula over a linear order is a finite disjunction of such
patterns).

* `stabilize` (any monotone family of sets indexed by ordinals): eventually
  constant, and the least stabilization point is the supremum of the first
  appearances.
* `th_mono`: `Th` grows with the cap, for any data.
* `th_reflect`: a Σ₁⁺ map fixing the parameters reflects the theory of its
  target cap to its source cap. Hence (`fact_th_const`) every fact of D⁺ with
  head `a` has the same theory with parameters below `a` at every cap
  between its two caps, and (`suitable_th_const`) a suitable fact
  `[a,a₁,e,e₁,c]/2` has constant high theory over parameters below `a`
  on all of `[a, c]`.
* `th_stabilize`: in D⁺ on the ordinals the theory with parameters from any
  set-sized family is eventually constant.
* `suitable_search_bound`: with `s₀` the least stabilization point of the
  parameter-free high theory, a suitable fact exists iff one exists with
  top below `s₀`.
* `suitable_spacing`: a suitable fact has `e + (e - a) ≤ c` (order type,
  invisible to every positive theory). -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open ReflectionCompletion Ordinal Order

namespace Exist

/-! ## A general stabilization law -/

section Stabilize

universe u

variable {X : Type u}

/-- First ordinal at which `x` appears. -/
noncomputable def firstAt (P : Ordinal.{u} → Set X) (x : X) : Ordinal.{u} :=
  sInf {d | x ∈ P d}

theorem mem_firstAt (P : Ordinal.{u} → Set X) {x : X} (hx : ∃ d, x ∈ P d) :
    x ∈ P (firstAt P x) :=
  csInf_mem (s := {d | x ∈ P d}) hx

theorem firstAt_le (P : Ordinal.{u} → Set X) {x : X} {d : Ordinal.{u}} (hx : x ∈ P d) :
    firstAt P x ≤ d :=
  csInf_le' hx

/-- The supremum of the first appearances. -/
noncomputable def stablePoint (P : Ordinal.{u} → Set X) : Ordinal.{u} :=
  ⨆ x : {x : X // ∃ d, x ∈ P d}, firstAt P x.val

/-- **Stabilization.** A monotone family of sets indexed by the ordinals is
constant from `stablePoint P` on, and `stablePoint P` is the least point
with this property. -/
theorem stabilize (P : Ordinal.{u} → Set X) (mono : Monotone P) :
    (∀ d, stablePoint P ≤ d → P d = P (stablePoint P)) ∧
    (∀ t, (∀ d, t ≤ d → P d = P t) → stablePoint P ≤ t) := by
  have le_s (x : X) (hx : ∃ d, x ∈ P d) : firstAt P x ≤ stablePoint P :=
    Ordinal.le_iSup (fun y : {x : X // ∃ d, x ∈ P d} => firstAt P y.val) ⟨x, hx⟩
  refine ⟨fun d sd => le_antisymm ?_ (mono sd), fun t ht => ?_⟩
  · intro x hx
    exact mono (le_s x ⟨d, hx⟩) (mem_firstAt P ⟨d, hx⟩)
  · apply Ordinal.iSup_le
    rintro ⟨x, d, hx⟩
    rcases le_total d t with dt | td
    · exact (firstAt_le P hx).trans dt
    · rw [ht d td] at hx
      exact firstAt_le P hx

theorem stable_union (P : Ordinal.{u} → Set X) (mono : Monotone P) {x : X} {d : Ordinal.{u}}
    (hx : x ∈ P d) : x ∈ P (stablePoint P) := by
  rcases le_total d (stablePoint P) with ds | sd
  · exact mono ds hx
  · rwa [← (stabilize P mono).1 d sd]

end Stabilize

/-! ## Positive patterns and their theories -/

section Patterns

variable {Ω : Type*} [LinearOrder Ω]

/-- A finite positive configuration with pins into a parameter type `K`. -/
structure Pat (K : Type*) where
  n : ℕ
  pin : Fin n → Option K
  atoms : List (List (Fin n) × ℕ)

/-- Realization in the view at cap `d`. -/
def Real {K : Type*} (ν : K → Ω) (R : Data Ω) (high : Bool) (d : Ω) (P : Pat K) : Prop :=
  ∃ x : Fin P.n → Ω, StrictMono x ∧ (∀ i, x i ≤ d) ∧
    (∀ i k, P.pin i = some k → x i = ν k) ∧
    ∀ t ∈ P.atoms, Vis R d high (t.1.map x) t.2

/-- The positive theory of the view at `d` with parameters `ν`. -/
def Th {K : Type*} (ν : K → Ω) (R : Data Ω) (high : Bool) (d : Ω) : Set (Pat K) :=
  {P | Real ν R high d P}

theorem vis_mono {R : Data Ω} {d d' : Ω} (le : d ≤ d') {high : Bool} {ys : List Ω} {m : ℕ}
    (v : Vis R d high ys m) : Vis R d' high ys m :=
  ⟨v.1, v.2.imp (fun h y hy => (h y hy).trans_le le) id⟩

/-- The theory only grows with the cap. -/
theorem th_mono {K : Type*} (ν : K → Ω) (R : Data Ω) (high : Bool) :
    Monotone (Th ν R high) := by
  intro d d' le P hP
  obtain ⟨x, sm, bd, pn, at'⟩ := hP
  exact ⟨x, sm, fun i => (bd i).trans le, pn, fun t ht => vis_mono le (at' t ht)⟩

/-- A Σ₁⁺ map that fixes the parameters reflects the theory of its target
cap to its source cap. -/
theorem th_reflect {R : Data Ω} {e c : Ω} {high : Bool} (f : Map R e c high)
    {K : Type*} (ν : K → Ω)
    (fix : ∀ k, ∃ p : Point e, p.val = ν k ∧ (f.fn p).val = ν k) :
    Th ν R high c ⊆ Th ν R high e := by
  classical
  intro P hP
  obtain ⟨x, sm, bd, pn, at'⟩ := hP
  let F : Finset Ω := Finset.univ.image x
  have memF (i : Fin P.n) : x i ∈ F := Finset.mem_image_of_mem x (Finset.mem_univ i)
  have bounded : ∀ y ∈ F, y ≤ c := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact bd i
  obtain ⟨h, hb, hm, hp, hr⟩ := back_ambient f F bounded
  refine ⟨h ∘ x, ?_, ?_, ?_, ?_⟩
  · intro i j ij
    exact hm _ (memF i) _ (memF j) (sm ij)
  · intro i
    exact hb _ (memF i)
  · intro i k hk
    obtain ⟨p, pv, fp⟩ := fix k
    have xi : x i = ν k := pn i k hk
    change h (x i) = ν k
    have := hp (x i) (memF i) p (fp.trans xi.symm)
    rw [this, pv]
  · intro t ht
    have sub : ∀ y ∈ t.1.map x, y ∈ F := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact memF i
    have := hr (t.1.map x) t.2 sub (at' t ht)
    rwa [List.map_map] at this

/-- Sandwich: if the theory reflects from `c` to `e`, it is constant on `[e, c]`. -/
theorem th_const_of_reflect {K : Type*} (ν : K → Ω) (R : Data Ω) (high : Bool) {e c : Ω}
    (refl : Th ν R high c ⊆ Th ν R high e) :
    ∀ d, e ≤ d → d ≤ c → Th ν R high d = Th ν R high e := by
  intro d ed dc
  exact le_antisymm ((th_mono ν R high dc).trans refl) (th_mono ν R high ed)

end Patterns

/-! ## Facts of D⁺ live inside one constancy block of their pinned theory -/

section Facts

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Every fact has constant pinned theory between its caps.** For a fact
with head `a` and caps `e < c`, the positive theory of the fact's views
(low for step one, high otherwise) with any parameters below `a` is the
same at every cap in `[e, c]`. -/
theorem fact_th_const {xs : List Ω} {l : ℕ} (A : Fact xs l) {a e c : Ω}
    (hd : xs.head? = some a) (he : xs[xs.length - 1 - l]? = some e)
    (hc : xs.getLast? = some c) {K : Type*} (ν : K → Ω) (below : ∀ k, ν k < a) :
    ∀ d, e ≤ d → d ≤ c → Th ν Fact (l != 1) d = Th ν Fact (l != 1) e := by
  obtain ⟨a', e', c', hd', hc', he', ae, _, _, _, f, pins⟩ := fact_unpack A
  have aa : a' = a := Option.some.inj (hd'.symm.trans hd)
  have ee : e' = e := Option.some.inj (he'.symm.trans he)
  have cc : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst aa ee cc
  apply th_const_of_reflect
  apply th_reflect f ν
  intro k
  exact ⟨⟨ν k, (below k).le.trans ae⟩, rfl, pins.fixed _ (below k)⟩

/-- **A suitable fact has constant high theory on `[a, c]`** with any
parameters below its head. -/
theorem suitable_th_const {a a₁ e e₁ c : Ω} (S : Fact [a, a₁, e, e₁, c] 2)
    {K : Type*} (ν : K → Ω) (below : ∀ k, ν k < a) :
    ∀ d, a ≤ d → d ≤ c → Th ν Fact true d = Th ν Fact true a := by
  classical
  have upper : ∀ d, e ≤ d → d ≤ c → Th ν Fact true d = Th ν Fact true e :=
    fact_th_const S rfl rfl rfl ν below
  obtain ⟨a', e', c', hd, hc, he, ae, _, ⟨sorted, _, _⟩, _, f, pins⟩ := fact_unpack S
  have aa : a = a' := Option.some.inj hd
  have ee : e = e' := Option.some.inj he
  have cc : c = c' := Option.some.inj hc
  subst aa ee cc
  revert f pins
  rw [show ((2 : ℕ) != 1) = true from rfl]
  intro f pins
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at sorted
  obtain ⟨⟨a1, _, _, _⟩, ⟨a1e, _, _⟩, ⟨_, ec⟩, _⟩ := sorted
  have m0 : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ rfl rfl
  have T : Fact [a, a₁, e] 2 := clip_head_fact f ae pins.fixed m0 a1 a1e
  have lower : ∀ d, a ≤ d → d ≤ e → Th ν Fact true d = Th ν Fact true a :=
    fact_th_const T rfl rfl rfl ν below
  intro d ad dc
  rcases le_total d e with de | ed
  · exact lower d ad de
  · rw [upper d ed dc]
    exact lower e ae le_rfl

end Facts

/-! ## On the ordinals: stabilization, a search bound, and the spacing law -/

section Ordinals

/-- **Stabilization in D⁺.** For any set-sized family of parameters, the
positive theory of the views (either mode) is constant from its least
stabilization point on. -/
theorem th_stabilize {K : Type} (ν : K → Ordinal.{0}) (high : Bool) :
    (∀ d, stablePoint (Th ν Fact high) ≤ d →
      Th ν Fact high d = Th ν Fact high (stablePoint (Th ν Fact high))) ∧
    (∀ t, (∀ d, t ≤ d → Th ν Fact high d = Th ν Fact high t) →
      stablePoint (Th ν Fact high) ≤ t) :=
  stabilize _ (th_mono ν Fact high)

/-- All parameters below `a`, as a valuation from a small type. -/
noncomputable def below (a : Ordinal.{0}) : Shrink.{0} (Set.Iio a) → Ordinal.{0} :=
  fun k => ((equivShrink (Set.Iio a)).symm k).val

theorem below_lt (a : Ordinal.{0}) (k : Shrink.{0} (Set.Iio a)) : below a k < a :=
  ((equivShrink (Set.Iio a)).symm k).prop

/-- Every ordinal below `a` is a parameter of `below a`. -/
theorem below_surj {a p : Ordinal.{0}} (h : p < a) : ∃ k, below a k = p :=
  ⟨equivShrink (Set.Iio a) ⟨p, h⟩, by simp [below]⟩

/-- The parameter-free valuation. -/
def noParam : Empty → Ordinal.{0} := Empty.elim

/-- The five-point step-two pattern. -/
def suitablePat : Pat Empty where
  n := 5
  pin := fun _ => none
  atoms := [([0, 1, 2, 3, 4], 2)]

/-- **Search bound.** With `s₀` the least stabilization point of the
parameter-free high theory, a suitable fact exists iff one exists with all
its points below `s₀`. -/
theorem suitable_search_bound :
    (∃ a a₁ e e₁ c : Ordinal.{0}, Fact [a, a₁, e, e₁, c] 2) →
    ∃ a a₁ e e₁ c : Ordinal.{0}, c < stablePoint (Th noParam Fact true) ∧
      Fact [a, a₁, e, e₁, c] 2 := by
  rintro ⟨a, a₁, e, e₁, c, S⟩
  have sortedL := (fact_shape S).1.1
  have memc : ∀ y ∈ [a, a₁, e, e₁, c], y < c + 1 := by
    intro y hy
    have : y ≤ c := by
      have sorted := sortedL
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at sorted
      obtain ⟨⟨_, _, _, ac⟩, ⟨_, _, a1c⟩, ⟨_, ec⟩, ⟨e1c, _⟩⟩ := sorted
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ac.le
      · exact a1c.le
      · exact ec.le
      · exact e1c.le
      · exact le_rfl
    exact this.trans_lt (lt_add_one c)
  have real : suitablePat ∈ Th noParam Fact true (c + 1) := by
    refine ⟨fun i => [a, a₁, e, e₁, c].get i, ?_, ?_, ?_, ?_⟩
    · intro i j ij
      exact List.pairwise_iff_get.mp sortedL i j ij
    · intro i
      exact (memc _ (List.get_mem _ _)).le
    · intro i k; exact k.elim
    · intro t ht
      have ht' : t = (([0, 1, 2, 3, 4] : List (Fin 5)), 2) := List.mem_singleton.mp ht
      subst ht'
      have eq : (([0, 1, 2, 3, 4] : List (Fin 5)).map fun i => [a, a₁, e, e₁, c].get i) =
          [a, a₁, e, e₁, c] := rfl
      change Vis Fact (c + 1) true
        (([0, 1, 2, 3, 4] : List (Fin 5)).map fun i => [a, a₁, e, e₁, c].get i) 2
      rw [eq]
      exact ⟨S, Or.inl memc⟩
  obtain ⟨x, _, _, _, at'⟩ := stable_union _ (th_mono noParam Fact true) real
  have v := at' _ (List.mem_singleton_self _)
  obtain ⟨F, mask⟩ := v
  rcases mask with small | ⟨_, two⟩
  · refine ⟨x (0 : Fin 5), x (1 : Fin 5), x (2 : Fin 5), x (3 : Fin 5), x (4 : Fin 5),
      small _ (by simp [suitablePat]), ?_⟩
    simpa [suitablePat] using F
  · exact absurd two (by decide)

/-- Strictly increasing maps of ordinal segments push intervals apart:
`f a + ξ ≤ f (a + ξ)`. -/
theorem shift_le {e c : Ordinal.{0}} {g : Point e → Point c} (sm : StrictMono g) {a : Ordinal.{0}}
    (ae : a ≤ e) : ∀ ξ (h : a + ξ ≤ e), (g ⟨a, ae⟩).val + ξ ≤ (g ⟨a + ξ, h⟩).val := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    intro h
    apply le_of_forall_lt
    intro ζ hζ
    rcases lt_or_ge ζ (g ⟨a, ae⟩).val with lt | ge
    · have : (g ⟨a, ae⟩).val ≤ (g ⟨a + ξ, h⟩).val :=
        sm.monotone (show (⟨a, ae⟩ : Point e) ≤ ⟨a + ξ, h⟩ from
          show a ≤ a + ξ from le_self_add)
      exact lt.trans_le this
    · set b := (g ⟨a, ae⟩).val
      have eq : b + (ζ - b) = ζ := Ordinal.add_sub_cancel_of_le ge
      have lt : ζ - b < ξ := by
        rw [← eq] at hζ
        exact (add_lt_add_iff_left b).mp hζ
      have hη : a + (ζ - b) ≤ e := ((add_lt_add_iff_left a).mpr lt).le.trans h
      have step := ih (ζ - b) lt hη
      rw [eq] at step
      exact step.trans_lt (sm (show (⟨a + (ζ - b), hη⟩ : Point e) < ⟨a + ξ, h⟩ from
        (add_lt_add_iff_left a).mpr lt))

/-- **Spacing law.** A suitable fact `[a,a₁,e,e₁,c]/2` has `e + (e - a) ≤ c`:
its map sends `[a, e]` increasingly into `[e, c]`. -/
theorem suitable_spacing {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    e + (e - a) ≤ c := by
  obtain ⟨a', e', c', hd, hc, he, ae, _, _, _, f, pins⟩ := fact_unpack S
  have aa : a = a' := Option.some.inj hd
  have ee : e = e' := Option.some.inj he
  have cc : c = c' := Option.some.inj hc
  subst aa ee cc
  have m0 : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ rfl rfl
  have h : a + (e - a) ≤ e := (Ordinal.add_sub_cancel_of_le ae).le
  have key := shift_le f.mono ae (e - a) h
  have top : (⟨a + (e - a), h⟩ : Point e) = ⟨e, show e ≤ e from le_rfl⟩ :=
    Subtype.ext (Ordinal.add_sub_cancel_of_le ae)
  rw [top, pins.cap, m0] at key
  exact key

end Ordinals

end Exist

end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist in
#print axioms stabilize
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist in
#print axioms fact_th_const
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist in
#print axioms suitable_th_const
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist in
#print axioms th_stabilize
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist in
#print axioms suitable_search_bound
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist in
#print axioms suitable_spacing
