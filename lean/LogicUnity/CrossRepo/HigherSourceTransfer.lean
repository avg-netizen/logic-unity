import Proofs.Dec8.IV6HigherBandCaps
import Proofs.N61.HighRowConservativity
import Proofs.N61.HigherIncoming

/-! The least source of a proper higher edge in a simultaneous additive
presentation lies above the entire first IV-6 minimum. No closure theorem
for the intersection and no identification with a named ordinal is used. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R S : Rows} {A : ℕ → Prop}

/-- With cofinally many predecessors of one epsilon target, *each*
proper predecessor belongs to every finite level. The induction advances
by inserting another predecessor strictly between it and the target. -/
theorem incoming_all_levels (hS : presents (· ≤ 1) true S) {a : O}
    (ea : (ω : O)^a = a)
    (cof : ∀ p < a, ∃ x < a, p < x ∧ S 1 x a) :
    ∀ x < a, S 1 x a → x ∈ allEpsLevels S := by
  have H (n : ℕ) : ∀ x < a, S 1 x a → x ∈ level S n := by
    induction n with
    | zero =>
      intro x xa hit
      exact (reach_level_raises hS 0 xa ea hit).1
    | succ n ih =>
      intro x xa hit
      obtain ⟨y,ya,xy,hy⟩ := cof x xa
      exact reach_level_raises hS n xy (ih y ya hy) (rowOne_between hS le_rfl xy.le ya.le hit)
  exact fun x xa hit n => H n x xa hit

/-- All proper higher edges count, even in languages with gaps above row one. -/
def higherSources (A : ℕ → Prop) (R : Rows) : Set O :=
  {a | ∃ j, 2 ≤ j ∧ A j ∧ ∃ b, a < b ∧ R j a b}

/-- At the first higher source, the entire incoming cut is computed
in the ordinary one-row language and is cofinal in the source. -/
theorem first_higher_incoming (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    (hS : presents (· ≤ 1) true S) {a : O} (first : IsLeast (higherSources A R) a) :
    (ω : O)^a = a ∧ (∀ p < a, ∃ x < a, p < x ∧ S 1 x a) ∧
    ∀ x < a, S 1 x a → x ∈ allEpsLevels S := by
  obtain ⟨j,hj,hJ,b,ab,edge⟩ := first.1
  have ea := (additive_higher_source_epsilon_cofinal hR h1 hj hJ ab edge).1
  have cof (p : O) (pa : p < a) : ∃ x < a, p < x ∧ S 1 x a := by
    obtain ⟨x,xa,px,hx⟩ := strict_higher_incoming_rowOne hR h1 hj hJ ab edge p pa
    refine ⟨x,xa,px,?_⟩
    exact (rowOne_conservative_through hR hS h0 h1 (t := a)
      (fun k hk hK u v uv hit => first.2 ⟨k,hk,hK,v,uv,hit⟩) x a (Order.le_succ _)).mp hx
  exact ⟨ea,cof,incoming_all_levels hS ea cof⟩

/-- Every proper higher source lies strictly above the actual IV-6
minimum, even if the simultaneous first row later changes. -/
theorem iv6_lt_higher_source (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {μ : O} (hμ : iv6 μ) {a : O} (ha : a ∈ higherSources A R) : μ < a := by
  obtain ⟨S,hS,least⟩ := hμ
  obtain ⟨c,hc,hm⟩ := wellFounded_lt.has_min (higherSources A R) ⟨a,ha⟩
  have first : IsLeast (higherSources A R) c := ⟨hc,fun x hx => not_lt.mp (hm x hx)⟩
  obtain ⟨ec,cof,levels⟩ := first_higher_incoming hR h0 h1 hS first
  obtain ⟨x,xc,_,hit⟩ := cof 0 (epsilon_pos ec)
  exact ((least.2 (levels x xc hit)).trans_lt xc).trans_le (first.2 ha)

/-- A whole epsilon interval is safe for transferring additive row-one
tests, including its far endpoint and the successor of that endpoint. -/
theorem iv6_epsilon_conservation (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    (hS : presents (· ≤ 1) true S) {μ : O} (hμ : iv6 μ) {y : O}
    (hy : y ≤ Order.succ (nextEpsLevel hS μ 0)) (x : O) : R 1 x y ↔ S 1 x y := by
  apply rowOne_conservative_through hR hS h0 h1 _ x y hy
  intro j hj hJ a b ab edge
  exact (nextEpsLevel_isLeast hS μ 0).2
    ⟨(additive_higher_source_epsilon_cofinal hR h1 hj hJ ab edge).1,
     iv6_lt_higher_source hR h0 h1 hμ ⟨j,hj,hJ,b,ab,edge⟩⟩

/-- In the frozen II-6 language this is a strict lower bound on every
nonreflexive row-two source, independently of any proposed core. -/
theorem ii6_strict_source_above_intersection (hR : presents (· ≤ 2) true R)
    {a b : O} (ab : a < b) (edge : R 2 a b) : epsilonIntersectionMin < a :=
  iv6_lt_higher_source hR (by decide) (by decide) ((iv6_exact_remaining _).mpr rfl)
    ⟨2,le_rfl,le_rfl,b,ab,edge⟩

end LogicUnity.CrossRepo
