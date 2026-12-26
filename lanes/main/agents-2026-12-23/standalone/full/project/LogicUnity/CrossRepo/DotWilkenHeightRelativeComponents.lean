-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents; 29 of 114 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightBoundaryClosure

/-! # DotWilkenHeightRelativeComponents

8 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relRoot`, `relRoot_reaches`, `relRoot_le`, `relRoot_eq_of_first`, `relRoot_minimal`, `relRoot_pos`,
`nonterminal_relative_component_exact`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel1_refl rel2_le_rel1 admissible_epsilon native_kappa_gt_one on_grid)

open RnKappaIndex (IsLh Min1)

open RnKappaRecursion RnCarlsonRow2Recurrence

open Alexander313.Carlson (coreBound)

noncomputable def relRoot (ρ b : O) : O := sInf {a : O | rel1 ρ a b}

theorem relRoot_reaches (ρ b : O) : rel1 ρ (relRoot ρ b) b :=
  csInf_mem (s:={a : O | rel1 ρ a b}) ⟨b,rel1_refl ρ b⟩

theorem relRoot_le {ρ a b : O} (h : rel1 ρ a b) : relRoot ρ b≤a :=
  csInf_le ⟨0,fun _ _=>zero_le⟩ h

theorem relRoot_eq_of_first {ρ a b : O} (p : 0<ρ) (h : rel1 ρ a b) :
    relRoot ρ a=relRoot ρ b := by
  apply le_antisymm
  · exact relRoot_le (relative_first_between (relRoot_le h) (rel1_le h) (relRoot_reaches ρ b))
  · exact relRoot_le (relative_first_trans p (relRoot_reaches ρ a) h)

theorem relRoot_minimal {ρ b : O} (p : 0<ρ) : Min1 (rel1 ρ) (relRoot ρ b) := by
  intro x h h'
  exact h.not_ge (relRoot_le (relative_first_trans p h' (relRoot_reaches ρ b)))

theorem relRoot_pos {ρ b : O} (p : 0<ρ) (b0 : 0<b) : 0<relRoot ρ b := by
  rcases (rel1_le (relRoot_reaches ρ b)).lt_or_eq with l|e
  · exact strict_rel1_pos p l (relRoot_reaches ρ b)
  · exact e.symm ▸ b0

theorem relRoot_endpoint_of_cut {ρ b : O} (p : 0<ρ) (b0 : 0<b)
    (closed : ∀ a, 0<a → a≤b → ∀ c,rel1 ρ a c → c≤b) :
    IsLh (rel1 ρ) (relRoot ρ b) b :=
  ⟨relRoot_reaches ρ b,fun _ h=>closed _ (relRoot_pos p b0) (rel1_le (relRoot_reaches ρ b)) _ h⟩

theorem nonterminal_relative_component_exact {rows : Rows}
    (hR : presents (·≤2) false rows) {α ξ b : O} (aa : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ<muVal rows α) (b0 : 0<b)
    (eb : liftChart rows α (nuVal rows α ξ) b=nuVal rows α (ξ+1)) :
    Min1 (rel1 α) (relRoot α b) ∧ IsLh (rel1 α) (relRoot α b) b := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  exact ⟨relRoot_minimal a0,relRoot_endpoint_of_cut a0 b0 fun _ p le _ r=>
    nonterminal_chart_bounds_relative_component hR aa ep ξμ p le eb r⟩

end LogicUnity.CrossRepo.DotWilkenHeight
