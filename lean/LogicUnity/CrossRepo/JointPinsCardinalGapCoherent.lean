import LogicUnity.CrossRepo.JointPinsCardinalGapWalk

/-!
# Coherent inverses for every permitted layout

The same family works for all the layouts at once. When two agree
through index i the inverses agree on every tested point below the
seed immediately following their common i-th image index.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

structure Coherent (F : Set I) (R : (ℕ → ℕ) → I → I) : Prop where
  inverse : ∀ p, ∀ h : Allowed M (#F) p, Function.LeftInverse (R p) (shift M _ h.1)
  diagram : ∀ p, Allowed M (#F) p → DiagramOn F (R p)
  agree : ∀ p q, Allowed M (#F) p → Allowed M (#F) q →
    ∀ i, (∀ j ≤ i, p j = q j) → ∀ x ∈ F, x < s (p i + 1) → R p x = R q x

theorem coherent (F : Set I) : ∃ R, Coherent F R := by
  classical
  let Y := F ∪ Set.range s
  have a : F ⊆ Y := Set.subset_union_left
  have t (i : ℕ) : s i ∈ Y := .inr (Set.mem_range_self i)
  have extend (p) (h : Allowed M (#F) p) : Allowed M (#Y) p := by
    refine ⟨h.1,h.2.1,fun i k => ?_⟩
    haveI : Countable (Set.range s) := (Set.countable_range s).to_subtype
    have l : #(Set.range s) ≤ ℵ₀ := mk_le_aleph0
    have b := le_max_left ℵ₀ (#F)
    exact (mk_union_le _ _).trans_lt ((add_le_of_le b (le_max_right _ _) (l.trans b)).trans_lt
      (max_lt ((large M 0).trans_le (costs M i).1) (h.2.2 i k)))
  obtain ⟨G,v⟩ := select Y
  have bound (x : I) : ∃ n, x < s n :=
    Quotient.inductionOn x fun x => ⟨_,arity_le_lt_seed M x.fn⟩
  choose N w using bound
  let R (p : ℕ → ℕ) (x : I) := walk G p (N x) x
  have event (p) (h : Allowed M (#F) p) (x : I) (m : x ∈ F) (j : ℕ) (l : N x ≤ j) :
      walk G p j x = R p x := by
    have k := (w x).trans (seed_strictMono M
      (lt_of_le_of_lt (h.1.le_apply (x:=N x)) (Nat.lt_succ_self _)))
    exact walk_fixed v (extend p h) (t _) (a m) k j l
  refine ⟨R,?_,?_,?_⟩
  · intro p h x
    let n := N (shift M _ h.1 x)
    have l : x < s n := lt_of_le_of_lt (shift_strictMono M _ h.1).le_apply (w _)
    exact (walk_shift v (extend p h) n x).trans (shift_fix_lt_seed _ _ _ n
      (fun _ k => if_pos k.le) l)
  · intro p h
    apply from_finite
    intro B m
    let n := B.sup N
    exact diagram_congr ((walk_diagram v (extend p h) n).restrict (m.trans a))
      (fun x u => event p h x (m u) n (Finset.le_sup u))
  intro p q h k i e x m l
  have d : x < s (q i + 1) := by rw [←e i le_rfl]; exact l
  let j := max i (N x)
  rw [←event p h x m j (le_max_right _ _),←event q k x m j (le_max_right _ _),
    walk_fixed v (extend p h) (t _) (a m) l j (le_max_left _ _),
    walk_fixed v (extend q k) (t _) (a m) d j (le_max_left _ _),walk_agrees G e]

theorem inverse_of_allowed (h : Allowed M (#F) p) :
    ∃ r : I → I, Function.LeftInverse r (shift M _ h.1) ∧ DiagramOn F r := by
  obtain ⟨R,v⟩ := coherent F
  exact ⟨_,v.inverse p h,v.diagram p h⟩

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.coherent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.inverse_of_allowed
