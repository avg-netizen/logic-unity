import LogicUnity.CrossRepo.JointPinsSeedHull

/-!
# An elementary copy inside the unchanged iterate

H already carries all the shifts and its own E and I. The second
embedding locates the chosen sparse axis at the actual old seeds,
and recovers every prescribed parameter. At canonical spacing the
two actions agree with the ambient shifts even off that axis.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair

structure Inside (p : ℕ → ℕ) (H : Set I) (f : H → I) : Prop extends SeedHull H where
  blocks : Blocks p
  elementary : Elementary f
  signs : ∀ n x y, E n x y ↔ E n (f ∘ x) (f ∘ y)
  back : ∀ x : H, f (toSeedHull.act blocks.mono x) = x.val
  natural : ∀ {σ τ : ℕ → ℕ} (a : StrictMono σ) (b : StrictMono τ),
    (∀ (u : Ω → Ω) (t : ℕ → Ω), Blocks.fill p u t ∘ σ = Blocks.fill p u (t ∘ τ)) →
    ∀ x : H, f (toSeedHull.act a x) = shift M τ b (f x)

theorem SeedHull.project (v : SeedHull H) (b : #H ≤ #Ω) (h : Blocks p) :
    ∃ f : H → I, Inside p H f := by
  obtain ⟨_,g,t⟩ := h.projection b
  refine ⟨g ∘ Subtype.val,v,h,?_,?_,fun x => t.back h x.property,
    fun a b w x => t.commutes x.property a b (w _)⟩
  · intro φ x
    exact (t.diagram.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans
      (v.incl φ x)
  intro n x y
  exact (v.rows _ _ _).trans (t.diagram.rows _ _ _ (fun i _ =>
    ⟨(x i).property,(y i).property⟩))

theorem inside {F : Set I} (h : Blocks p) {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #F ≤ κ) (m : κ ≤ #Ω) :
    ∃ H : Set I, F ⊆ H ∧ #H ≤ κ ∧ ∃ f : H → I, Inside p H f := by
  obtain ⟨H,x,y,v⟩ := seed_hull l b
  exact ⟨H,x,y,v.project (y.trans m) h⟩

namespace Inside
variable {f : H → IterUlt M} (v : Inside p H f)
include v

theorem first (w : Spacing p) (x : H) :
    f (v.toSeedHull.act (first_mono p) x) = up M (f x) :=
  v.natural _ succ_strict (fun u t => v.blocks.first u t w) x

theorem second (w : Spacing p) (x : H) :
    f (v.toSeedHull.act (second_mono p) x) = kShift M (f x) :=
  v.natural _ skipSecond_strict (fun u t => v.blocks.second u t w) x

theorem cover : H ⊆ Set.range f := fun x hx => ⟨_,v.back ⟨x,hx⟩⟩

theorem at_seed (i : ℕ) : f (v.point (p i)) = s i := by
  rw [←v.toSeedHull.act_point v.blocks.mono]
  exact v.back _

theorem cofinal_old (x : I) : ∃ z, x < f z := by
  obtain ⟨n,e⟩ : ∃ n, x < s n := Quotient.inductionOn x fun y => ⟨_,arity_le_lt_seed M y.fn⟩
  exact ⟨_,e.trans_eq (v.at_seed n).symm⟩

theorem act_old {σ τ : ℕ → ℕ} (a : StrictMono σ) (b : StrictMono τ)
    (h : σ ∘ p = p ∘ τ) (x : H) :
    f (v.toSeedHull.act a (v.toSeedHull.act v.blocks.mono x)) = shift M τ b x.val := by
  have e := v.toSeedHull.act_congr (a.comp v.blocks.mono) (v.blocks.mono.comp b) h
  have d := (v.toSeedHull.act_comp a v.blocks.mono x).symm.trans
    ((congrFun e x).trans (v.toSeedHull.act_comp v.blocks.mono b x))
  exact (congrArg f d).trans (v.back (v.toSeedHull.act b x))

theorem act_rows (a : StrictMono q) (n : ℕ) (x y : ℕ → H) :
    E n (f ∘ x) (f ∘ y) ↔
      E n (f ∘ v.toSeedHull.act a ∘ x) (f ∘ v.toSeedHull.act a ∘ y) :=
  (v.signs n x y).symm.trans ((v.toSeedHull.signed a n x y).trans (v.signs n _ _))

theorem act_facts (a : StrictMono q) (L : List H) (n : ℕ) :
    SubtleOmega.Fact (L.map f) n ↔ SubtleOmega.Fact (L.map (f ∘ v.toSeedHull.act a)) n :=
  (v.elementary.facts L n).trans
    ((v.elementary.comp (v.toSeedHull.elementary a)).facts L n).symm

end Inside


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.SeedHull.project
#print axioms LogicUnity.CrossRepo.JointPinsRoom.inside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.at_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.cofinal_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.act_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.act_rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.act_facts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.second
