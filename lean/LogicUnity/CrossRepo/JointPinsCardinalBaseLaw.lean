import LogicUnity.CrossRepo.JointPinsCardinalBaseConjugate

/-!
# Faithful composition and simultaneous movers on the original order

The same lift handles every increasing endomap. Its value at each
point is determined by the values at a fixed finite set of labels.
Every nonidentity map moves its corresponding first label and fixes
the entire initial segment below that label.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {i j n : ℕ} {r h : Ω → Ω}

variable (v : Checks M d H D R)

local notation "Y" => arena H D


namespace Whole
variable (b : Ω ≃o D) (e : arena H D ≃o Ω)

include v

theorem faithful (a : StrictMono r) (l : StrictMono h) :
    lift b e a = lift b e l ↔ r = h := by
  refine ⟨fun t => ?_,by rintro rfl; rfl⟩
  funext x
  exact (strict v b e).injective ((at_label v b e a x).symm.trans
    ((congrFun t _).trans (at_label v b e l x)))

theorem composition (a : StrictMono r) (l : StrictMono h) :
    lift b e (a.comp l) = lift b e a ∘ lift b e l := by
  have t : relabel H (actD b (a.comp l)) = relabel H ((actD b a).comp (actD b l)) := by
    apply (agree v _ _).mpr
    intro z k
    obtain ⟨x,q⟩ := b.surjective ⟨z,k⟩
    have w : (b x).val = z := congrArg Subtype.val q
    rw [←w,Function.comp_apply,onD_apply,onD_apply,onD_apply]
    rfl
  funext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [Function.comp_apply,along,along,along,t,comp v]
  rfl

theorem one : lift b e (strictMono_id : StrictMono (id : Ω → Ω)) = id := by
  have l : Map D id := ⟨strictMono_id.strictMonoOn _,Set.mapsTo_id _⟩
  have t : relabel H (actD b (strictMono_id : StrictMono (id : Ω → Ω))) = relabel H l := by
    apply (agree v _ _).mpr
    intro z k
    obtain ⟨x,q⟩ := b.surjective ⟨z,k⟩
    rw [←show (b x).val = z from congrArg Subtype.val q,onD_apply]
    rfl
  funext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [along,t,identity v]
  rfl

theorem finitely (x : Ω) :
    ∃ F : Finset Ω, ∀ (p q : Ω → Ω) (m : StrictMono p) (k : StrictMono q),
      (∀ i ∈ F, p i = q i) → lift b e m x = lift b e k x := by
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨t,w,z,rfl⟩ := present y
  let u := fun i => b.symm ⟨t i,w.2 i⟩
  refine ⟨band u (span z),fun p q m k d => ?_⟩
  rw [along,along,act v,act v]
  apply congrArg e
  apply Subtype.ext
  apply sample_agree
  intro i g
  have t' : (b (u i)).val = t i := congrArg Subtype.val (b.apply_symm_apply _)
  rw [Function.comp_apply,Function.comp_apply,←t',onD_apply,onD_apply,d _ (band_at u g)]

theorem elem (a : StrictMono r) : Elementary (lift b e a) :=
  Products.elementary_under e (above v) (elementary v (actD b a)) (along b e a)

theorem rows (a : StrictMono r) (n : ℕ) (x y : ℕ → Ω) :
    E n x y ↔ E n (lift b e a ∘ x) (lift b e a ∘ y) :=
  (Products.iso_rows e.symm _ _ _).trans ((signs v (actD b a) _ _ _).trans
    (Products.iso_rows e _ _ _))

theorem moves (a : StrictMono r) (z : Ω) (j : ∀ w < z, r w = w) (l : z < r z) :
    Mover (lift b e a) (label v b e z) := by
  apply Products.move_under e _ (along b e a)
  refine mover v (actD b a) (b z).property ?_ ((show (b z).val < (b (r z)).val
    from b.strictMono l).trans_eq (onD_apply b r z).symm)
  intro x k d
  obtain ⟨w,t⟩ := b.surjective ⟨x,k⟩
  have i : (b w).val = x := congrArg Subtype.val t
  have m := b.strictMono.lt_iff_lt.mp (show b w < b z from i.trans_lt d)
  rw [←i,onD_apply,j _ m]

theorem images (a : StrictMono r) (z : Ω) (j : ∀ w < z, r w = w) (l : z < r z) :
    ImageMover.MoverI (lift b e a) (label v b e z) :=
  (elem v b e a).mover (moves v b e a z j l).fix (moves v b e a z j l).moves

end Whole
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.finitely
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.elem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.images
