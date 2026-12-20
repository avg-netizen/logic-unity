import LogicUnity.CrossRepo.JointPinsCardinalGapCopy

/-!
# What a frame preserving a ground language forces

Undoing one gap transports the expanded diagram to the original
omission problem at that level. No special form of the frame or
bound on the size of the enlargement is assumed.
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

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable {y : ℕ → IterUlt M} {r : ℕ → ℕ}

variable {R : ι → Extra Ω} {e : ℕ → IterUlt M} {f : IterUlt M → IterUlt M}

variable {g : H → IterUlt M}


theorem reindex (a : StrictMono q) (T : Extra Ω) (x : ℕ → I) :
    Direct.Holds T x ↔ Direct.Holds T (shift M _ a ∘ x) :=
  eval_extra (g:=fun t => t ∘ q) T (ae_comp a (extra_ae T x)) (fun j _ => val_shift a (x j))

theorem preserves (h : SeedHull H) (v : Keeps R g) (t : ∀ x : H, f x.val = g x) :
    Preserves R H f := by
  classical
  intro i x m
  let z (j : ℕ) : H := if l : j < (R i).width then ⟨x j,m j l⟩ else h.point 0
  have u (j) (l : j < (R i).width) : (Subtype.val ∘ z) j = x j := by
    simp [z,l]
  refine (extra_congr _ u).symm.trans ((v i z).trans (extra_congr _ ?_))
  exact fun j l => (t (z j)).symm.trans (congrArg f (u j l))

theorem unroll (v : PairSlots.Reflect F) (m : F ⊆ H) {f : H → I}
    (w : Full.Frame p H f) (u : Keeps R f) :
    ∃ r : I → I, Function.LeftInverse r (shift M _ w.blocks.mono) ∧ DiagramOn F r ∧ Preserves R F r := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let e : F → H := Set.inclusion m
  let r (x : I) := if t : x ∈ F then f (e ⟨x,t⟩) else Function.invFun (shift M _ w.blocks.mono) x
  have a (x : F) : r x.val = f (e x) := dif_pos x.property
  refine ⟨r,?_,(suborder_iff v).mpr ?_,preserves (g:=f ∘ e) v.toSeedHull (fun i x => u i (e ∘ x)) a⟩
  · intro x
    by_cases t : shift M _ w.blocks.mono x ∈ F
    · let y : F := ⟨x,v.reflects w.blocks.mono x t⟩
      exact (a (v.act w.blocks.mono y)).trans (w.back (e y))
    exact (dif_neg t).trans (Function.leftInverse_invFun
      (shift_strictMono M _ w.blocks.mono).injective x)
  have b : Elementary e := fun φ x =>
    (w.incl φ (e ∘ x)).symm.trans (v.incl φ x)
  have j : r ∘ (Subtype.val : F → I) = f ∘ e := funext a
  refine ⟨by rw [j]; exact w.elementary.comp b,fun n x y => ?_⟩
  change E n x y ↔ E n ((r ∘ Subtype.val) ∘ x) ((r ∘ Subtype.val) ∘ y)
  rw [j]
  exact (v.rows n x y).trans ((w.rows n (e ∘ x) (e ∘ y)).symm.trans (w.signs n _ _))

theorem forced (v : PairSlots.Reflect F) (m : F ⊆ H) (w : Full.Frame p H g) (u : Keeps R g)
    (l : p i+1 < p (i+1)) : Expanded i R F := by
  obtain ⟨r,d,b,k⟩ := unroll v m w u
  let a := pad_mono w.blocks.mono l
  let Z := shift M _ a ∘ Direct.advance M i
  have j : Set.MapsTo Z F F := (v.maps a).comp (v.maps (Direct.right i))
  have e : DiagramOn F Z := (DiagramOn.reindex (Direct.right i)).comp
    (DiagramOn.reindex a) (v.maps (Direct.right i))
  refine ⟨r ∘ Z,e.comp b j,fun x => ?_,fun j' x hx => ?_⟩
  · simp only [Function.comp_apply,Z,translate,pad_eq w.blocks.mono l]
    exact d _
  exact (reindex (Direct.right i) _ x).trans ((reindex a _ _).trans
    (k j' (Z ∘ x) fun j' m => j (hx j' m)))

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.unroll
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.forced
