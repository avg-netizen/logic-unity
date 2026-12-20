import LogicUnity.CrossRepo.JointPinsCardinalGapCompile

/-!
# Expanded copies on a common hull

The chosen sequence gives the exact images of the seed points.
The same evaluation preserves every lifted symbol of the ground
language. In particular no modification of the sequence is needed
to obtain the commutation tests of a full copy.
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


def Keeps (R : ι → Extra Ω) (g : H → I) : Prop :=
  ∀ a (x : ℕ → H), Direct.Holds (R a) (Subtype.val ∘ x) ↔ Direct.Holds (R a) (g ∘ x)

structure Copy (R : ι → Extra Ω) (p : ℕ → ℕ) (e : ℕ → I) (H : Set I) (g : H → I) :
    Prop extends Full.Copy p e H g where
  keeps : Keeps R g
  axis : ∀ i, g (toSeedHull.point i) = e i
  reads : ∀ x : H, AE M {t | val (g x) t = val x.val (fill e id t)}

theorem compile_copy (h : SeedHull H) (t : Full.Placement p e) (a : Ready R H e) :
    ∃ g : H → I, Copy R p e H g := by
  obtain ⟨u,d,w⟩ := compile h a
  have v : Full.Frame p H (u ∘ Subtype.val) := by
    refine ⟨h,t.blocks,?_,?_,fun x => d.back t.blocks t.axis x.property⟩
    · intro φ x
      exact (d.diagram.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans
        (h.incl φ x)
    intro n x y
    exact (h.rows _ _ _).trans (d.diagram.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))
  have z (i : ℕ) : u (s i) = e i := by
    apply (eq_iff_ae _ _).mpr
    simpa only [Full.Thin.read,ite_self,id_eq] using d.reads i
  refine ⟨_,⟨v,t,?_,?_,?_⟩,fun i x => w i _ (fun j _ => (x j).property),z,fun x => d.eval _⟩
  · intro q r aq br
    refine ⟨fun b i => ?_,fun l x => d.commutes x.property aq br l⟩
    have y := b (h.point i)
    rw [h.act_point] at y
    change u (s (q i)) = shift M _ br (u (s i)) at y
    rwa [z,z] at y
  · exact fun i => congrArg RealizePair.slots (z i)
  intro q r aq br i j
  change shift M q aq (u (s i)) < shift M r br (u (s j)) ↔ _
  rw [z,z]

theorem simultaneous (R : ι → Extra Ω) (h : SeedHull H)
    (b : #H < gapSize M n) (d : #ι < gapSize M n) :
    ∃ A y, Row M n A y ∧ ∀ p, Layout n p → ∃ g : H → I, Copy R p (seat n y p) H g := by
  obtain ⟨A,l,m,w⟩ := controls R b d
  obtain ⟨y,z,t,u,k⟩ := chain l m
  have v : Row M n A y := ⟨z,t,u,k⟩
  refine ⟨A,y,v,fun p r => compile_copy h (placement v r) (w _ (placement v r).mono ?_)⟩
  exact fun i => hit v m _ _

theorem Copy.tail (v : Row M n A y) (h : Layout n p) (a : Copy R p (seat n y p) H g)
    (w : RealizePair.Spacing p) (d : StrictMono q) (t : ∀ i < n, q i = i) (x : H) :
    g (a.act (h.toBlocks.lift_strict w d) x) = shift M _ d (g x) :=
  (a.along _ d).mpr (along v h w d t) x

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.compile_copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.simultaneous
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.Copy.tail
