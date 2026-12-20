import LogicUnity.CrossRepo.JointPinsCardinalRelabelMultiplicity

/-!
# Continuum many arrows realizing exactly the same old shift on the entire old hull
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {X H F : Set (IterUlt M)} {S : Set ℕ}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)
open Realization (Chart map_word map_axis)

def oldFiber (H : Set I) (B : EmbeddingAlgebra.{u,0} X) (h : StrictMono f) : Set B.A :=
  {b | ∀ x : X, x.val ∈ H → (B.act b x).val = shift M f h x.val}

variable (t₀ : Chart L B C z a w)
variable (e : Unary.Domain H) (t : Unary.Display H X B z)
variable (h : StrictMono f)
include e t

theorem old_axis {b : B.A} (p : b ∈ oldFiber H B h) (i : ℕ) :
    B.act b (κ i) = κ (f i) := by
  have v : (κ i).val ∈ H := by rw [t.axis]; exact e.seeds _
  apply Subtype.ext
  rw [p _ v,t.axis,t.axis,shift_seed]

include t₀

theorem old_iff (b : B.A) :
    b ∈ oldFiber H B h ↔ Full.Pattern.Extends H B z b h :=
  ⟨fun v => ⟨old_axis e t h v,v⟩,And.right⟩

theorem old_fiber (u : f ≠ id) (c : Active L) :
    w c ∈ oldFiber H B h ↔ c ∈ fiber L f := by
  have y (i : ℕ) : B.act (w c) (κ i) = κ (f i) ↔
      c.val (kappa (RealizeClosedShifts.system L) (gen L) i) =
        kappa (RealizeClosedShifts.system L) (gen L) (f i) := by
    rw [←map_axis t₀,←map_axis t₀,← t₀.act,t₀.strict.injective.eq_iff]
  constructor
  · exact fun v i => (y i).mp (old_axis e t h v i)
  intro p x r
  have b := old_extend t₀ e t h u
  have d : B.act (w c) x = B.act (w (arrow L h u)) x :=
    (t.compare _ _ _ r).mpr fun i _ => ((y i).mpr (p i)).trans (b.1 i).symm
  rw [d,b.2 x r]

noncomputable def oldEquiv (u : f ≠ id) : fiber L f ≃ oldFiber H B h where
  toFun c := ⟨w c,(old_fiber t₀ e t h u _).mpr c.property⟩
  invFun b := ⟨w.symm b,(old_fiber t₀ e t h u _).mp (by rw [w.apply_symm_apply];exact b.property)⟩
  left_inv c := Subtype.ext (w.symm_apply_apply c)
  right_inv b := Subtype.ext (w.apply_symm_apply b)

theorem old_size (p : ∀ n, ¬Reindex.Tail f n) :
    #(oldFiber H B h) = 𝔠 := by
  obtain ⟨_,r⟩ := (infinite_jumps h p).nonempty
  exact (Cardinal.mk_congr (oldEquiv t₀ e t h (of_jump r))).symm.trans (fiber_size L h p)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_fiber
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.oldEquiv
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_size
