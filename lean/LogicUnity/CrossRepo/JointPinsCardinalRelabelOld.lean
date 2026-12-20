import LogicUnity.CrossRepo.JointPinsCardinalRelabelChart

/-!
# Every increasing map acts literally on the old part

The theorem includes maps that are not eventually translations.
It needs no global omission agreement on the enlarged carrier.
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

theorem display (t : Full.Pattern H X B z) : Unary.Display H X B z :=
  ⟨Expansion.forget t (Set.Subset.refl _),t.test⟩

theorem domain (t : Full.Pattern H X B z) : Unary.Domain H :=
  ⟨t.smaller.seeds,t.smaller.maps,t.smaller.reflects⟩

theorem old_path (d : Unary.Domain H) (t : Unary.Display H X B z)
    (l : List ℕ) {x : X} (u : x.val ∈ H) :
    (path B z l x).val = shift M _ (strict l) x.val := by
  induction l with
  | nil => exact (shift_id M _).symm
  | cons i l e =>
    have y : (path B z l x).val ∈ H := e.symm ▸ d.maps (strict l) u
    rw [path,Function.comp_apply]
    exact (t.moves i _ y).trans ((congrArg (omitSlot M i) e).trans
      (shift_comp M _ _ (skipAt_mono i) (strict l) x.val).symm)

theorem old_run (m : Chart L B C z a w) (d : Unary.Domain H) (t : Unary.Display H X B z)
    (h : StrictMono f) {x : X} (u : x.val ∈ H) :
    (run B w h x).val = shift M _ h x.val := by
  obtain ⟨n,b⟩ := RealizePair.seed_cofinal M x.val
  have e : x < κ n := b.trans_eq (t.axis n).symm
  rw [run_at m h (l:=word h n) (fun _ v => match_word h v.le) e, old_path d t _ u]
  exact (RealizePair.slot_agree _ _ _).mpr fun i v =>
    match_word h ((RealizePair.slots_below _ _).mp b i v).le

theorem old_extend (m : Chart L B C z a w) (d : Unary.Domain H)
    (t : Unary.Display H X B z) (h : StrictMono f) (u : f ≠ id) :
    Full.Pattern.Extends H B z (w (arrow L h u)) h :=
  ⟨point m h u,fun _ y => by rw [←run_eq h u]; exact old_run m d t h y⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.display
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_path
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.old_extend
