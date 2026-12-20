import LogicUnity.CrossRepo.JointPinsCardinalRelabelProduct

/-!
# Exact recognition of literal increasing shifts on matched carriers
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

def Gives (B : EmbeddingAlgebra.{u,0} X) (b : B.A) (h : StrictMono f) :=
  ∀ x : X, (B.act b x).val = shift M f h x.val

def Literal (B : EmbeddingAlgebra.{u,0} X) (b : B.A) :=
  ∃ f, ∃ h : StrictMono f, Gives B b h

theorem gives_ne {b : B.A} {h : StrictMono f} (y : Gives B b h) : f ≠ id := by
  rintro rfl
  have q := y (B.crit b)
  rw [shift_id] at q
  exact (B.crit_lt b).ne' (Subtype.ext q)

variable (t₀ : Chart L B C z a w)
include t₀

theorem gives (t : Full.Matches S X B z) (h : StrictMono f) (u : f ≠ id)
    (p : Generated S f) : Gives B (w (arrow L h u)) h :=
  fun x => by rw [←run_eq h u]; exact literal t₀ t h p x

theorem unique_given {b c : B.A} {h : StrictMono f} (r : Gives B b h) (s : Gives B c h) : b = c :=
  action_injective t₀ (funext fun x => Subtype.ext ((r x).trans (s x).symm))

theorem universal (t : Full.Matches S X B z)
    (h : StrictMono f) (u : f ≠ id) (p : Generated S f) :
    ∃! b, Gives B b h := by
  have r := gives t₀ t h u p
  exact ⟨_,r,fun _ s => unique_given t₀ s r⟩

theorem all_given (t : Full.Matches Set.univ X B z)
    (h : StrictMono f) (u : f ≠ id) :
    ∃! b, Gives B b h :=
  universal t₀ t h u (all h)

theorem literal_criterion (t : Full.Matches Set.univ X B z) (b : B.A) :
    Literal B b ↔ Lifted L (w.symm b).val := by
  constructor
  · rintro ⟨f,h,r⟩
    let u := gives_ne r
    have s := unique_given t₀ r (gives t₀ t h u (all h))
    refine ⟨_,h,?_⟩
    rw [s,w.symm_apply_apply]
    rfl
  rintro ⟨f,h,r⟩
  have u : f ≠ id := fun p => (first_cut (w.symm b)).2.ne' <|
    congrFun (r.symm.trans ((id_iff L h).mpr p)) _
  have q : arrow L h u = w.symm b := Subtype.ext r
  have m := gives t₀ t h u (all h)
  rw [q,w.apply_symm_apply] at m
  exact ⟨_,h,m⟩

theorem product_literal (t : Full.Matches Set.univ X B z)
    (h : StrictMono f) (u : f ≠ id) (k : StrictMono g) (v : g ≠ id)
    (d : ∀ i < n, g i = i) (m : n < g n) :
    Literal B (B.app (w (arrow L h u)) (w (arrow L k v))) ↔ Reindex.Tail f n := by
  rw [literal_criterion t₀ t,←t₀.app,w.symm_apply_apply]
  exact (criterion L h k d m).1

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.gives_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.gives
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.unique_given
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.universal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.all_given
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.literal_criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_literal
