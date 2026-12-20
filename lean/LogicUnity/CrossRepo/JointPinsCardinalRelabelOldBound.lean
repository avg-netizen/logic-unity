import LogicUnity.CrossRepo.JointPinsCardinalRelabelLate

/-!
# No bounded agreement test and old input data isolate the literal extension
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
variable {L : Leveled} {l r : List ℕ} {n i j k q : ℕ} {f g : ℕ → ℕ}

variable {X H F : Set (IterUlt M)} {S : Set ℕ}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)
open Realization (Chart map_word map_axis)

variable (t₀ : Chart L B C z a w)
variable (e : Unary.Domain H) (t : Unary.Display H X B z)
variable (h : StrictMono f) (p : ∀ n, ¬Reindex.Tail f n)

def boundedOld (H : Set I) (B : EmbeddingAlgebra.{u,0} X) (h : StrictMono f)
    (x : X) (r : X → X) :=
  {b ∈ oldFiber H B h | ∀ y ≤ x, B.act b y = r y}

include t₀ e t p

theorem bounded_old (x : X) : #(boundedOld H B h x (run B w h)) = 𝔠 := by
  obtain ⟨j,d⟩ := RealizePair.seed_cofinal M x.val
  have m : x < κ j := d.trans_eq (t.axis j).symm
  have v : x < κ (j+2) := m.trans_le
    ((kappa_strictMono B z).monotone (Nat.le_add_right _ _))
  obtain ⟨i,r⟩ := (infinite_jumps h p).nonempty
  let u := of_jump r
  let a₀ := vary L h (fun _ => false) u j
  have b (y : late f j → Bool) : w (a₀ y).val ∈ boundedOld H B h x (run B w h) := by
    refine ⟨(old_fiber t₀ e t h u _).mpr (a₀ y).property,fun z q => ?_⟩
    let c := modify (fun _ => false) j y
    have g := perform_initial t₀ h c (q.trans_lt v) (fun i l => modify_low _ y l)
    rw [perform_eq (branch_closed L h c) (branch_ne L h c u)] at g
    exact g
  let g : (late f j → Bool) → boundedOld H B h x (run B w h) := fun y => ⟨_,b y⟩
  have q : Function.Injective g := fun _ _ d =>
    a₀.injective (Subtype.ext (w.injective (congrArg Subtype.val d)))
  have k := Cardinal.mk_le_of_injective q
  rw [modify_size j p h] at k
  have l : boundedOld H B h x (run B w h) ⊆ oldFiber H B h := fun _ d => d.1
  exact le_antisymm ((Cardinal.mk_le_mk_of_subset l).trans_eq (old_size t₀ e t h p)) k

theorem bounded_literal (s : Full.Matches Set.univ X B z) (x : X) :
    #({b : B.A | ∀ y : X, y.val ∈ H ∨ y ≤ x →
        (B.act b y).val = shift M f h y.val} : Set B.A) = 𝔠 := by
  rw [←bounded_old t₀ e t h p x]
  apply congrArg (fun T : Set B.A => #T)
  ext b
  constructor
  · exact fun r => ⟨fun _ d => r _ (.inl d),fun y d =>
      Subtype.ext ((r _ (.inr d)).trans (literal t₀ s h (all h) y).symm)⟩
  rintro ⟨r,u⟩ y (d|d)
  · exact r _ d
  rw [u y d,literal t₀ s h (all h)]

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.bounded_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.bounded_literal
