import LogicUnity.CrossRepo.JointPinsCardinalGapAction

/-!
# A sharp expanded threshold for actual native algebras

The product of the first two orbit words forces a level-two
expanded solution, even for algebras built by other methods.
The same binary relation that tests copies suffices here.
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

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full (Pattern Frame Solution NativeOn FaithfulOn Matches)
variable {Y : Set (IterUlt M)} {B : EmbeddingAlgebra.{u,0} Y} {z : B.A}

theorem extend_expanded (v : PairSlots.Reflect H) (f : H → I)
    (d : Elementary f) (r : ∀ n (x y : ℕ → H), E n x y ↔ E n (f ∘ x) (f ∘ y))
    (q : ∀ z : H, f (v.act skipSecond_strict z) = kShift M (up M z.val)) :
    Keeps R f → Expanded 2 R H := by
  intro t
  classical
  haveI : Nonempty I := ⟨seed (M:=M) 0⟩
  let g (p : I) := if m : p ∈ H then f ⟨p,m⟩ else
    kShift M (up M (Function.invFun (kShift M) p))
  have a (p : H) : g p.val = f p := dif_pos p.property
  refine ⟨g,(suborder_iff v).mpr ?_,?_,preserves v.toSeedHull t a⟩
  · have e : g ∘ (Subtype.val : H → I) = f := funext a
    exact ⟨by rw [e]; exact d,fun n x y => by
      change E n x y ↔ E n ((g ∘ Subtype.val) ∘ x) ((g ∘ Subtype.val) ∘ y)
      rw [e]
      exact r n x y⟩
  intro z
  rw [Direct.two]
  by_cases h : kShift M z ∈ H
  · let x : H := ⟨z,v.reflects skipSecond_strict z h⟩
    exact (a (v.act skipSecond_strict x)).trans (q x)
  simp only [g,dif_neg h,Function.leftInverse_invFun (skip_mover M).mono.injective z]

theorem expanded_pattern {A : Set I} {B : EmbeddingAlgebra.{u,0} A} {z : B.A}
    (w : Full.Pattern H A B z) (u : Respects R B) : Expanded 2 R H := by
  let e : H → A := Set.inclusion w.subset
  let v := w.smaller
  let J := uWord B z 0
  let K := uWord B z 1
  let W := B.app K J
  have je (x : H) : B.act J (e x) = e (v.act succ_strict x) :=
    Subtype.ext ((w.shifts 0 (e x) x.property).trans (congrFun (PairSlots.old_zero M) _))
  have ke (x : H) : B.act K (e x) = e (v.act skipSecond_strict x) :=
    Subtype.ext ((w.shifts 1 (e x) x.property).trans (congrFun (PairSlots.old_one M) _))
  have iv : Elementary e := fun φ x =>
    (w.carrier.incl φ (e ∘ x)).symm.trans (v.incl φ x)
  refine extend_expanded v (Subtype.val ∘ B.act W ∘ e)
    (w.carrier.incl.comp ((w.elem W).comp iv)) ?_ ?_ (fun i x => u W i (e ∘ x))
  · intro n x y
    exact (v.rows n x y).trans ((w.carrier.pins _ (e ∘ x) (e ∘ y)).symm.trans
      ((w.signed W _ _ _).trans (w.carrier.pins _ _ _)))
  intro x
  change (B.act (B.app K J) (e (v.act skipSecond_strict x))).val = _
  rw [←ke,B.act_app,je,ke]
  rfl

theorem expanded_input (h : Realized R F c) : Expanded 2 R F := by
  obtain ⟨_,_,_,_,_,v,_,w,_,u⟩ := h
  obtain ⟨r,t,k,j⟩ := expanded_pattern w u
  exact ⟨r,t.restrict v,k,fun i x y => j i x fun a b => v (y a b)⟩

theorem criterion (C : Coding Ω) (M : NormalMeasure Ω) (l : ℵ₀ ≤ c) :
    (∀ F : Set (IterUlt M), #F ≤ c → Realized C.one F c) ↔ FTotal ∧ c < gapSize M 2 := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,_,w,_⟩ := h ∅ (by simp)
    exact ⟨w.forces,C.sharp.mpr (fun F b => expanded_input (h F b))⟩
  exact fun t F b => (critical_realized l b C.one t.2 (small_one M 2)).mp t.1

theorem universal (M : NormalMeasure Ω) (l : ℵ₀ ≤ c) :
    (∀ ι : Type u, ∀ R : ι → Extra Ω, #ι ≤ c → ∀ F : Set (IterUlt M), #F ≤ c →
      Realized R F c) ↔ FTotal ∧ c < gapSize M 2 := by
  refine ⟨fun h => ?_,fun t _ R a _ b => (critical_realized l b R t.2 (a.trans_lt t.2)).mp t.1⟩
  obtain ⟨C⟩ := coding (M:=M)
  exact (Wide.criterion C M l).mp (h _ C.one (mk_le_aleph0.trans l))

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.extend_expanded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.expanded_pattern
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.expanded_input
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.universal
