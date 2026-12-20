import LogicUnity.CrossRepo.JointPinsCardinalStagePrepared

/-!
# The lifted algebra passes both finite support tests

The support of an old point is the union of the supports of its
essential labels. Every label used in the chosen description has
support contained in that of the old point, including unused labels.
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
variable {H : Set (IterUlt M)} {D : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)

variable {S : Set ℕ}
open RealizeRestriction (TotalMap peel eventual_id)

variable {B : EmbeddingAlgebra.{u,v} X} {z : B.A}

namespace Bare
variable (v : Bare F X B z) (l : Prepared C F) (t : Pointed A g) (L : ComposeLaws B)
local notation "Y" => hull A X
local notation "U" => algebra v.basis t B


include v l

theorem labels {x : I} (m : x ∈ F) : Good X (C.labels x) :=
  (l.good m).mono v.subset

theorem dependencies {x : I} (m : x ∈ F) (i : ℕ) :
    i ∈ slots x ↔ ∃ j ∈ slots (C.term x).val, i ∈ slots (C.labels x j) := by
  have e := Expansion.dependencies A (v.labels l m).1 (C.term x) i
  rwa [C.back] at e

theorem action (a : B.A) (x : Y) (m : x.val ∈ F) :
    ((U).act a x).val = A.build (C.term x.val) (raw B a ∘ C.labels x.val) := by
  have e : column A (v.labels l m) (C.term x.val) = x := Subtype.ext (C.back _)
  exact congrArg Subtype.val ((congrArg (act A (acts B a)) e.symm).trans
    (along v.basis (acts B a) _ _))

theorem same (a d : B.A) (x : Y) (m : x.val ∈ F) :
    (U).act a x = (U).act d x ↔
      ∀ i ∈ slots x.val, (U).act a (kappa U z i) = (U).act d (kappa U z i) := by
  have u := v.labels l m
  rw [Subtype.ext_iff,v.action l,v.action l,
    Expansion.compare _ _ ((acts B a).good u).1 ((acts B d).good u).1]
  · simp only [through,(mark_mono v.basis t).injective.eq_iff]
    have e (j : ℕ) :
        raw B a (C.labels x.val j) = raw B d (C.labels x.val j) ↔
        ∀ i ∈ slots (C.labels x.val j), B.act a (kappa B z i) = B.act d (kappa B z i) := by
      let y : X := ⟨_,u.2 j⟩
      exact (show _ ↔ B.act a y = B.act d y by
        rw [on_X B a y,on_X B d y,Subtype.ext_iff]).trans
        (v.compare _ _ y (l.labels _ m j))
    constructor
    · intro h i k
      obtain ⟨j,p,q⟩ := (v.dependencies l m i).mp k
      exact (e j).mp (h j p) i q
    exact fun h j _ => (e j).mpr fun i k => h i (l.within _ j k)
  all_goals exact m

include L in
theorem returns (a : B.A) (x : Y) (m : x.val ∈ F) :
    ((U).act a x).val ∈ F ↔
      ∀ i ∈ slots x.val, (U).act a (kappa U z i) ∈ Set.range (kappa U z) := by
  have u := v.labels l m
  rw [v.action l t a x m]
  simp only [in_axis]
  constructor
  · intro h i k
    obtain ⟨j,p,q⟩ := (v.dependencies l m i).mp k
    have r := l.read ((acts B a).good u).1 h p
    let y : X := ⟨_,u.2 j⟩
    have k : (B.act a y).val ∈ F := (on_X B a y) ▸ r
    exact v.back a y (l.labels _ m j) k i q
  intro h
  apply l.closed
  refine ⟨_,⟨((acts B a).good u).1,?_⟩,_,rfl⟩
  intro j
  let y : X := ⟨_,u.2 j⟩
  change raw B a y.val ∈ F
  rw [on_X]
  exact (v.test l.smaller L a y (l.labels _ m j)).mpr
    (fun i k => h i (l.within _ j k))

end Bare
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.labels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.dependencies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare.returns
