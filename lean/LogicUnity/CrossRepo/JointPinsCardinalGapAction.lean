import LogicUnity.CrossRepo.JointPinsCardinalGapSharp

/-!
# Expansions preserved by every action of the algebra

The copy carries the ground predicates from the smaller hull to
the whole carrier. The entry action is faithful. The critical
action is available under the bound at the later gap.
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


def Respects (R : ι → Extra Ω) {Y : Set I} (B : EmbeddingAlgebra.{u,0} Y) : Prop :=
  ∀ b : B.A, Keeps R (Subtype.val ∘ B.act b)

theorem pushed (w : Full.Frame p H g) (a : Keeps R g) (d : StrictMono q) :
    Keeps R (Subtype.val ∘ Full.push w.toSeedHull (Full.Source.chart w) d) := by
  let r := Full.Source.chart w
  intro i x
  let u := r.symm ∘ x
  have h : x = r ∘ u := funext fun j => (r.apply_symm_apply (x j)).symm
  have t : Full.push w.toSeedHull r d ∘ (r ∘ u) = r ∘ (w.act d ∘ u) :=
    funext fun j => Full.along _ _ d _
  have v := (a i u).symm.trans ((reindex d _ _).trans (a i (w.act d ∘ u)))
  change _ ↔ Direct.Holds _ (Subtype.val ∘ (Full.push w.toSeedHull r d ∘ x))
  rw [h,t]
  exact v

theorem respects (w : Full.Frame p H g) (a : Keeps R g) (D : EmbeddingAlgebra.{0,0} ℕ) :
    Respects R (Full.algebra w.toSeedHull (Full.Source.chart w) D) :=
  fun b => pushed w a (D.act_strictMono b)

def Realized (R : ι → Extra Ω) (T : Set I) (c : Cardinal.{u}) :=
  ∃ (H Y : Set I) (B : EmbeddingAlgebra.{u,0} Y) (C : ComposeLaws B) (z : B.A),
    T ⊆ H ∧ #Y ≤ c ∧ Pattern H Y B z ∧ Laver B C ∧ Respects R B

def Faithful (R : ι → Extra Ω) (T : Set I) (c : Cardinal.{u}) :=
  ∃ (H Y : Set I) (B : EmbeddingAlgebra.{u,0} Y) (C : ComposeLaws B) (z : B.A),
    T ⊆ H ∧ #Y ≤ c ∧ Solution H Y B C z ∧ Respects R B

variable (l : ℵ₀ ≤ c) (b : #F ≤ c)
include l b

theorem critical_realized (R : ι → Extra Ω) (d : c < gapSize M 2) (m : #ι < gapSize M 2) :
    FTotal ↔ Realized R F c := by
  constructor
  · intro t
    let L := leveled_of_F t
    obtain ⟨U,h,u,w,_,_,_,a⟩ := available R l d m F b
    obtain ⟨f,v⟩ := a _ (layout (kappa_strictMono _ _) (Full.at_zero L) (critical L))
    let B := Full.algebra w.toSeedHull (Full.Source.chart v.toFrame) (RealizeQiUniversality.initial L)
    let C := Full.composition w.toSeedHull (Full.Source.chart v.toFrame) _ (ops L)
    have k : Laver (RealizeQiUniversality.initial L) (ops L) := laver _
    exact ⟨U,_,B,C,root L,h,mk_range_le.trans u,Full.Source.pattern _ _ v.toFrame w,
      Full.laws _ _ _ k,respects v.toFrame v.keeps _⟩
  rintro ⟨_,_,_,_,_,_,_,p,_⟩
  exact p.forces

theorem entry_realized (R : ι → Extra Ω) (d : c < gapSize M 1) (m : #ι < gapSize M 1) :
    FTotal ↔ Faithful R F c := by
  constructor
  · intro t
    let L := leveled_of_F t
    obtain ⟨U,h,u,w,_,_,_,a⟩ := available R l d m F b
    obtain ⟨f,v⟩ := a _ (layout (Full.generator L).mono (Full.generator L).zero (entry L))
    let B := Full.algebra w.toSeedHull (Full.Source.chart v.toFrame) (system L)
    let C := Full.composition w.toSeedHull (Full.Source.chart v.toFrame) _ (compositions L)
    have j : Function.Injective B.act := Full.injective _ _ _ (fun _ _ e => Subtype.ext e)
    exact ⟨U,_,B,C,gen L,h,mk_range_le.trans u,
      ⟨Full.Source.pattern _ _ v.toFrame w,Full.laws _ _ _ (RealizeQiUniversality.laws L),j,
        fun a b => j.eq_iff.trans (free B (gen L) L a b)⟩,respects v.toFrame v.keeps _⟩
  rintro ⟨_,_,_,_,_,_,_,p,_⟩
  exact p.forces

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.pushed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.respects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.critical_realized
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.entry_realized
