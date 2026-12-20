import LogicUnity.CrossRepo.JointPinsCardinalStagePins
import LogicUnity.CrossRepo.JointPinsFullReturn

/-!
# Testing only the underlying order action

The specified old set F need have no closure at all. A return
condition is required only in one direction. Every condition is
expressed using the order, the omission maps, the orbit, and equality
of values of maps on the finite support of a point.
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
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)

variable {S : Set ℕ}
open RealizeRestriction (TotalMap peel eventual_id)


structure Bare (F X : Set I) (B : EmbeddingAlgebra X) (z : B.A) : Prop where
  subset : F ⊆ X
  axis : ∀ i, (kappa B z i).val = s i
  moves : ∀ n (x : X), x.val ∈ F → (B.act (uWord B z n) x).val = omitSlot M n x.val
  back : ∀ a (x : X), x.val ∈ F → (B.act a x).val ∈ F →
    ∀ i ∈ slots x.val, B.act a (kappa B z i) ∈ Set.range (kappa B z)
  compare : ∀ a d (x : X), x.val ∈ F → (B.act a x = B.act d x ↔
    ∀ i ∈ slots x.val, B.act a (kappa B z i) = B.act d (kappa B z i))
  bounded : LocallyFinite (Set.range B.crit)

def OrderOn (S : Set ℕ) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (X : Set I) (B : EmbeddingAlgebra.{u,0} X) (L : ComposeLaws B) (z : B.A),
    #X ≤ c ∧ Bare F X B z ∧ Laver B L ∧ Full.Matches S X B z

def OrderFaithful (S : Set ℕ) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (X : Set I) (B : EmbeddingAlgebra.{u,0} X) (L : ComposeLaws B) (z : B.A),
    #X ≤ c ∧ Bare F X B z ∧ Laver B L ∧ Full.Matches S X B z ∧ Function.Injective B.act

theorem forget {B : EmbeddingAlgebra X} {z : B.A} (w : Full.Pattern K X B z)
    (l : F ⊆ K) : Bare F X B z :=
  ⟨l.trans w.subset,w.seeds,fun n x m => w.shifts n x (l m),
    fun a x m p => (w.test a x (l m)).mp (l p),
    fun a d x m => w.compare a d x (l m),w.bounded⟩

theorem necessary (t : Full.NativeOn S F c) : OrderOn S F c := by
  obtain ⟨K,X,B,L,z,e,b,v,l,r⟩ := t
  exact ⟨X,B,L,z,b,forget v e,l,r⟩

theorem necessary_inj (t : Full.FaithfulOn S F c) : OrderFaithful S F c := by
  obtain ⟨K,X,B,L,z,e,b,v,r⟩ := t
  exact ⟨X,B,L,z,b,forget v.toPattern e,v.laver,r,v.inj⟩

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Bare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.OrderOn
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.OrderFaithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.forget
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.necessary_inj
