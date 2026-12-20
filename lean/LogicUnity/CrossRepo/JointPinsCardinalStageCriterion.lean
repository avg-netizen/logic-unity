import LogicUnity.CrossRepo.JointPinsCardinalStagePattern

/-!
# Universal criteria for the native and faithful problems

At every infinite support bound, including those above the size
of the measured order, the order tests on all small sets are
equivalent to the full native problem. The same equivalence holds
with faithfulness. The construction retains the prescribed omissions
on the whole carrier and forces every critical point into a fixed
copy of the ambient order.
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


def Marks (g : Ω → Ω) (B : EmbeddingAlgebra X) :=
  ∀ a, (B.crit a).val ∈ Set.range (Full.Thin.trim g : I → I)

def MarkedOn (g : Ω → Ω) (S : Set ℕ) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (K X : Set I) (B : EmbeddingAlgebra.{u,0} X) (L : ComposeLaws B) (z : B.A),
    F ⊆ K ∧ #X ≤ c ∧ Full.Pattern K X B z ∧ Laver B L ∧ Full.Matches S X B z ∧ Marks g B

def MarkedFaithful (g : Ω → Ω) (S : Set ℕ) (F : Set I) (c : Cardinal.{u}) :=
  ∃ (K X : Set I) (B : EmbeddingAlgebra.{u,0} X) (L : ComposeLaws B) (z : B.A),
    F ⊆ K ∧ #X ≤ c ∧ Full.Solution K X B L z ∧ Full.Matches S X B z ∧ Marks g B

def Every (S : Set ℕ) (c : Cardinal.{u}) (P : Set ℕ → Set I → Cardinal.{u} → Prop) :=
  ∀ F : Set I, #F ≤ c → P S F c

theorem MarkedOn.native (v : MarkedOn g S F c) : Full.NativeOn S F c := by
  obtain ⟨K,X,B,L,z,b,e,p,l,m,_⟩ := v
  exact ⟨K,X,B,L,z,b,e,p,l,m⟩

theorem MarkedFaithful.native (v : MarkedFaithful g S F c) : Full.FaithfulOn S F c := by
  obtain ⟨K,X,B,L,z,b,e,p,m,_⟩ := v
  exact ⟨K,X,B,L,z,b,e,p,m⟩

variable (d : Ready A) (t : Pointed A g) (m : C.Natural) (l : ℵ₀ ≤ c)
include d t m l

theorem marked_native (h : Every (M:=M) S c OrderOn) : Every (M:=M) S c (MarkedOn g) := by
  intro F a
  obtain ⟨K,e,b,w⟩ := prepare d m l a
  obtain ⟨X,B,L,z,r,v,y,q⟩ := h K b
  refine ⟨K,hull A X,algebra v.basis t B,operation v.basis t B L,z,e,
    count l ((le_aleph0_iff_set_countable.mpr d.countable).trans l) r,
    v.pattern w t L d,laws _ _ _ y,v.tracks t q,?_⟩
  exact fun a => ⟨(B.crit a).val,rfl⟩

theorem marked_faithful (h : Every (M:=M) S c OrderFaithful) :
    Every (M:=M) S c (MarkedFaithful g) := by
  intro F a
  obtain ⟨K,e,b,w⟩ := prepare d m l a
  obtain ⟨X,B,L,z,r,v,y,q,i⟩ := h K b
  refine ⟨K,hull A X,algebra v.basis t B,operation v.basis t B L,z,e,
    count l ((le_aleph0_iff_set_countable.mpr d.countable).trans l) r,
    v.solution w t L d y i,v.tracks t q,?_⟩
  exact fun a => ⟨(B.crit a).val,rfl⟩

omit d t m in
theorem native_iff : Every (M:=M) S c Full.NativeOn ↔ Every (M:=M) S c OrderOn := by
  obtain ⟨_,_,_,_,d,t,w⟩ := ready M
  exact ⟨fun h F a => necessary (h F a),
    fun h F a => (marked_native d t w.natural l h F a).native⟩

omit d t m in
theorem faithful_iff :
    Every (M:=M) S c Full.FaithfulOn ↔ Every (M:=M) S c OrderFaithful := by
  obtain ⟨_,_,_,_,d,t,w⟩ := ready M
  exact ⟨fun h F a => necessary_inj (h F a),
    fun h F a => (marked_faithful d t w.natural l h F a).native⟩

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.MarkedOn.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.MarkedFaithful.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.marked_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.marked_faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.native_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.faithful_iff
