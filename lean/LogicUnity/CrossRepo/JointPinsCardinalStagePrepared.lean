import LogicUnity.CrossRepo.JointPinsCardinalStageTrace

/-!
# Old sets closed under both descriptions

Close the prescribed input under the atlas operations and its
decomposition into labels, together with the usual data for
reflection. All closure indices are countable.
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


structure Prepared (C : Atlas.Code A) (F : Set I) : Prop where
  natural : C.Natural
  smaller : PairSlots.Reflect F
  closed : hull A F ⊆ F
  labels : ∀ x ∈ F, ∀ i, C.labels x i ∈ F

theorem prepare (v : Ready A) (m : C.Natural) (l : ℵ₀ ≤ c) (a : #F ≤ c) :
    ∃ K : Set I, F ⊆ K ∧ #K ≤ c ∧ Prepared C K := by
  haveI := v.countable.to_subtype
  let op : ULift.{u} (ℕ ⊕ List ℕ) ⊕ ULift.{u} (List ℕ) ⊕ H ⊕ ULift.{u} ℕ →
      List I → List I → List I → List I :=
    Sum.elim (seedOp M) (Sum.elim (fun w L _ _ => L.map (PairSlots.retract M w.down))
      (Sum.elim (fun x L _ _ => [code A x L]) (fun i L _ _ => L.map (fun x => C.labels x i.down))))
  obtain ⟨K,e,b,t,w⟩ := native_hull (s 0) l (mk_le_aleph0.trans l) op a
  refine ⟨K,e,b,m,⟨⟨t,?_,?_⟩,?_⟩,closed_under ?_,?_⟩
  · intro n
    exact w (.inl ⟨.inl n⟩) [] [] [] (by simp) (by simp) (by simp) _ List.mem_cons_self
  · intro p h x u
    apply w (.inl ⟨.inr (Blocks.word x p)⟩) [x] [] [] (by simpa using u) (by simp) (by simp)
    simp [op,seedOp,Blocks.read_shift x h]
  · intro p h x u
    apply w (.inr (.inl ⟨Blocks.word x p⟩)) [shift M _ h x] [] []
      (by simpa using u) (by simp) (by simp)
    simp [op,PairSlots.retract_word x h]
  · intro x L u
    exact w (.inr (.inr (.inl x))) L [] [] u (by simp) (by simp) _ List.mem_cons_self
  intro x u i
  exact w (.inr (.inr (.inr ⟨i⟩))) [x] [] [] (by simpa using u) (by simp) (by simp)
    _ List.mem_cons_self

namespace Prepared
variable (l : Prepared C F)
include l

theorem good {x : I} (m : x ∈ F) : Good F (C.labels x) := ⟨C.mono _,l.labels _ m⟩

theorem whole : hull A F = F := Set.Subset.antisymm l.closed fun x h =>
  ⟨C.labels x,l.good h,C.term x,C.back x⟩

theorem subset (e : F ⊆ X) : F ⊆ hull A X := by
  exact (Set.Subset.refl F).trans (l.whole ▸ Expansion.subset A e)

theorem within (x : I) (j : ℕ) : slots (C.labels x j) ⊆ slots x := by
  intro i h
  by_contra k
  apply (absent _ i).mpr _ h
  exact (congrFun (l.natural (skipAt_mono (i+1)) x).2 j).symm.trans
    ((congrArg (fun z => C.labels z j) ((absent _ i).mp k)).trans
      (congrFun (l.natural (skipAt_mono i) x).2 j))

theorem read {x : H} (u : StrictMono w) (m : A.build x w ∈ F) (e : i ∈ slots x.val) :
    w i ∈ F := by
  obtain ⟨j,_,k⟩ := essential u (C.mono _) (C.back _).symm e
  exact k ▸ l.labels _ m j

end Prepared
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.prepare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Prepared.good
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Prepared.whole
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Prepared.subset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Prepared.within
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Prepared.read
