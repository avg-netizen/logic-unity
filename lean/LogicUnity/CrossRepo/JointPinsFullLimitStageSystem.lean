import LogicUnity.CrossRepo.JointPinsFullLimitPred

/-!
Directed comparison over the finite subsets of an order

Equality may be witnessed at any common future stage. No hypothesis
of injectivity is needed to form the limit or to descend operations.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}

structure Diagram (X : Type) [LinearOrder X] (P : Type u₀) where
  send : Finset X → Finset X → P → P
  self (F : Finset X) (x : P) : send F F x = x
  twice {F G K : Finset X} : F ⊆ G → G ⊆ K → ∀ x, send G K (send F G x) = send F K x

namespace Diagram
variable (s : Diagram X P)

def Match (p q : Finset X × P) :=
  ∃ K, p.1 ⊆ K ∧ q.1 ⊆ K ∧ s.send p.1 K p.2 = s.send q.1 K q.2

theorem later (p q : Finset X × P) (j : p.1 ⊆ F) (k : q.1 ⊆ F)
    (h : s.send p.1 F p.2 = s.send q.1 F q.2) (l : F ⊆ G) :
    s.send p.1 G p.2 = s.send q.1 G q.2 := by
  rw [←s.twice j l,h,s.twice k l]

theorem match_trans (p q r : Finset X × P) (h : s.Match p q) (k : s.Match q r) :
    s.Match p r := by
  obtain ⟨F,i,j,u⟩ := h
  obtain ⟨G,l,m,v⟩ := k
  exact ⟨F ∪ G,i.trans Finset.subset_union_left,m.trans Finset.subset_union_right,
    (s.later p q i j u Finset.subset_union_left).trans
      (s.later q r l m v Finset.subset_union_right)⟩

def relation : Setoid (Finset X × P) where
  r := s.Match
  iseqv := ⟨fun p => ⟨_,Finset.Subset.refl _,Finset.Subset.refl _,rfl⟩,
    by rintro _ _ ⟨K,i,j,u⟩;exact ⟨K,j,i,u.symm⟩,s.match_trans _ _ _⟩

def Total := Quotient s.relation

def put (F : Finset X) (x : P) : s.Total := Quotient.mk s.relation (F,x)

theorem eq_iff {p q : P} : s.put F p = s.put G q ↔
    ∃ K, F ⊆ K ∧ G ⊆ K ∧ s.send F K p = s.send G K q := Quotient.eq (r:=s.relation)

theorem move (l : F ⊆ G) (x : P) : s.put G (s.send F G x) = s.put F x :=
  s.eq_iff.mpr ⟨G,Finset.Subset.refl _,l,s.self _ _⟩

theorem full (x : s.Total) : ∃ F p, s.put F p = x :=
  Quotient.inductionOn x fun p => ⟨p.1,p.2,rfl⟩

theorem eventually (x : s.Total) : ∃ F, ∀ G, F ⊆ G → ∃ p, s.put G p = x := by
  obtain ⟨F,p,rfl⟩ := s.full x
  exact ⟨F,fun _ l => ⟨_,s.move l _⟩⟩

def Cancel : Prop := ∀ F G, F ⊆ G → Function.Injective (s.send F G)

theorem injective (h : s.Cancel) (F : Finset X) : Function.Injective (s.put F) := by
  intro p q e
  obtain ⟨G,l,_,u⟩ := s.eq_iff.mp e
  exact h _ _ l u

theorem eq_at (h : s.Cancel) (l : F ⊆ K) (m : G ⊆ K) (p q : P) :
    s.put F p = s.put G q ↔ s.send F K p = s.send G K q := by
  rw [←s.move l,←s.move m,(s.injective h _).eq_iff]

end Diagram

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.match_trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.eq_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.eventually
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.eq_at
