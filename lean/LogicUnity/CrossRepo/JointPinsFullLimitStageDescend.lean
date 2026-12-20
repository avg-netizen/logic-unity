import LogicUnity.CrossRepo.JointPinsFullLimitStageSystem

/-!
Operations at a common stage

Any pair of points lives at a common finite stage. A function of the
pair that is invariant under transport has a unique descended value.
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
namespace Diagram
variable (s : Diagram X P) (r : Diagram X Q) (b : Diagram X R)

theorem together (p : s.Total) (q : r.Total) :
    ∃ F, ∃ a c, s.put F a = p ∧ r.put F c = q := by
  obtain ⟨F,i⟩ := s.eventually p
  obtain ⟨G,j⟩ := r.eventually q
  obtain ⟨a,u⟩ := i (F ∪ G) Finset.subset_union_left
  obtain ⟨c,v⟩ := j (F ∪ G) Finset.subset_union_right
  exact ⟨_,_,_,u,v⟩

theorem three (p : s.Total) (q : r.Total) (m : b.Total) :
    ∃ F, ∃ a c d, s.put F a = p ∧ r.put F c = q ∧ b.put F d = m := by
  obtain ⟨F,i⟩ := s.eventually p
  obtain ⟨G,j⟩ := r.eventually q
  obtain ⟨K,k⟩ := b.eventually m
  let J := F ∪ (G ∪ K)
  obtain ⟨a,u⟩ := i J Finset.subset_union_left
  obtain ⟨c,v⟩ := j J (Finset.subset_union_left.trans Finset.subset_union_right)
  obtain ⟨d,w⟩ := k J (Finset.subset_union_right.trans Finset.subset_union_right)
  exact ⟨_,_,_,_,u,v,w⟩

def Compatible (f : Finset X → P → Q → T) :=
  ∀ F G, F ⊆ G → ∀ a c, f G (s.send F G a) (r.send F G c) = f F a c

variable {s r} {f : Finset X → P → Q → T}

theorem Compatible.agree (h : Compatible s r f) {a a' : P} {c c' : Q}
    (u : s.put F a = s.put G a') (v : r.put F c = r.put G c') : f F a c = f G a' c' := by
  obtain ⟨K,i,j,e⟩ := s.eq_iff.mp u
  obtain ⟨L,l,m,t⟩ := r.eq_iff.mp v
  have eq := s.later (F,a) (G,a') i j e (G:=K ∪ L) Finset.subset_union_left
  have tq := r.later (F,c) (G,c') l m t (G:=K ∪ L) Finset.subset_union_right
  change s.send F _ a = s.send G _ a' at eq
  change r.send F _ c = r.send G _ c' at tq
  rw [←h F (K ∪ L) (i.trans Finset.subset_union_left),
    ←h G (K ∪ L) (j.trans Finset.subset_union_left),eq,tq]

theorem Compatible.unique (h : Compatible s r f) (x : s.Total) (y : r.Total) :
    ∃! t, ∀ F a c, s.put F a = x → r.put F c = y → f F a c = t := by
  obtain ⟨G,p,q,rfl,rfl⟩ := together s r x y
  exact ⟨f G p q,fun _ _ _ u v => h.agree u v,fun _ l => (l G p q rfl rfl).symm⟩

noncomputable def Compatible.desc (h : Compatible s r f) (x : s.Total) (y : r.Total) :=
  (h.unique x y).exists.choose

theorem Compatible.put (h : Compatible s r f) (F : Finset X) (a : P) (c : Q) :
    h.desc (s.put F a) (r.put F c) = f F a c :=
  ((h.unique _ _).exists.choose_spec F a c rfl rfl).symm

def Unary (s : Diagram X P) (f : Finset X → P → T) :=
  ∀ F G, F ⊆ G → ∀ a, f G (s.send F G a) = f F a

variable {g : Finset X → P → T}

theorem Unary.dup (h : s.Unary g) : s.Compatible s (fun F a _ => g F a) :=
  fun F G l a _ => h F G l a

noncomputable def Unary.desc (h : s.Unary g) (x : s.Total) := h.dup.desc x x

theorem Unary.put (h : s.Unary g) (F : Finset X) (a : P) :
    h.desc (s.put F a) = g F a := h.dup.put F a a

end Diagram

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.together
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.three
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.Compatible.agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.Compatible.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.Compatible.put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Diagram.Unary.put
