import LogicUnity.CrossRepo.JointPinsWellorderIteration

/-!
# Every iteration contains the comparison, with equality at continuous limits
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

namespace ShiftIteration
variable (T : ShiftIteration z X α)

theorem add_read (p : State X) (x : X) :
    T.read (add z p x).1 (add z p x).2 = T.read p.1 p.2 := by
  rcases p with ⟨F,n⟩
  by_cases h : x ∈ F
  · rw [present _ h]
  rw [fresh _ h]
  exact T.splice h _

theorem grow_read (p : State X) (G : Finset X) :
    T.read (grow z G p).1 (grow z G p).2 = T.read p.1 p.2 := by
  induction G using Finset.induction_on with
  | empty => rw [empty]
  | insert x G _ ih => rw [insert_any,T.add_read,ih]

theorem leg : (levels z X).Unary T.read := by
  intro F G h n
  have e := T.grow_read (F,n) G
  rw [carry z h] at e
  exact e

noncomputable def embed : Position z X ↪o α := by
  refine OrderEmbedding.ofStrictMono T.leg.desc ?_
  intro a b l
  obtain ⟨F,i,j,rfl,rfl⟩ := (levels z X).together (levels z X) a b
  rw [Diagram.Unary.put,Diagram.Unary.put]
  exact T.increasing F ((level_strict z F).lt_iff_lt.mp l)

theorem embed_put (F : Finset X) (n : ℕ) :
    T.embed ((levels z X).put F n) = T.read F n := T.leg.put _ _

include T in
theorem wellFounded [WellFoundedLT α] : WellFounded (Less (X:=X) z) := by
  refine (precise z).mp ⟨?_⟩
  exact Subrelation.wf (fun {_ _} h => T.embed.strictMono h) (InvImage.wf T.embed wellFounded_lt)

variable [WellFoundedLT X] (c : T.Continuous)
include c

theorem built (x : X) {a : α} (h : a ∈ T.dom x) :
    ∃ (F : Finset X) (n : ℕ), (∀ y ∈ F, y < x) ∧ T.read F n = a := by
  induction x using (wellFounded_lt (α:=X)).induction generalizing a with
  | h x ih =>
    rcases (c.1 x a).mp h with ⟨n,rfl⟩|⟨y,l,b,p,rfl⟩
    · exact ⟨∅,n,by simp,T.nil n⟩
    obtain ⟨F,n,w,rfl⟩ := ih y l p
    refine ⟨insert y F,n,?_,T.append w n⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact l
    exact (w _ ht).trans l

theorem onto : Function.Surjective T.embed := by
  intro a
  rcases c.2 a with ⟨n,rfl⟩|⟨y,b,p,rfl⟩
  · exact ⟨(levels z X).put ∅ n,(T.embed_put _ _).trans (T.nil n)⟩
  obtain ⟨F,n,w,rfl⟩ := T.built c y p
  exact ⟨(levels z X).put (insert y F) n,(T.embed_put _ _).trans (T.append w n)⟩

noncomputable def identify (c : T.Continuous) : Position z X ≃o α :=
  { toEquiv := Equiv.ofBijective T.embed ⟨T.embed.injective,T.onto c⟩
    map_rel_iff' := T.embed.map_rel_iff' }

end ShiftIteration

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.embed_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.wellFounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.identify
