import LogicUnity.CrossRepo.JointPinsFullLimitStageCriterion

/-!
# Comparing the actual right products by roots with the slot order

Fix a model of the root equations. At a finite set F, a table entry
records both an arrow on the dyadic ladder of r(F) and the bound b at
which its activity is checked. Adding coordinates keeps both of these
objects fixed. Right multiplication by the new root moves down by one
entry whenever the original arrow is active.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


def Reading (B : EmbeddingAlgebra α) (r : Finset X → B.A) (p : State X)
    (a : B.A) (b : α) : Prop :=
  ∃ (n : ℕ) (t : LTerm), p.2 = mark n t ∧ a = term B (r p.1) t ∧ b = gamma B (r p.1) n

def height (B : EmbeddingAlgebra α) (r : Finset X → B.A) (p : State X) :=
  gamma B (r p.1) (level p.2)

omit [LinearOrder X] in
theorem Reading.height (h : Reading B r p a b) : Stages.height B r p = b := by
  obtain ⟨n,t,e,_,c⟩ := h
  rw [Stages.height,e,level_mark,c]

omit [LinearOrder X] in
theorem reading_exists (B : EmbeddingAlgebra α) (r : Finset X → B.A) (p : State X) :
    ∃ a, Reading B r p a (height B r p) :=
  ⟨_,_,_,(encode p.2).symm,rfl,rfl⟩

variable (v : Roots B r)
include v

theorem Reading.add (h : Reading B r p a b) (x : X) :
    Reading B r (Limit.add (D:=Dₛ) zₛ p x) a b := by
  rcases p with ⟨F,i⟩
  by_cases u : x ∈ F
  · rwa [present _ u]
  obtain ⟨n,t,e,m,c⟩ := h
  change i = mark n t at e
  change a = term B (r F) t at m
  change b = gamma B (r F) n at c
  subst i
  rw [fresh _ u,read_slot,move_mark]
  refine ⟨_,_,rfl,?_,?_⟩
  · change a = term B (r (insert x F)) (.dot (uL (pos F x)) t)
    rw [m,v F x u,term_left,term,u_eval]
  · rw [c,v.fresh_gamma L u,read_critical]

theorem Reading.grow (h : Reading B r p a b) (G : Finset X) :
    Reading B r (Limit.grow (D:=Dₛ) zₛ G p) a b := by
  induction G using Finset.induction_on with
  | empty => rwa [empty]
  | insert x G _ ih =>
    rw [insert_any]
    exact Reading.add L v ih _

theorem height_grow (p : State X) (G : Finset X) :
    height B r (grow (D:=Dₛ) zₛ G p) = height B r p := by
  obtain ⟨_,h⟩ := reading_exists B r p
  exact (Reading.grow L v h G).height

theorem height_le (h : Less (D:=Dₛ) zₛ p q) : height B r p ≤ height B r q := by
  let K := p.1 ∪ q.1
  let x := grow (D:=Dₛ) zₛ K p
  let y := grow (D:=Dₛ) zₛ K q
  have e : x.1 = y.1 := by
    dsimp only [x,y]
    rw [support,support,Finset.union_eq_left.mpr (show p.1 ⊆ K from Finset.subset_union_left),
      Finset.union_eq_left.mpr (show q.1 ⊆ K from Finset.subset_union_right)]
  rw [← height_grow L v p K,← height_grow L v q K]
  change gamma B (r x.1) (level x.2) ≤ gamma B (r y.1) (level y.2)
  rw [e]
  apply (strict B _).monotone
  have d : x.2 < y.2 := h
  rw [← encode x.2,← encode y.2,mark_lt] at d
  exact d.elim (·.le) (fun w => w.1.le)

omit v [LinearOrder X] in
theorem Reading.tick (h : Reading B r p a b) (l : B.crit a < b) :
    ∃ i < p.2, Reading B r (p.1,i) (B.app a (r p.1)) b := by
  obtain ⟨n,t,e,m,c⟩ := h
  rw [m,c] at l
  have t₀ := (evalL_range n t).2
  have t₁ := lt_of_le_of_ne t₀ (mt (at_top B (r p.1) n t).mp l.not_ge)
  refine ⟨mark n (.dot t .gen),?_,n,.dot t .gen,rfl,?_,c⟩
  · rw [e,mark_lt]
    refine .inr ⟨rfl,?_⟩
    change evalL n t < Proofs.III25.value (2^n) (evalL n t) 1
    rw [(Proofs.III25.value_source _).first (evalL_range n t).1 t₁]
    exact Nat.lt_succ_self _
  · rw [m]
    rfl

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reading.grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.height_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reading.tick
