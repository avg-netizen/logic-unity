import LogicUnity.CrossRepo.JointPinsWellorderAdaptive

/-!
# The bounded root-step test is independent of the model

Use an orbit index j of the empty root as bound. The same term can be
read in both models at any larger support. Its activity at the bound is
independent of the model. Thus even the well-foundedness test at that
one bound transfers, with no hypothesis on the height of either model.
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


universe v' w'
variable {β : Type v'} [LinearOrder β] [WellFoundedLT β]
variable {C : EmbeddingAlgebra.{v',w'} β} {s : Finset X → C.A}
variable (v : Roots B r) (w : Roots C s)
include v w

theorem same_name (h : F ⊆ G) (t : LTerm) :
    ∃ u, term B (r F) t = term B (r G) u ∧ term C (s F) t = term C (s G) u := by
  suffices ∀ K : Finset X, ∃ u, term B (r F) t = term B (r (K ∪ F)) u ∧
      term C (s F) t = term C (s (K ∪ F)) u by
    simpa only [Finset.union_eq_left.mpr h] using this G
  intro K
  induction K using Finset.induction_on with
  | empty => exact ⟨t,by simp⟩
  | insert a K _ ih =>
    rw [Finset.insert_union]
    by_cases e : a ∈ K ∪ F
    · rwa [Finset.insert_eq_of_mem e]
    obtain ⟨u,y,z⟩ := ih
    refine ⟨.dot (uL (pos (K ∪ F) a)) u,?_,?_⟩
    · rw [y,v _ _ e,term_left,term,u_eval]
    rw [z,w _ _ e,term_left,term,u_eval]

omit w in
theorem at_orbit (F : Finset X) (t : LTerm) (j : ℕ) :
    B.crit (term B (r F) t) < kappa B (r ∅) j ↔
      sig L t < sig L (uL (F.card+j)) := by
  rw [←crit_uWord,v.orbit j F,←u_eval,identifies B _ L,identifies B _ L,
      (strict _ _).lt_iff_lt]

def OrbitWF (B : EmbeddingAlgebra α) (r : Finset X → B.A) (j : ℕ) :=
  WellFounded (RootStep B r (kappa B (r ∅) j))

include L

theorem orbit_transfer {j : ℕ} (h : OrbitWF C s j) : OrbitWF B r j := by
  let R := RootStep B r (kappa B (r ∅) j)
  have main (y : Finset X × C.A) : ∀ t, y.2 = term C (s y.1) t →
      Acc R (y.1,term B (r y.1) t) := by
    induction y using WellFounded.induction h with
    | h y ih =>
      intro t d
      constructor
      rintro ⟨G,x⟩ ⟨e,_,l,a⟩
      change y.1 ⊆ G at e
      change B.crit (term B (r y.1) t) < kappa B (r ∅) j at l
      change x = B.app (term B (r y.1) t) (r G) at a
      subst x
      have z : C.crit y.2 < kappa C (s ∅) j := by
        rw [d,at_orbit L w]
        exact (at_orbit L v _ _ _).mp l
      obtain ⟨u,m,b⟩ := same_name v w e t
      have p := ih (G,C.app y.2 (s G)) ⟨e,⟨t,d⟩,z,rfl⟩ (.dot u .gen)
        (by change C.app y.2 _ = _;rw [d,b];rfl)
      rw [m]
      exact p
  refine ⟨fun ⟨F,a⟩ => ?_⟩
  by_cases e : ∃ t, a = term B (r F) t
  · obtain ⟨t,rfl⟩ := e
    exact main (F,term C (s F) t) t rfl
  exact .intro _ fun _ u => (e u.2.1).elim

theorem orbit_invariant (j : ℕ) : OrbitWF B r j ↔ OrbitWF C s j :=
  ⟨orbit_transfer L w v,orbit_transfer L v w⟩

omit w v [LinearOrder X] in
theorem escape_from_orbits (h : ∀ j, OrbitWF B r j)
    (cof : ∀ x, ∃ n, x < gamma B (r ∅) n) : Escapes B r := by
  intro b
  obtain ⟨j,_,m⟩ := orbit_above L (r ∅) cof b 0
  rw [crit_uWord] at m
  exact ⟨fun y => root_lower m.le (WellFounded.apply (h j) y)⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.at_orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.orbit_invariant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.escape_from_orbits
