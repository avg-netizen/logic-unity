import LogicUnity.CrossRepo.JointPinsWellorderSequence

/-!
# The all-orders comparison from a pure membership embedding

Let o be a limit and e a nonidentity elementary self-embedding of
(V_(o+1), ∈). Its restriction j to V_o is an arrow. At the image
parameters, j and its countable family of tests answer the root
question. Pulling this first-order statement back gives a root for
every prescribed sequence, hence the two well-order tests.

Only membership is named in the hypothesis. The algebra, rank levels,
test family and application map are constructed.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

def Answer (L G Q : Universe o) (a : Space o) :=
  ∃ D T, IsMap D ∧ Certificate L T D ∧ MovedLevel L D ∧
    SelfAction L D G ∧ SequenceCover L D Q a

theorem SigmaOne.answer (l g q : J) (a : I) :
    SigmaOne (o := o) (fun x y => Answer (y l) (y g) (y q) (x a)) := by
  unfold Answer
  apply SigmaOne.exSet
  apply SigmaOne.exSet
  apply SigmaOne.conj (.matrix (Form.isMap _))
  apply SigmaOne.conj (.matrix (Form.certificate _ _ _))
  apply SigmaOne.conj (.matrix (Form.movedLevel _ _))
  exact SigmaOne.conj (.matrix (Form.selfAction _ _ _)) (SigmaOne.sequenceCover _ _ _ _)

theorem Form.answer (l g q : J) (a : I) :
    FullForm (o := o) (fun x y => Answer (y l) (y g) (y q) (x a)) :=
  (SigmaOne.answer l g q a).full

open Horizon

namespace Reflection

variable (ho : IsSuccPrelimit o) (e : Reflection o) (h : MovesSet e)
variable (a : Space o) (q : ℕ → Set.Iio o)

include h in
theorem pull (a : Space o) (q : ℕ → Set.Iio o) :
    Answer (hierarchy o) (graph e.obj) (request ho a q) a := by
  let G := graph e.obj
  have c := codes_graph ho e.obj
  have transfer : Answer (hierarchy o) G (request ho a q) a ↔
      Answer (e.top (hierarchy o)) (e.top G) (e.top (request ho a q)) (e.obj a) :=
    e.equivalent (SigmaOne.answer (0 : Fin 3) 1 2 ()) (fun _ => a)
      ![hierarchy o,G,request ho a q]
  apply transfer.mpr
  rw [fixed_hierarchy]
  obtain ⟨T,t⟩ := witness ho a c (logical ho e)
  exact ⟨G,T,c.isMap,t,(c.moved ho).mpr (moves ho e h),self_image e c,
    sequence_image ho a q e c⟩

theorem roots (q : ℕ → Set.Iio o) :
    ∃ g : (horizon ho).Arrow, Horizon.dot g g = restriction ho e h ∧
      ∀ n, ∃ i, Horizon.index g i = q n := by
  obtain ⟨a,_⟩ := moves ho e h
  obtain ⟨D,T,m,t,v,r,b⟩ := pull ho e h (levels o a) q
  obtain ⟨f,d⟩ := m.codes
  let g : (horizon ho).Arrow := ⟨f,t.logical ho d,(d.moved ho).mp v⟩
  refine ⟨g,Subtype.ext ?_,b.range ho _ _ (g := g) d⟩
  exact (represented g g).unique (r.product ho (g := g) d (codes_graph ho e.obj))

theorem root_cover : RootCover (Horizon.algebra (horizon ho)) (restriction ho e h) := by
  intro S small
  rcases S.eq_empty_or_nonempty with z|z
  · subst S
    obtain ⟨i,_⟩ := moves ho e h
    obtain ⟨g,r,_⟩ := roots ho e h (fun _ => i)
    exact ⟨g,r,Set.empty_subset _⟩
  obtain ⟨q,t⟩ := small.exists_surjective z
  obtain ⟨g,r,w⟩ := roots ho e h (Subtype.val ∘ q)
  refine ⟨g,r,?_⟩
  intro x b
  obtain ⟨n,d⟩ := t ⟨x,b⟩
  obtain ⟨i,u⟩ := w n
  exact ⟨i,u.trans (congrArg Subtype.val d)⟩

include ho e h

theorem critical : Critical := (root_cover ho e h).critical

theorem tables : Tables := (root_cover ho e h).tables

end Reflection

variable (ho : IsSuccPrelimit o) (e : Elementary o) (h : MovesSet e)

include h in
theorem pull (a : Space o) (q : ℕ → Set.Iio o) :
    Answer (hierarchy o) (graph (low e)) (request ho a q) a :=
  (Reflection.ofElementary e).pull ho h a q

theorem roots (q : ℕ → Set.Iio o) :
    ∃ g : (horizon ho).Arrow, Horizon.dot g g = restriction ho e h ∧
      ∀ n, ∃ i, Horizon.index g i = q n :=
  (Reflection.ofElementary e).roots ho h q

theorem root_cover : RootCover (Horizon.algebra (horizon ho)) (restriction ho e h) :=
  (Reflection.ofElementary e).root_cover ho h

include ho e h

theorem critical : Critical := (root_cover ho e h).critical

theorem tables : Tables := (root_cover ho e h).tables

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.SigmaOne.answer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.answer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reflection.root_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reflection.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reflection.tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.roots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.root_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.tables
