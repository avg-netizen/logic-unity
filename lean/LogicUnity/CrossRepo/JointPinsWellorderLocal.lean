import LogicUnity.CrossRepo.JointPinsWellorderElementarity

/-!
# Cancelling on critical observations

Left cancellation is not part of the definition of an embedding algebra.
It holds after identifying arrows that have the same critical point in
every application context. Only the implication on observations is
needed, so we avoid forming a quotient.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

namespace Observation

inductive Context (A : Type w) where
  | hole
  | left (a : A) (k : Context A)
  | right (k : Context A) (a : A)

def Context.atArrow (B : EmbeddingAlgebra.{v,w} α) (x : B.A) : Context B.A → B.A
  | .hole => x
  | .left a k => B.app a (k.atArrow B x)
  | .right k a => B.app (k.atArrow B x) a

def Context.feed {A : Type w} (k : Context A) (x : Context A) : Context A :=
  match k with
  | .hole => x
  | .left a h => .left a (h.feed x)
  | .right h a => .right (h.feed x) a

def Context.translate (B : EmbeddingAlgebra.{v,w} α) (g : B.A) : Context B.A → Context B.A
  | .hole => .hole
  | .left a k => .left (B.app g a) (k.translate B g)
  | .right k a => .right (k.translate B g) (B.app g a)

theorem Context.feed_at (k x : Context B.A) (a : B.A) :
    (k.feed x).atArrow B a = k.atArrow B (x.atArrow B a) := by
  induction k <;> simp_all [feed,atArrow]

theorem Context.translate_at (k : Context B.A) (g a : B.A) :
    (k.translate B g).atArrow B (B.app g a) = B.app g (k.atArrow B a) := by
  induction k <;> simp_all only [translate,atArrow,←B.ld]

def Agree (B : EmbeddingAlgebra α) (a b : B.A) :=
  ∀ k : Context B.A, B.crit (k.atArrow B a) = B.crit (k.atArrow B b)

variable {a b c : B.A}

theorem Agree.point (h : Agree B a b) : B.crit a = B.crit b := h .hole

theorem Agree.context (h : Agree B a b) (x : Context B.A) :
    Agree B (x.atArrow B a) (x.atArrow B b) := by
  intro k
  rw [←Context.feed_at,←Context.feed_at]
  exact h _

theorem Agree.left (h : Agree B a b) (c : B.A) :
    Agree B (B.app c a) (B.app c b) := h.context (.left c .hole)

theorem Agree.right (h : Agree B a b) (c : B.A) :
    Agree B (B.app a c) (B.app b c) := h.context (.right .hole c)

theorem Agree.symm (h : Agree B a b) : Agree B b a := fun k => (h k).symm

theorem Agree.trans (h : Agree B a b) (v : Agree B b c) : Agree B a c :=
  fun k => (h k).trans (v k)

theorem Agree.square (h : Agree B a b) : Agree B (B.app a a) (B.app b b) :=
  (h.right a).trans (h.left b)

theorem Agree.at_point (h : Agree B a b) (c : B.A) : B.act a (B.crit c) = B.act b (B.crit c) :=
  (B.crit_app a c).symm.trans ((h.right c).point.trans (B.crit_app b c))

theorem Agree.cancel (h : Agree B (B.app g a) (B.app g b)) : Agree B a b := by
  intro k
  have q := h (k.translate B g)
  rw [Context.translate_at,Context.translate_at,B.crit_app,B.crit_app] at q
  exact (B.act_strictMono _).injective q

theorem Agree.terms (h : Agree B a b) (t : LTerm) : Agree B (term B a t) (term B b t) := by
  induction t with
  | gen => exact h
  | dot s t u v => exact (u.right (term B a t)).trans (v.left (term B b s))

end Observation

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Observation.Agree.square
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Observation.Agree.at_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Observation.Agree.cancel
