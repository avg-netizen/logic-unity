import LogicUnity.CrossRepo.JointPinsWellorderApplication
import Mathlib.ModelTheory.ElementaryMaps

/-!
# The language one level up

A record bundles variables of five sorts. The relations read the old
tests on objects, name rank points and natural numbers, and evaluate
maps, sequences and bounded graph codes. There is no symbol for
application of a map to another map.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

universe v w
variable {κ : Type v} [LinearOrder κ] {M : Type w}

open FirstOrder FirstOrder.Language

namespace Horizon.Upper
variable {H : Horizon κ M}

structure Record (H : Horizon κ M) where
  obj : M
  level : κ
  arrow : H.Arrow
  seq : ℕ → κ
  num : ℕ

inductive Symbol (H : Horizon κ M) : ℕ → Type w where
  | test {n : ℕ} (R : (Fin n → M) → Prop) (h : H.Test R) : Symbol H n
  | same : Symbol H 2
  | point : Symbol H 2
  | num (n : ℕ) : Symbol H 1
  | slot : Symbol H 2
  | graph : Symbol H 2
  | image : Symbol H 3
  | hit : Symbol H 3

abbrev language (H : Horizon κ M) : Language := ⟨fun _ => Empty,Symbol H⟩

def Graph (a x : Record H) := H.Represents x.level x.obj a.arrow.val
def Image (a x y : Record H) :=
  index a.arrow x.level = y.level ∧ a.arrow.val x.obj = y.obj
def Hit (p q x : Record H) := index q.arrow (q.seq x.num) = p.seq x.num

instance recordStructure (H : Horizon κ M) : (language H).Structure (Record H) where
  funMap f _ := Empty.elim f
  RelMap s x := match s with
    | .test R _ => R (fun i => (x i).obj)
    | .same => (x 0).obj = (x 1).obj
    | .point => (x 0).obj = H.point (x 1).level
    | .num n => (x 0).num = n
    | .slot => (x 0).seq (x 1).num = (x 1).level
    | .graph => Graph (x 0) (x 1)
    | .image => Image (x 0) (x 1) (x 2)
    | .hit => Hit (x 0) (x 1) (x 2)

abbrev Lift (H : Horizon κ M) := Record H ↪ₑ[language H] Record H

variable (e : Lift H) (p : Record H)

def raw (x : M) := (e {p with obj := x}).obj

theorem raw_obj (x : Record H) : raw e p x.obj = (e x).obj :=
  (e.map_rel (.same) ![{p with obj := x.obj},x]).mpr rfl

theorem raw_point (x : Record H) : raw e p (H.point x.level) = H.point (e x).level :=
  (e.map_rel (.point) ![{p with obj := H.point x.level},x]).mpr rfl

theorem raw_test {n : ℕ} {R : (Fin n → M) → Prop} (t : H.Test R) (q : Fin n → M) :
    R q ↔ R (raw e p ∘ q) :=
  (e.map_rel (.test R t) (fun i => {p with obj := q i})).symm

theorem logical : H.Logical (raw e p) := by
  intro ι _ R t q
  cases t with
  | point => exact raw_test e p .point q
  | member => exact raw_test e p .member q
  | value => exact raw_test e p .value q
  | same => exact raw_test e p .same q
  | fixes => exact raw_test e p .fixes q
  | pass h => exact raw_test e p (.pass h) q

theorem moves (h : (e p).level ≠ p.level) : H.Moves (raw e p) :=
  ⟨p.level,fun w => h (H.point.injective ((raw_point e p p).symm.trans w))⟩

def extracted (h : (e p).level ≠ p.level) : H.Arrow := ⟨raw e p,logical e p,moves e p h⟩

variable (h : (e p).level ≠ p.level)

theorem on_levels (x : Record H) : index (extracted e p h) x.level = (e x).level :=
  H.point.injective ((point_index _ _).trans (raw_point e p x))

theorem num_fixed (x : Record H) : (e x).num = x.num :=
  (e.map_rel (.num x.num) ![x]).mpr rfl

theorem on_seq (x : Record H) (n : ℕ) :
    (e x).seq n = index (extracted e p h) (x.seq n) := by
  let t := {p with level := x.seq n, num := n}
  have a : (e x).seq (e t).num = (e t).level := (e.map_rel .slot ![x,t]).mpr rfl
  rw [num_fixed] at a
  exact a.trans (on_levels e p h t).symm

end Horizon.Upper

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.logical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.extracted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.on_levels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.on_seq
