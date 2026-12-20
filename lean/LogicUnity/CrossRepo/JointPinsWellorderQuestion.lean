import LogicUnity.CrossRepo.JointPinsWellorderLanguage

/-!
# One existential-universal formula for the required witnesses

Given a parameter record p, choose a map and sequence in a record q.
The universal variables range over codes x and their possible images y.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

universe v w
variable {κ : Type v} [LinearOrder κ] {M : Type w}

open FirstOrder FirstOrder.Language

namespace Horizon.Upper
variable {H : Horizon κ M}

def Matrix (p q x y : Record H) : Prop :=
  (Graph q x ∧ Image q x y → Graph p y) ∧ Hit p q x

def Answers (p : Record H) : Prop := ∃ q, ∀ x y, Matrix p q x y

variable (H) in
def matrix : (language H).Formula ((Unit ⊕ Unit) ⊕ Fin 2) :=
  let p : (language H).Term ((Unit ⊕ Unit) ⊕ Fin 2) := .var (.inl (.inl ()))
  let q : (language H).Term ((Unit ⊕ Unit) ⊕ Fin 2) := .var (.inl (.inr ()))
  let x : (language H).Term ((Unit ⊕ Unit) ⊕ Fin 2) := .var (.inr 0)
  let y : (language H).Term ((Unit ⊕ Unit) ⊕ Fin 2) := .var (.inr 1)
  ((Relations.formula (L := language H) (Symbol.graph (H := H)) ![q,x] ⊓
    Relations.formula (L := language H) (Symbol.image (H := H)) ![q,x,y]).imp
    (Relations.formula (L := language H) (Symbol.graph (H := H)) ![p,y])) ⊓
    Relations.formula (L := language H) (Symbol.hit (H := H)) ![p,q,x]

noncomputable def question (H : Horizon κ M) : (language H).Formula Unit :=
  ((matrix H).iAlls (Fin 2)).iExs Unit

theorem read_matrix (u : Unit → Record H) (v : Unit → Record H) (w : Fin 2 → Record H) :
    (matrix H).Realize (Sum.elim (Sum.elim u v) w) ↔ Matrix (u ()) (v ()) (w 0) (w 1) := by
  unfold matrix
  simp only [Formula.realize_inf,Formula.realize_imp,Formula.realize_rel]
  rfl

theorem read_question (u : Unit → Record H) :
    (question H).Realize u ↔ Answers (u ()) := by
  rw [question,Formula.realize_iExs]
  constructor
  · rintro ⟨v,t⟩
    refine ⟨v (),fun x y => ?_⟩
    exact (read_matrix u v ![x,y]).mp ((Formula.realize_iAlls.mp t) ![x,y])
  rintro ⟨q,t⟩
  exact ⟨fun _ => q,Formula.realize_iAlls.mpr fun w =>
    (read_matrix u (fun _ => q) w).mpr (t (w 0) (w 1))⟩

theorem answers_iff (p : Record H) :
    Answers p ↔ ∃ (g : H.Arrow) (u : ℕ → κ),
      Product g g p.arrow.val ∧ ∀ n, index g (u n) = p.seq n := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨q.arrow,q.seq,?_,fun n => (h {p with num := n} p).2⟩
    intro i a t
    let x := {p with level := i, obj := a}
    let y := {p with level := index q.arrow i, obj := q.arrow.val a}
    exact (h x y).1 ⟨t,rfl,rfl⟩
  rintro ⟨g,u,r,t⟩
  refine ⟨{p with arrow := g, seq := u},fun x y => ⟨?_,t x.num⟩⟩
  rintro ⟨d,e,f⟩
  change H.Represents y.level y.obj p.arrow.val
  rw [←e,←f]
  exact r _ _ d

theorem pull_answer (e : Lift H) (p : Record H) : Answers (e p) → Answers p :=
  fun h => (read_question (fun _ => p)).mp
    ((e.map_formula (question H) (fun _ => p)).mp
      ((read_question (fun _ => e p)).mpr h))

end Horizon.Upper

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.read_question
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.answers_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.pull_answer
