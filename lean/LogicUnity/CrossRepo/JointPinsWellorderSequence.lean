import LogicUnity.CrossRepo.JointPinsWellorderSelfAction
import LogicUnity.CrossRepo.JointPinsWellorderSigma

/-!
# Requiring a countable family of levels in the range

Represent the prescribed sequence by a binary relation on iterated
singletons. The formula only asks for an index set containing the seed
and closed under singleton. After elementarity one can therefore use
the pointwise image of the original indices.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

def SequenceCover (L D Q : Universe o) (a : Space o) :=
  ∃ U : Universe o, belongs U a ∧
    (∀ x, belongs U x → ∃ v, Two v x x ∧ belongs U v) ∧
    ∀ x, belongs U x → ∃ z y, belongs L z ∧ Acts Q x y ∧ Acts D z y

theorem SigmaOne.sequenceCover (l d q : J) (a : I) :
    SigmaOne (o := o) (fun x y => SequenceCover (y l) (y d) (y q) (x a)) := by
  unfold SequenceCover
  apply SigmaOne.exSet
  apply SigmaOne.matrix
  apply Form.conj (Form.hold _ _)
  apply Form.conj
  · apply Form.allObj
    apply Form.imp (Form.hold _ _)
    apply Form.exObj
    exact Form.conj (Form.two _ _ _) (Form.hold _ _)
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.exObj
  apply Form.exObj
  exact Form.conj (Form.hold _ _) (Form.conj (Form.acts _ _ _) (Form.acts _ _ _))

theorem Form.sequenceCover (l d q : J) (a : I) :
    FullForm (o := o) (fun x y => SequenceCover (y l) (y d) (y q) (x a)) :=
  (SigmaOne.sequenceCover l d q a).full

variable (ho : IsSuccPrelimit o)
variable (a : Space o) (q : ℕ → Set.Iio o)

noncomputable def request :=
  binary (fun x y => ∃ n, ticks ho a n = x ∧ levels o (q n) = y)

theorem requested (n : ℕ) (y : Space o) :
    Acts (request ho a q) (ticks ho a n) y ↔ levels o (q n) = y := by
  rw [request, acts_binary ho]
  constructor
  · rintro ⟨m,h,t⟩
    rwa [←ticks_injective ho a h]
  exact fun t => ⟨n,rfl,t⟩

variable {D : Universe o}

theorem Reflection.sequence_image (e : Reflection o) (c : Codes D e.obj) :
    SequenceCover (hierarchy o) D (e.top (request ho a q)) (e.obj a) := by
  let U := collect (fun x => ∃ n, e.obj (ticks ho a n) = x)
  refine ⟨U, collected.mpr ⟨0,rfl⟩, ?_, ?_⟩
  · intro x h
    obtain ⟨n,rfl⟩ := collected.mp h
    refine ⟨_, ?_, collected.mpr ⟨n+1,rfl⟩⟩
    exact (e.transfer (Form.two (0 : Fin 2) 1 1)
      ![ticks ho a (n+1),ticks ho a n] (Empty.elim : Empty → Universe o)).mp
        (tick_two ho _)
  intro x h
  obtain ⟨n,rfl⟩ := collected.mp h
  refine ⟨levels o (q n),_,in_hierarchy.mpr ⟨q n,rfl⟩,?_,(c _ _).mpr rfl⟩
  exact (e.transfer (Form.acts () (0 : Fin 2) 1)
    ![ticks ho a n,levels o (q n)] (fun _ => request ho a q)).mp
      ((requested ho a q n _).mpr rfl)

theorem sequence_image (e : Elementary o) (c : Codes D (low e)) :
    SequenceCover (hierarchy o) D (e (request ho a q)) (low e a) :=
  (Reflection.ofElementary e).sequence_image ho a q c

open Horizon

theorem SequenceCover.range {g : (horizon ho).Arrow} (d : Codes D g.val)
    (p : SequenceCover (hierarchy o) D (request ho a q) a) (n : ℕ) :
    ∃ i, Horizon.index g i = q n := by
  obtain ⟨U,h,s,t⟩ := p
  have m (k : ℕ) : belongs U (ticks ho a k) := by
    induction k with
    | zero => exact h
    | succ k hk =>
      obtain ⟨v,b,u⟩ := s _ hk
      have r : v = ticks ho a (k+1) := Subtype.ext (b.trans (tick_two ho _).symm)
      exact r ▸ u
  obtain ⟨z,y,l,w,u⟩ := t _ (m n)
  obtain ⟨i,rfl⟩ := in_hierarchy.mp l
  refine ⟨i,(horizon ho).point.injective ?_⟩
  rw [point_index]
  exact ((d _ _).mp u).trans ((requested ho a q n _).mp w).symm

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.sequenceCover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.sequence_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.SequenceCover.range
