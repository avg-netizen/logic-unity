import LogicUnity.CrossRepo.JointPinsWellorderEitherSplit

/-!
# A necessary local obstruction in a single countable prefix

If the test fails, in both least rankings of the same prefix one
can find adjacent names whose half-open interval avoids all ordinals
generated from any prescribed bounded set.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
local notation "act" => Bounds.actions A z
variable {β : Type} [LinearOrder β] {S : Set β} {p : β → Set.Iio o}
variable {u : ℕ → β → β} {a : β} {b : Set.Iio o}

def Missed (S : Set β) (p : β → O) :=
  ∀ d, ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (∀ t ∈ S, a < t → b ≤ t) ∧
    d < p a ∧ ∀ t, p a ≤ t → t < p b → ¬FromBelow z d t

theorem missed_iff (m : StrictMonoOn p S) : Missed z S p ↔ ¬Separated z S p := by
  constructor
  · rintro h ⟨d,t⟩
    obtain ⟨a,u,b,r,v,_,_,k⟩ := h d
    obtain ⟨y,q,w,l⟩ := t _ u _ r v
    exact k y w l q
  intro t d
  unfold Separated at t
  push Not at t
  obtain ⟨a,u,b,r,v,k⟩ := t d
  have e : d < p a := lt_of_not_ge fun l =>
    ((m u r v).not_ge (k (p a) ⟨p a,l,Generates.refl z _⟩ le_rfl))
  let B := {y | ∃ c ∈ S, a < c ∧ p c = y}
  have q : B.Nonempty := ⟨_,b,r,v,rfl⟩
  obtain ⟨c,w,l,h⟩ := wellFounded_lt.min_mem B q
  have z' (t : β) (s : t ∈ S) (a' : a < t) : c ≤ t := by
    have d : p c ≤ p t := h.trans_le
      (wellFounded_lt.min_le (show p t ∈ B from ⟨t,s,a',rfl⟩))
    exact le_of_not_gt fun n => d.not_gt (m s w n)
  refine ⟨a,u,c,w,l,z',e,?_⟩
  intro y f i j'
  exact (i.trans_le (m.monotoneOn w r (z' b r v))).not_ge (k y j' f)

open AppDyadicCritical ShiftIteration
open RealizeQiUniversality (initial root)

theorem same_prefix (L : Leveled) (h : ¬Critical) :
    ∃ x : FirstUncountable, ∃ p q,
      Optimal (axes (D:=initial L) (root L) FirstUncountable) act
        (earlier (D:=initial L) (root L) x) p ∧
      Optimal (Bounds.tail (axes (D:=initial L) (root L) FirstUncountable))
        (Bounds.tail act) (earlier (D:=initial L) (root L) x) q ∧
      Missed z (earlier (D:=initial L) (root L) x) p ∧
      Missed z (earlier (D:=initial L) (root L) x) q := by
  have u : ¬PrefixTest z L := fun t => h (t.critical z L)
  unfold PrefixTest EitherSplit at u
  push Not at u
  obtain ⟨x,p,w,b,q,v,k⟩ := u
  exact ⟨x,p,q,w,v,(missed_iff z w.1.1).mpr b,(missed_iff z v.1.1).mpr k⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.missed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.same_prefix
