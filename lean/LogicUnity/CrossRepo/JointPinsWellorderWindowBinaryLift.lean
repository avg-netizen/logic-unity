import LogicUnity.CrossRepo.JointPinsWellorderWindowOrigin

/-!
# Evaluating arbitrary binary functions on the ordinals

All common-seed presentations yield the same result. This lets
one test a first-order property of a binary operation at a single
seed, even when the input values lie far above its generator.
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
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {g h m r : Set.Iio o → Set.Iio o}

variable {F : Set.Iio o → Set.Iio o → Set.Iio o}

def Reads (F : O → O → O) (a b d : O) :=
  ∃ p g h, Value z p g a ∧ Value z p h b ∧ Value z p (fun t => F (g t) (h t)) d

theorem Value.total (p : O) (g : O → O) : ∃ a, Value z p g a := evaluate z g p

theorem Reads.exists (F : O → O → O) (a b : O) : ∃ d, Reads z F a b d := by
  obtain ⟨p,g,h,u,v⟩ := joint z a b
  obtain ⟨d,t⟩ := Value.total z p (fun x => F (g x) (h x))
  exact ⟨d,p,g,h,u,v,t⟩

theorem Reads.unique (u : Reads z F a b d) (v : Reads z F a b e) : d = e := by
  obtain ⟨p,g,h,s,t,w⟩ := u
  obtain ⟨q,g',h',s',t',w'⟩ := v
  obtain ⟨r,f,f',l,m⟩ := joint z p q
  have u := ((l.comp z s).eq z (m.comp z s')).mp rfl
  have v := ((l.comp z t).eq z (m.comp z t')).mp rfl
  apply ((l.comp z w).eq z (m.comp z w')).mpr
  exact (u.both z v).mono z (fun _ e => congrArg₂ F e.1 e.2)

noncomputable def liftBinary (F : O → O → O) (a b : O) := (Reads.exists z F a b).choose

theorem lift_value (F : O → O → O) (t : Value z p g a) (u : Value z p h b) :
    Value z p (fun w => F (g w) (h w)) (liftBinary z F a b) := by
  obtain ⟨d,r⟩ := Value.total z p (fun w => F (g w) (h w))
  have e : d = liftBinary z F a b :=
    Reads.unique z ⟨p,g,h,t,u,r⟩ (Reads.exists z F a b).choose_spec
  exact e ▸ r

theorem Origin.binary (F : O → O → O) (h : Origin z n a) (u : Origin z n b) :
    Origin z n (liftBinary z F a b) := by
  obtain ⟨p,t,_,_,m,v⟩ := h.joint z u
  exact ⟨p,t,(lift_value z F m v).generates z⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Reads.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Origin.binary
