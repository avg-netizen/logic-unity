import LogicUnity.CrossRepo.JointPinsWellorderWindowBundle
import LogicUnity.CrossRepo.JointPinsWellorderWindowSharp

/-!
# Unary evaluations at a common seed

Any two bounded seeds admit a single refinement below the
same critical cutoff. At a common seed equality and order of
the actual values are exactly sampled equality and order.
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

def Value (p : O) (g : O → O) (q : O) := Pair z p q (fun a b => g a = b)

theorem Value.generates (t : Value z p g q) : Generates z p q := ⟨g,t⟩

theorem Value.comp (t : Value z p g q) (w : Value z q h a) : Value z p (h ∘ g) a :=
  Pair.compose z t w (fun _ _ _ e b => (congrArg h e).trans b)

theorem Value.refl (p : O) : Value z p id p := by
  obtain ⟨d,l,v,_,e,_,_⟩ := Generates.constant z p p |>.choose_spec
  exact ⟨d,l,v,v,e,e,(Strong.initial (a:=z.val) z.prop d).large_univ.mono fun _ _ => rfl⟩

theorem Value.lt (t : Value z p g a) (u : Value z p h b) :
    a < b ↔ Seed z p (fun w => g w < h w) := by
  constructor
  · intro l
    have r : Pair z b a (fun b a => a < b) := pair_permits z (k:=none) l
    have m : Pair z p a (fun x y => y < h x) :=
      Pair.compose z u r (fun _ _ _ e v => v.trans_eq e.symm)
    exact (Terms.pair_and z t m).left z (fun _ _ w => w.1.trans_lt w.2)
  intro l
  have v := Pair.first z t l
  exact Pair.lt z (Pair.compose z (Pair.reverse z u) v
    (fun _ _ _ e w => w.2.symm.trans_lt (w.1.trans_eq e)))

theorem Value.eq (t : Value z p g a) (u : Value z p h b) :
    a = b ↔ Seed z p (fun w => g w = h w) := by
  constructor
  · rintro rfl
    exact (Terms.pair_and z t u).left z (fun _ _ w => w.1.trans w.2.symm)
  intro e
  rcases lt_trichotomy a b with l|l|l
  · obtain ⟨_,r,s⟩ := (e.both z ((t.lt z u).mp l)).witness z
    exact (s.ne r).elim
  · exact l
  obtain ⟨_,r,s⟩ := (e.both z ((u.lt z t).mp l)).witness z
  exact (s.ne r.symm).elim

theorem Value.le (t : Value z p g a) (u : Value z p h b) :
    a ≤ b ↔ Seed z p (fun w => g w ≤ h w) := by
  constructor
  · intro l
    rcases l.eq_or_lt with e|e
    · exact ((t.eq z u).mp e).mono z (fun _ v => v.le)
    exact ((t.lt z u).mp e).mono z (fun _ v => v.le)
  intro e
  by_contra! l
  obtain ⟨_,r,s⟩ := (e.both z ((u.lt z t).mp l)).witness z
  exact s.not_ge r

theorem Value.shift (p : O) (k : ℕ) : Value z p ((U) k) ((U) (k+1) p) :=
  shift_pair z p k


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.le
