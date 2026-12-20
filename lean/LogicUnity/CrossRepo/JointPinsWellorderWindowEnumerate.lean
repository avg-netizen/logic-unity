import LogicUnity.CrossRepo.JointPinsWellorderWindowResidue

/-!
# The initial copy of a countable ordering above each point

The copy is pointwise least among the strictly increasing maps
above that point. Consequently it fits below every later remote
endpoint and is compatible with every strictly increasing action.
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

variable {Y : Type (u+1)} [LinearOrder Y] [WellFoundedLT Y] {F G : Y → Set.Iio o}

structure Starts (b : O) (F : Y → O) : Prop where
  strict : StrictMono F
  above : ∀ t, b ≤ F t
  onto : ∀ t, ∀ a ≥ b, a < F t → ∃ r, F r = a

theorem Starts.minimum (h : Starts b F) (m : StrictMono G) (v : ∀ t, b ≤ G t) (t : Y) :
    F t ≤ G t := by
  induction t using (wellFounded_lt (α:=Y)).induction with
  | h t ih =>
    by_contra! c
    obtain ⟨r,e⟩ := h.onto _ _ (v _) c
    have l := h.strict.lt_iff_lt.mp (e.trans_lt c)
    exact (m l).not_ge (e.ge.trans (ih r l))

theorem Starts.image (h : Starts b F) (m : Starts ((j) b) G) (t : Y) :
    G t ≤ (j) (F t) :=
  m.minimum ((Horizon.index_strict z.val).comp h.strict)
    (fun _ => (Horizon.index_strict z.val).monotone (h.above _)) t

variable [Countable Y]

omit [WellFoundedLT Y] in
theorem Starts.below (h : Starts b F) (u : Remote d) (v : b < d) (t : Y) : F t < d := by
  by_contra! c
  apply u b v
  refine (Set.countable_range F).mono ?_
  exact fun a m => h.onto _ _ m.1 (m.2.trans_le c)

include z in
theorem starts (b : O) : ∃ F : Y → O, Starts b F := by
  obtain ⟨n,c⟩ := orbit_cofinal z b
  let S := Set.Ici b
  haveI : Uncountable S := by
    haveI := wide z n
    let g : Set.Ico (κ n) (κ (n+1)) → S := fun x => ⟨x.val,c.le.trans x.prop.1⟩
    exact (show Function.Injective g from fun _ _ e => Subtype.ext (congrArg (fun a : S => a.val) e)).uncountable
  have h : typeLT Y ≤ typeLT S := by
    by_contra! l
    obtain ⟨f⟩ := type_le_iff'.mp l.le
    exact not_countable f.injective.countable
  obtain ⟨f⟩ := type_le_iff.mp h
  refine ⟨fun t => (f t).val,fun _ _ l => f.map_rel_iff.mpr l,fun t => (f t).prop,?_⟩
  intro t a u v
  obtain ⟨r,e⟩ := f.mem_range_of_rel (a:=t) (b:=(⟨a,u⟩ : S)) v
  exact ⟨r,congrArg Subtype.val e⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Starts.minimum
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Starts.image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Starts.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.starts
