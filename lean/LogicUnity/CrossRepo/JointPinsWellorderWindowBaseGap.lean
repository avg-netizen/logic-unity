import LogicUnity.CrossRepo.JointPinsWellorderWindowCommute

/-!
# The first cutoff entering a gap

There is one exact transition determined by the cofinality of
the ground endpoint. Along every reachable exact dependency
this cofinality is constant, so the cutoff works uniformly on
the entire region.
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

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

local notation "links" => Relation.ReflTransGen (Tie z R x P (cap z n ∘ x))
local notation "sameDrop" => EqualDrop z R x P (cap z n ∘ x)

theorem generated_image (h : Generates z ((j) a) p) : ∃ d, (j) d = p := by
  obtain ⟨f,v⟩ := h
  exact ⟨f a,((Value.constant z _ _).eq z (show Value z _ f _ from v)).mpr
    ((seed_exact z (x:=(j) a) rfl).mono z (fun _ t => congrArg f t.symm))⟩

theorem cap_top_iff (h : Gap z p d) :
    cap z n p = (j) d ↔ κ n < breadth d := by
  have v : L < breadth ((j) d) ↔ κ n < breadth d := by
    rw [breadth_image]
    exact (Horizon.index_strict z.val).lt_iff_lt
  rw [←v]
  constructor
  · intro e
    rw [←e]
    exact wide_cap z (fun u => h.top.ne ((cap_fix z u).symm.trans e))
  intro t
  apply (cap_le z (Origin.constant z n d) h.top.le).eq_or_lt.resolve_right
  intro b
  obtain ⟨s,r,c,w⟩ := (cap_spec z n p).1.separate z b t
  obtain ⟨a,rfl⟩ := generated_image z r
  exact ((cap_spec z n p).2.trans_lt c).not_ge
    (h.bot _ ((Horizon.index_strict z.val).lt_iff_lt.mp w)).le

theorem cap_inside_iff (h : Gap z p d) :
    cap z n p < (j) d ↔ breadth d ≤ κ n := by
  rw [←not_lt,←cap_top_iff z h]
  exact (cap_le z (Origin.constant z n d) h.top.le).lt_iff_ne

theorem step_breadth (h : Step z R x i l) :
    breadth (ceil (x l)) = breadth (ceil (x i)) := by
  rcases h with ⟨_,e⟩|⟨_,_,t⟩
  · exact congrArg breadth e
  exact equal_breadth z t

theorem along_breadth (h : Reach z R x i l) :
    breadth (ceil (x l)) = breadth (ceil (x i)) := by
  induction h with
  | refl => rfl
  | tail _ t u => exact (step_breadth z t).trans u

theorem cap_reachable_iff (h : Reach z R x i l) (u : R.Solves TailAct x)
    (t : Gap z (x i) (ceil (x i))) :
    cap z n (x l) < (j) (ceil (x l)) ↔ breadth (ceil (x i)) ≤ κ n := by
  rw [cap_inside_iff z (along_gap z h u t),along_breadth z h]

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_top_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_inside_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.along_breadth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_reachable_iff
