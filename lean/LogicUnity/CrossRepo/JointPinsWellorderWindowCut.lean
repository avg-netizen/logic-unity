import LogicUnity.CrossRepo.JointPinsWellorderWindowLift
import LogicUnity.CrossRepo.JointPinsWellorderPersistentGap

/-!
# The exact obstruction to moving the source of a weak edge

The target either lies below the image of a bounded source
argument, or sits in the gap of the exact supremum cut.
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


noncomputable def upper (p : O) :=
  wellFounded_lt.min {d | p ≤ (j) d} ⟨p,(Horizon.index_strict z.val).le_apply⟩

noncomputable def inverse (k : ℕ) (p : O) :=
  wellFounded_lt.min {d | p ≤ (U) k d} ⟨p,((A).act_strictMono (D k)).le_apply⟩

local notation "ceil" => upper z
local notation "back" => inverse z

theorem upper_le (h : p ≤ (j) d) : ceil p ≤ d :=
  wellFounded_lt.min_le (show d ∈ {a | p ≤ (j) a} from h)

theorem le_upper (p : O) : p ≤ (j) (ceil p) :=
  wellFounded_lt.min_mem {a | p ≤ (j) a} _

theorem under (l : a < ceil p) : (j) a < p :=
  lt_of_not_ge fun m => l.not_ge (upper_le z m)

theorem upper_gap (l : p < (j) (ceil p)) : Gap z p (ceil p) :=
  ⟨l,fun _ => under z⟩

theorem upper_eq (h : Gap z p d) : ceil p = d :=
  (upper_le z h.top.le).antisymm (le_of_not_gt fun l => (h.bot _ l).not_ge (le_upper z _))

theorem inverse_le (h : p ≤ (U) k a) : back k p ≤ a :=
  wellFounded_lt.min_le (show a ∈ {t | p ≤ (U) k t} from h)

theorem le_inverse (k : ℕ) (p : O) : p ≤ (U) k (back k p) :=
  wellFounded_lt.min_mem {a | p ≤ (U) k a} _

theorem lands (h : Gap z p d) (r : q ≤ (U) (k+1) p) :
    back k (ceil q) < d ∨
      Gap z q (ceil q) ∧ ExactCut z d (some k) (ceil q) := by
  by_cases l : back k (ceil q) < d
  · exact .inl l
  have b (a) (v : a < d) : (U) k a < ceil q :=
    lt_of_not_ge fun m => l ((inverse_le z m).trans_lt v)
  have t : Pair z p q (fun a x => x ≤ (U) k a) :=
    pair_permits z (k:=some k) r
  have g := t.first z (seed_below z h.top)
  right
  refine ⟨upper_gap z ?_,fun a v _ w => lt_of_le_of_lt w (b a v),?_⟩
  · exact Seed.lt z <| (g.reverse z).left z (fun _ _ m => m.2.trans_lt (b _ m.1))
  intro y v
  obtain ⟨a,_,⟨w,u⟩,m⟩ := (g.last z (seed_above z (under z v))).witness z
  exact ⟨a,w,m.le.trans u⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.upper_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.le_inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lands
