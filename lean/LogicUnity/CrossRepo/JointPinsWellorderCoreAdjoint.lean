import LogicUnity.CrossRepo.JointPinsWellorderCoreSupHull
import LogicUnity.CrossRepo.JointPinsWellorderWindowInverse

/-!
# The single critical seed hull is closed under all left adjoints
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

theorem HullLevel.upper (t : HullLevel z (n+1) a) :
    HullLevel z (n+1) (Windows.upper z a) := by
  classical
  let d := Windows.upper z a
  by_cases v : d < c₀
  · exact HullLevel.constant z _ v
  obtain ⟨f,e,h⟩ := t
  let g (x : O) := if f x ≤ d then f x else x
  have m (x) (l : x < c₀) : g x ≤ d ∧ HullLevel z (n+1) (g x) := by
    unfold g
    split
    · exact ⟨by assumption,(h x l).more z⟩
    exact ⟨(l.trans_le (le_of_not_gt v)).le,HullLevel.constant z _ l⟩
  have r := (e.le z (Value.constant z (c₀) d)).mp (le_upper z _)
  have u : capSup (c₀) g = d := by
    have s (x) (l : x < c₀) := (m x l).1
    refine (capSup_le s).antisymm (upper_le z ?_)
    apply (e.le z (Value.constant z _ _)).mpr
    refine (r.both z (base_seed z)).mono z ?_
    rintro x ⟨b,l⟩
    have q := le_capSup s x l
    rwa [show g x = f x from if_pos b] at q
  change HullLevel z (n+1) d
  rw [←u]
  exact HullLevel.diagonal z (fun _ l => (m _ l).2)

theorem HullLevel.inverse (t : HullLevel z n a) (k : ℕ) :
    HullLevel z n (Windows.inverse z k a) := by
  induction n generalizing k a with
  | zero =>
    exact (inverse_le z (a:=a) ((A).act_strictMono (D k)).le_apply).trans_lt
      (show a < c₀ from t)
  | succ n ih =>
    cases k with
    | zero => exact t.upper z
    | succ k =>
      obtain ⟨f,e,h⟩ := t
      obtain ⟨b,w⟩ := Value.total z a (Windows.inverse z k)
      rw [w.inverse z]
      exact ⟨_,e.comp z w,fun _ l => ih (h _ l) _⟩

theorem InHull.inverse (t : InHull z a) (k : ℕ) :
    InHull z (Windows.inverse z k a) := by
  obtain ⟨n,r⟩ := t
  exact ⟨n,r.inverse z k⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.inverse
