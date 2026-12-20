import LogicUnity.CrossRepo.JointPinsWellorderCoreFusion

/-!
# Exact evaluation of suprema with variable sample length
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

open Classical in
noncomputable def capSup (d : O) (f : O → O) : O :=
  if c : ∃ a, ∀ i < d, f i ≤ a then wellFounded_lt.min {a | ∀ i < d, f i ≤ a} c else d

theorem capSup_le (v : ∀ i < d, f i ≤ a) : capSup d f ≤ a := by
  rw [capSup,dif_pos (show ∃ a, ∀ i < d, f i ≤ a from ⟨a,v⟩)]
  exact wellFounded_lt.min_le (show a ∈ {a | ∀ i < d, f i ≤ a} from v)

theorem le_capSup (v : ∀ i < d, f i ≤ a) : ∀ i < d, f i ≤ capSup d f := by
  have c : ∃ a, ∀ i < d, f i ≤ a := ⟨a,v⟩
  rw [capSup,dif_pos c]
  exact wellFounded_lt.min_mem {a | ∀ i < d, f i ≤ a} c

theorem Value.capSup (t : Value z p φ d) (m : d ≤ c₀)
    (w : ∀ i < d, Value z p (G i) (f i)) (l : ∀ i < d, f i ≤ a) :
    Value z p (fun x => Windows.capSup (φ x) (fun i => G i x)) (Windows.capSup d f) := by
  obtain ⟨v,e⟩ := Value.total z p (fun x => Windows.capSup (φ x) (fun i => G i x))
  let b := Windows.capSup d f
  obtain ⟨r,g,h,u,q⟩ := joint z p b
  have s := cap_fusion z (u.comp z t) m (fun i x => G i (g x) ≤ h x)
    (fun i j₀ => ((u.comp z (w i j₀)).le z q).mp (le_capSup l i j₀))
  have up : v ≤ b := ((u.comp z e).le z q).mpr (s.mono z (fun _ r => capSup_le r))
  have low : b ≤ v := by
    apply capSup_le
    intro i k
    have t' := u.comp z t
    have a' : Value z r (fun _ => i) i := by
      have e' := Value.constant z r i
      rwa [show (j) i = i from (A).crit_fix _ _ (k.trans_le m)] at e'
    apply ((u.comp z (w i k)).le z (u.comp z e)).mpr
    exact (s.both z ((a'.lt z t').mp k)).mono z (fun _ l => le_capSup l.1 i l.2)
  rw [up.antisymm low] at e
  exact e


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.capSup_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.le_capSup
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Value.capSup
