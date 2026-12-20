import LogicUnity.CrossRepo.JointPinsWellorderCoreTrim

/-!
# The ranks agree on initial segments cut out by singletons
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}


theorem fits_point (h : FitsUnder d t) (w : boundedAt t) : belowAt t (pointAt d) :=
  (Limit.cut _ _ w).mpr (fun _ e => h _ (Limit.active_sub _ _ e))

theorem fits_single (t : a < b) : FitsUnder b (pointAt a) := by
  intro i e
  have w : i = a := Finset.mem_singleton.mp e
  exact w.trans_lt t

theorem points_lt (t : a < b) : belowAt (pointAt a) (pointAt b) :=
  fits_point (fits_single t) (singleton_bounded _)

theorem Scale.twin (u : Scale L d u₀) (e : twinAt s t) : u₀ s = u₀ t := by
  apply u.same
  intro b
  exact and_congr_right (fun _ => Limit.twin_right _ e _)

theorem Scale.restrict (u : Scale L d u₀) (w : Scale L e v₀)
    (l : belowAt s (pointAt e)) : u₀ s ≤ v₀ s := by
  induction s using u.wf.induction with
  | h s ih =>
    by_contra! t
    obtain ⟨b,v,m⟩ := u.tight t
    have r := Limit.trans _ v.2 l
    obtain ⟨c,p,_,g⟩ := before_point r
    have q : Previous L e c s := ⟨p,(Limit.twin_left _ g _).mp v.2⟩
    exact (w.strict q).not_ge ((m.symm.trans_le (ih _ v r)).trans_eq (w.twin g))

theorem Scale.initial (u : Scale L d u₀) (w : Scale L e v₀) (t : d ≤ e)
    (l : belowAt s (pointAt d)) : v₀ s = u₀ s := (w.restrict u l).antisymm (u.le w t s)

theorem Scale.point_le (u : Scale L d u₀) (t : a ≤ d) : a ≤ u₀ (pointAt a) := by
  induction a using (wellFounded_lt (α:=O)).induction with
  | h a ih =>
    by_contra! b
    exact (u.strict ⟨fits_single (b.trans_le t),points_lt b⟩).not_ge
      (ih _ b (b.le.trans t))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.fits_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.initial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Scale.point_le
