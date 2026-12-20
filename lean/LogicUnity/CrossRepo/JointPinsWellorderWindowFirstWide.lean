import LogicUnity.CrossRepo.JointPinsWellorderWindowLocalFirst

/-!
# The first minimum at every occupied endpoint has large cofinality

A shorter cofinal list would make every shifted action continuous
at the first minimum. Then the first minimum would propagate
exactly across all weak dependencies and exclude every strict
dependency, contradicting the local lowering theorem.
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

local notation "sumAt" => liftBinary z (plus z)
local notation "len" => liftBinary z length

variable {y t : ℕ → Set.Iio o}
local notation "first" => start (ho:=ho) T
local notation "shiftBase" => fun i => (j) (start (ho:=ho) T (upper z (x i)))

local notation "part" => exactEdges z R x P
local notation "rest" => fun l => length ((j) (start (ho:=ho) T (upper z (x l)))) (x l)

def ShortFirst (p : O) :=
  Gap z p (ceil p) ∧ p = lower z (ceil p) ∧ breadth p < κ 1

theorem short_step (m : R.Solves TailAct x) (u : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l)
    (t : ShortFirst z (x i)) (r : Step z R x i l) :
    ¬ (R.lt l i ∧ ceil (x l) = ceil (x i)) ∧ ShortFirst z (x l) := by
  have v : GapMinimum z (x l) (ceil (x l)) :=
    ⟨r.gap z m t.1,R,x,l,m,fun _ w => u _ w _,rfl⟩
  have b := lower_le z v
  have w : ¬ (R.lt l i ∧ ceil (x l) = ceil (x i)) := by
    rintro ⟨a,c⟩
    rw [c,←t.2.1] at b
    exact (m.1 _ _ a).not_ge b
  rcases r with e|⟨k,e,h⟩
  · exact (w e).elim
  have c := (continuity_iff z (k:=k+1)).mpr
    (t.2.2.trans_le ((kappa_strictMono A z).monotone (Nat.succ_le_succ (Nat.zero_le k))))
  have d := lower_step z (show Occupied z _ from ⟨_,v⟩) h
  rw [←t.2.1,c] at d
  have a := (show x l ≤ (U) (k+1) (x i) from m.2 _ _ _ e)
  have f := a.antisymm (d.trans b)
  refine ⟨w,v.1,(a.trans d).antisymm b,?_⟩
  rw [f,←c,equal_breadth z (derived_exact z _ _)]
  exact t.2.2

theorem lower_wide (h : Occupied z d) : κ 1 ≤ breadth (lower z d) := by
  by_contra! b
  have t := lower_spec z h
  obtain ⟨R,x,i,m,u,e⟩ := t.least_solution z
  have v : Gap z (x i) (ceil (x i)) := by
    rw [e,upper_eq z t.1]
    exact t.1
  have c : ShortFirst z (x i) := by
    refine ⟨v,?_⟩
    rw [e,upper_eq z t.1]
    exact ⟨rfl,b⟩
  obtain ⟨l,s,r,w⟩ := find_missing z m v (fun _ t => u _ t _) d
  have f : ShortFirst z (x l) := by
    clear w
    induction r with
    | refl => exact c
    | tail _ a ih => exact (short_step z m u ih a).2
  exact (short_step z m u f (w.step z)).1 ⟨w.1,w.2.1⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.short_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_wide
