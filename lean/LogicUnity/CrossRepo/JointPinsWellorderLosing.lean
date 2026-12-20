import LogicUnity.CrossRepo.JointPinsWellorderLiftStep
import LogicUnity.CrossRepo.JointPinsWellorderExactMinima

/-!
# A loss at a seed locates the exact discrepancy in the minimum

The first action takes the least solution to a shifted solution.
The seed for a variable is losing precisely when the shifted value
falls strictly below this image.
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins

theorem feasible (m : R.Solves (Bounds.tail act) x) : R.Feasible act := by
  refine ⟨x,m.1,?_⟩
  intro k v q c
  exact (m.2 _ _ _ c).trans (decreasing z _ (Nat.le_succ k))

theorem loses_iff (t : R.Feasible act) :
    Loses z R x i ↔ x i < (j) (Bounds.Problem.least t i) := by
  let a := Bounds.Problem.least t i
  have low : ∀ b < a, Nonempty (Ref R act i b) := by
    intro b l
    apply (Bounds.Problem.refutation_iff (fun k => ((A).act_strictMono (D k)).monotone) t).mpr
    exact fun v => l.not_ge ((Bounds.Problem.atMost_iff t i b).mp v)
  have high {b} (h : Nonempty (Ref R act i b)) : b < a := by
    obtain ⟨u⟩ := h
    exact lt_of_not_ge (u.excludes (fun k => ((A).act_strictMono (D k)).monotone)
      (Bounds.Problem.solves_least t))
  constructor
  · rintro ⟨d,h,p,l,u⟩
    obtain ⟨n,r⟩ := orbit_cofinal z (max d a)
    let b := κ n
    let y : Set.Iio b := ⟨a,(le_max_right ..).trans_lt r⟩
    let q := under z.val b y
    letI : Nonempty (Set.Iio b) := ⟨y⟩
    letI : Nonempty (Set.Iio ((j) b)) := ⟨q⟩
    have v : d ≤ b := ((le_max_left ..).trans_lt r).le
    let w := widen (a:=z.val) v p
    have g := (raise_one (Q:=fun a => Nonempty (Ref R act i a)) z v p u).inter (Strong.constants (a:=z.val) z.prop y)
    rw [←l]
    apply ((Pres b).lt_iff_ae w q).mpr
    refine g.mono ?_
    rintro s ⟨d,k⟩
    exact (high d).trans_eq (congrArg Subtype.val k).symm
  intro l
  obtain ⟨n,r⟩ := orbit_cofinal z a
  let b := κ n
  let y : Set.Iio b := ⟨a,r⟩
  let q := under z.val b y
  let p : Set.Iio ((j) b) := ⟨x i,l.trans ((Horizon.index_strict z.val) r)⟩
  letI : Nonempty (Set.Iio b) := ⟨y⟩
  letI : Nonempty (Set.Iio ((j) b)) := ⟨p⟩
  refine ⟨b,inferInstance,p,rfl,?_⟩
  have v : (Main b).Large {s | s p < s q} := ((Pres b).lt_iff_ae p q).mp l
  refine (v.inter (Strong.constants (a:=z.val) z.prop y)).mono ?_
  rintro s ⟨d,k⟩
  exact low _ ((show s p < s q from d).trans_eq k)


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.feasible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.loses_iff
