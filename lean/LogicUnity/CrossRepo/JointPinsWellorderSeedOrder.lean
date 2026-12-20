import LogicUnity.CrossRepo.JointPinsWellorderRankCut

/-!
# Ordering one seed against an image constant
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
variable {p : Set.Iio o} {x : ℕ → Set.Iio o}
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ : Ordinal.{u+1}}

theorem seed_order (x a : O) :
    Seed z x (fun t => (t < a ↔ x < (j) a) ∧ (a < t ↔ (j) a < x)) := by
  obtain ⟨n,u⟩ := orbit_cofinal z (max x a)
  let d := κ n
  let v : Set.Iio d := ⟨a,(le_max_right ..).trans_lt u⟩
  let q := under z.val d v
  let p : Set.Iio ((j) d) :=
    ⟨x,((le_max_left ..).trans_lt u).trans_le (Horizon.index_strict z.val).le_apply⟩
  letI : Nonempty (Set.Iio d) := ⟨v⟩
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  have h : (Main d).Large {s | p < q ↔ s p < s q} := (Pres d).pair_ae p q
  have w : (Main d).Large {s | q < p ↔ s q < s p} := (Pres d).pair_ae q p
  refine ⟨d,inferInstance,p,rfl,?_⟩
  refine ((h.inter w).inter (Strong.constants (a:=z.val) z.prop v)).mono ?_
  rintro s ⟨⟨b,c⟩,e⟩
  change s q = v at e
  change (p < q ↔ s p < s q) at b
  change (q < p ↔ s q < s p) at c
  rw [e] at b c
  exact ⟨b.symm,c.symm⟩

theorem seed_below {x a : O} (l : x < (j) a) : Seed z x (fun b => b < a) :=
  (seed_order z x a).mono z fun _ h => h.1.mpr l

theorem seed_above {x a : O} (l : (j) a < x) : Seed z x (fun b => a < b) :=
  (seed_order z x a).mono z fun _ h => h.2.mpr l

theorem seed_exact {x a : O} (l : x = (j) a) : Seed z x (fun b => b = a) := by
  refine (seed_order z x a).mono z ?_
  intro t h
  exact le_antisymm (le_of_not_gt fun u => l.symm.not_lt (h.2.mp u))
    (le_of_not_gt fun u => l.not_lt (h.1.mp u))

theorem Seed.lt {x a : O} (h : Seed z x (fun b => b < a)) : x < (j) a := by
  obtain ⟨_,w,t⟩ := (h.both z (seed_order z x a)).witness z
  exact t.1.mp w

theorem Seed.gt {x a : O} (h : Seed z x (fun b => a < b)) : (j) a < x := by
  obtain ⟨_,w,t⟩ := (h.both z (seed_order z x a)).witness z
  exact t.2.mp w


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.seed_order
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.seed_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.gt
