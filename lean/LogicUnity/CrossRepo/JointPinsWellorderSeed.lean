import LogicUnity.CrossRepo.JointPinsWellorderFailure
import LogicUnity.CrossRepo.JointPinsWellorderStrategy
import LogicUnity.CrossRepo.JointPinsRankCompareCuts

/-!
# Unbounded predicates tested at one ordinal seed

Every event is evaluated inside a bounded cut. A unary test can be
moved to any larger cut, and a countable choice at a single seed can
be made before changing cuts.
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

def Seed (x : O) (Q : O → Prop) :=
  ∃ d : O, Nonempty (Set.Iio d) ∧ ∃ p : Set.Iio ((j) d), p.val = x ∧
    (Main d).Large {s | Q (s p).val}

def Pair (x y : O) (Q : O → O → Prop) :=
  ∃ d : O, Nonempty (Set.Iio d) ∧ ∃ p q : Set.Iio ((j) d), p.val = x ∧ q.val = y ∧
    (Main d).Large {s | Q (s p).val (s q).val}

variable [Nonempty (Set.Iio d)] {Q : Set.Iio o → Prop}

theorem raise_one [Nonempty (Set.Iio b)] (l : d ≤ b) (p : Hi)
    (u : (Main d).Large {s | Q (s p).val}) :
    (Main b).Large {t | Q (t (widen (a:=z.val) l p)).val} := by
  classical
  let w := widen (a:=z.val) l p
  letI : Nonempty (Set.Iio ((j) b)) := ⟨w⟩
  have h : (Pres b).Supp {w} {t | Q (t w).val} := by
    intro s t r c
    change Q (t w).val
    rw [←r w (Finset.mem_singleton_self _)]
    exact c
  apply (Pres b).ae_of_not h
  intro k
  obtain ⟨s,u,t,v,e⟩ := Strong.compatible (a:=z.val) z.prop l {p} (Set.countable_singleton _) u k
  exact v ((congrArg Q (e p rfl)).mp u)

theorem pick_one {ι : Type*} [Countable ι] (p : Hi) (T : ι → O → Prop)
    (u : (Main d).Large {s | ∃ i, T i (s p).val}) :
    ∃ i, (Main d).Large {s | T i (s p).val} := by
  classical
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  by_contra l
  have t (i : ι) : (Main d).Large {s | ¬T i (s p).val} := by
    have h : (Pres d).Supp {p} {s | T i (s p).val} := by
      intro s v r c
      change T i (v p).val
      rw [←r p (Finset.mem_singleton_self _)]
      exact c
    exact ((Pres d).supp_dich h).resolve_left fun k => l ⟨i,k⟩
  let W := Sum.elim (fun _ : Unit => {s : Hi → Lo | ∃ i, T i (s p).val})
    (fun i => {s : Hi → Lo | ¬T i (s p).val})
  obtain ⟨s,v⟩ := (Pres d).fusion' W (Sum.rec (fun _ => u) t)
  obtain ⟨i,k⟩ := v (.inl ())
  exact v (.inr i) k


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.raise_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.pick_one
