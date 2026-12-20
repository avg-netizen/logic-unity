import LogicUnity.CrossRepo.JointPinsRankReindexSquare

/-!
# Uniqueness of lifted square roots and the failure of application closure

A partial graph on the original critical sequence determines the
entire lifted root. A lifted map cannot have both its square and
the square applied back to it preserve that sequence.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

theorem square_start (h : StrictMono f) (u : f ≠ id)
    (m : (A).crit (arrow z h u) = κ a) :
    (A).crit ((A).app (arrow z h u) (arrow z h u)) = κ (f a) := by
  rw [(A).crit_app,m,arrow_act]

theorem root {x y : Ar} (l : Lifted z x) (r : Lifted z y)
    (t : SameGraph z ((A).app x x) ((A).app y y)) : x = y := by
  obtain ⟨f,h,u,rfl⟩ := l
  obtain ⟨g,d,v,rfl⟩ := r
  obtain ⟨a,p,m,c⟩ := first z h u
  obtain ⟨b,q,n,e⟩ := first z d v
  have w := SameGraph.same_start z t (square_start z h u c) (square_start z d v e)
  apply (arrow_eq z h u d v).mpr
  apply same_root h d p q w
  · intro i s
    exact (square_domain z h u p m s).symm.trans
      ((exists_congr (t i)).trans (square_domain z d v q n (w.symm.trans_le s)))
  have j := (t _ _).mp (hit z h u h u a)
  rw [w] at j ⊢
  exact (kappa_strictMono A z).injective (j.symm.trans (hit z d v d v b))

theorem square_inj {x y : Ar} (l : Lifted z x) (r : Lifted z y)
    (t : (A).app x x = (A).app y y) : x = y :=
  root z l r (fun _ _ => by rw [t])

theorem obstruction {x : Ar} (l : Lifted z x) :
    ¬(Preserves z ((A).app x x) ∧ Preserves z ((A).app ((A).app x x) x)) := by
  obtain ⟨f,h,u,rfl⟩ := l
  obtain ⟨a,p,m,c⟩ := first z h u
  rintro ⟨t,r⟩
  have w := criterion z h u h u p m
  obtain ⟨g,d,v,e⟩ := w.1.mpr (w.2.mp t)
  rw [e] at r
  have s := square_start z h u c
  rw [e] at s
  have q := (A).crit_fix (arrow z d v) _ ((kappa_strictMono A z m).trans_eq s.symm)
  rw [arrow_act] at q
  have y := (kappa_strictMono A z).injective q
  obtain ⟨k,z'⟩ := (tail_of_preserved z d v h u m r).translate d v
  have := z' a le_rfl
  omega

theorem no_closed (S : Set (Self ho)) (h : S.Nonempty)
    (l : ∀ x ∈ S, Lifted z x) : ¬∀ x ∈ S, ∀ y ∈ S, (A).app x y ∈ S := by
  obtain ⟨x,t⟩ := h
  intro d
  have r := d x t x t
  have w (a) (b : a ∈ S) := preserves z ((closure z a).mp (l a b))
  exact obstruction z (l x t) ⟨w _ r,w _ (d _ r x t)⟩

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.square_start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.root
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.square_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.obstruction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.no_closed
