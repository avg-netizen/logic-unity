import LogicUnity.CrossRepo.JointPinsWellorderIterateTransitive

/-!
# Recovering actual ordered pairs from first-order graph witnesses
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

theorem actual_pair {W : World.{v}} {p x y : W.Elem} (h : PairSet p x y) :
    p.val = {x.val,y.val} := by
  apply ZFSet.ext
  intro a
  rw [ZFSet.mem_pair]
  constructor
  · intro m
    let b : W.Elem := ⟨a,W.transitive.subset_of_mem p.prop m⟩
    exact ((h b).mp m).imp (congrArg World.Elem.val) (congrArg World.Elem.val)
  rintro (rfl|rfl)
  · exact (h x).mpr (.inl rfl)
  exact (h y).mpr (.inr rfl)

theorem actual_edge {W : World.{v}} {p x y : W.Elem} (h : Edge p x y) :
    ZFSet.pair x.val y.val ∈ p.val := by
  obtain ⟨q,⟨s,t,a,b,c⟩,m⟩ := h
  have e := actual_pair c
  rw [actual_pair a,actual_pair b] at e
  have f : ({x.val,x.val} : ZFSet) = {x.val} := by simp
  rw [f] at e
  rw [← (show q.val = ZFSet.pair x.val y.val from e)]
  exact m

theorem map_edge (e : M ↪ₑ[membership] N) (c x y : M) :
    Edge c x y ↔ Edge (e c) (e x) (e y) :=
  (Shared.edge (0 : Fin 3) 1 2).transfer e ![c,x,y]

theorem hit (u : Ar) (f : Space o ↪ₑ[membership] M) {d : O} {x : M}
    (h : Mem x (f (V d))) : ∃ y, Edge (f (graphAt u d)) x y ∧
      RawValue ho (f (graphAt u d)) x y := by
  have t : Shared
      (fun c : Fin 2 → Space o => ∀ a, Mem a (c 0) →
        ∃ b, Edge (c 1) a b ∧ RawValue ho (c 1) a b)
      (fun c : Fin 2 → M => ∀ a, Mem a (c 0) →
        ∃ b, Edge (c 1) a b ∧ RawValue ho (c 1) a b) := by
    apply Shared.all
    apply Shared.imp (Shared.member _ _)
    apply Shared.ex
    exact Shared.conj (Shared.edge _ _ _) (Shared.raw ho _ _ _)
  have r : ∀ a, Mem a (V d) → ∃ b, Edge (graphAt u d) a b ∧ RawValue ho (graphAt u d) a b :=
    fun a k => ⟨u.val a,edge_space.mpr ((graphAt_iff u d).mpr ⟨k,rfl⟩),
      (raw_space ho ..).mpr (graphAt_code u d a k)⟩
  exact (t.transfer f ![V d,graphAt u d]).mp r x h

#print axioms actual_pair
#print axioms actual_edge
#print axioms map_edge
#print axioms hit

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
