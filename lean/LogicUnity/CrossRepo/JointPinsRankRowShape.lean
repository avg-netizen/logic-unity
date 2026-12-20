import LogicUnity.CrossRepo.JointPinsRankRowTrial

/-!
# Order and row shape on a common finite list
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace RowLos

open GenLos JointPins
open CompletionLos (Keeps)

universe v w z

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]
  {P : Type z} [LinearOrder P]
  (G : Pres Ω X D P)

def pairList (n : ℕ) (x y : ℕ → P) : List P :=
  ((List.range (n+1)).map x) ++ ((List.range (n+1)).map y)

variable {n : ℕ} {x y : ℕ → P} {L : List P} {s : X}

omit [LinearOrder P] in
theorem entries (sub : pairList n x y ⊆ L) (i) (h : i ≤ n) : x i ∈ L ∧ y i ∈ L := by
  have t := List.mem_range.mpr (Nat.lt_succ_of_le h)
  exact ⟨sub (List.mem_append_left _ (List.mem_map_of_mem t)),
    sub (List.mem_append_right _ (List.mem_map_of_mem t))⟩

omit [WellFoundedLT Ω] in
theorem shape (sub : pairList n x y ⊆ L) (k : Keeps L (G.val · s)) :
    Shape n x y ↔ Shape n (vals G x s) (vals G y s) := by
  have hx (i j) (l : i < j) (u : j ≤ n) : x i < x j ↔ vals G x s i < vals G x s j :=
    k _ (entries sub i (l.le.trans u)).1 _ (entries sub j u).1
  have hy (i j) (l : i < j) (u : j ≤ n) : y i < y j ↔ vals G y s i < vals G y s j :=
    k _ (entries sub i (l.le.trans u)).2 _ (entries sub j u).2
  have z (i) (u : i ≤ n) : x i ≤ y i ↔ vals G x s i ≤ vals G y s i :=
    not_lt.symm.trans ((not_congr (k _ (entries sub i u).2 _ (entries sub i u).1)).trans not_lt)
  exact ⟨fun h => ⟨fun i j l u => (hx i j l u).mp (h.left i j l u),
    fun i j l u => (hy i j l u).mp (h.right i j l u),fun i u => (z i u).mp (h.le i u)⟩,
    fun h => ⟨fun i j l u => (hx i j l u).mpr (h.left i j l u),
    fun i j l u => (hy i j l u).mpr (h.right i j l u),fun i u => (z i u).mpr (h.le i u)⟩⟩

theorem shaped (h : point G n x y) : Shape n x y := by
  obtain ⟨s,u,k⟩ := (G.ae_inter h (G.mono_ae (pairList n x y))).nonempty
  exact (shape G (s:=s) (List.Subset.refl _) k).mpr (E.shape u)

noncomputable def table (n : ℕ) (x y : ℕ → P) (F : Finset P) (r : P → P) : List P :=
  pairList n x y ++ (F.toList ++ F.toList.map r)

omit [LinearOrder P] in
theorem covers (n : ℕ) (x y : ℕ → P) (F : Finset P) (r : P → P) :
    pairList n x y ⊆ table n x y F r ∧
      ∀ a ∈ F, a ∈ table n x y F r ∧ r a ∈ table n x y F r := by
  refine ⟨fun _ => List.mem_append_left _,fun p hp => ?_⟩
  have t := Finset.mem_toList.mpr hp
  exact ⟨List.mem_append_right _ (List.mem_append_left _ t),
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem t))⟩

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.shaped
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.covers
