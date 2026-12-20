import LogicUnity.CrossRepo.JointPinsRankRowShape

/-!
# Realizing supported finite sets in a presentation

A single supported family of finite tests has almost surely constant
size. Realize each of the finitely many entries using the presentation.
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

omit [WellFoundedLT Ω] in
theorem lift_set {N : D} (R : X → Finset Ω)
    (e : ∀ s s', G.Agr N s s' → R s = R s') :
    ∃ F : Finset P, G.AE {s | F.image (G.val · s) = R s} := by
  classical
  obtain ⟨d⟩ := G.ne
  let L := fun s => (R s).toList
  obtain ⟨n,hn⟩ := G.ae_nat_const (d:=N) (fun s => (L s).length)
    fun s s' a => by dsimp only [L]; rw [e s s' a]
  let g (i : ℕ) (s : X) := (L s).getD i d
  let p (i) := G.ofFn N (g i)
  have m (i : ℕ) : G.AE {s | G.val (p i) s = g i s} :=
    G.val_ofFn fun s s' a => by dsimp only [g,L]; rw [e s s' a]
  refine ⟨((List.range n).map p).toFinset, (hn.inter (G.ae_list (List.range n)
    (fun i => {s | G.val (p i) s = g i s}) fun i _ => m i)).mono ?_⟩
  rintro s ⟨(h : (L s).length = n),r⟩
  change ((List.range n).map p).toFinset.image (G.val · s) = R s
  have b (i) (t : i < (L s).length) : G.val (p i) s = (L s)[i] := by
    have k : G.val (p i) s = g i s := r i (List.mem_range.mpr (t.trans_eq h))
    rw [k]
    simp [g,List.getD_eq_getElem?_getD,t]
  ext x
  constructor
  · intro t
    obtain ⟨a,u,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨i,w,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
    have t := (List.mem_range.mp w).trans_eq h.symm
    rw [b i t]
    exact Finset.mem_toList.mp (List.getElem_mem t)
  intro t
  obtain ⟨i,w,rfl⟩ := List.mem_iff_getElem.mp (show x ∈ L s from Finset.mem_toList.mpr t)
  exact Finset.mem_image.mpr ⟨p i,List.mem_toFinset.mpr (List.mem_map_of_mem
    (List.mem_range.mpr (w.trans_eq h))),b i w⟩

omit [WellFoundedLT Ω] in
theorem below {F : Finset P} {a : P}
    (h : G.AE {s | ∀ z ∈ F.image (G.val · s), z < G.val a s}) :
    ∀ p ∈ F, p < a :=
  fun p hp => (G.lt_iff_ae p a).mpr (h.mono fun _ r => r _ (Finset.mem_image_of_mem _ hp))

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.lift_set
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.below
