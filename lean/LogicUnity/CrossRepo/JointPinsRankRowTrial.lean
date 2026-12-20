import LogicUnity.CrossRepo.JointPinsRankRowPoint

/-!
# One sample for every row on a countable set

An additional large condition can be imposed on the sample. On finite
lists we impose order agreement at the same time.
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

def Same (S : Set P) (s : X) : Prop :=
  ∀ n (x y : ℕ → P), (∀ i ≤ n, x i ∈ S ∧ y i ∈ S) →
    (point G n x y ↔ E n (vals G x s) (vals G y s))

theorem of_tests {S : Set P} {s : X}
    (h : ∀ t : Trial S, s ∈ tests G Subtype.val t) : Same G S s := by
  intro n x y l
  obtain ⟨a,f⟩ := read_up_to (B:=fun p => p ∈ S) (x:=x) (fun i hi => (l i hi).1)
  obtain ⟨b,g⟩ := read_up_to (B:=fun p => p ∈ S) (x:=y) (fun i hi => (l i hi).2)
  let u := read Subtype.val a
  let v := read Subtype.val b
  have ex (i) (hi : i ≤ n) : vals G u s i = vals G x s i := congrArg (G.val · s) (f i hi)
  have ey (i) (hi : i ≤ n) : vals G v s i = vals G y s i := congrArg (G.val · s) (g i hi)
  have k : point G n u v ↔ E n (vals G u s) (vals G v s) := h ⟨n,a,b⟩
  exact ⟨fun t => (k.mp (point.congr G t (fun i hi => (f i hi).symm)
    (fun i hi => (g i hi).symm))).congr ex ey,
    fun t => point.congr G (k.mpr (t.congr (fun i hi => (ex i hi).symm)
      (fun i hi => (ey i hi).symm))) f g⟩

variable [WellFoundedLT P]

theorem sample (S : Set P) (c : S.Countable) {T : Set X} (h : G.AE T) :
    ∃ s ∈ T, Same G S s := by
  letI : Countable S := c.to_subtype
  let R : Unit ⊕ Trial S → Set X := Sum.elim (fun _ => T) (tests G Subtype.val)
  have l (i) : G.AE (R i) := by
    rcases i with a|a
    · exact h
    exact tests_ae G _ a
  obtain ⟨s,e⟩ := G.fusion' R l
  exact ⟨s,e (.inl ()),of_tests G fun t => e (.inr t)⟩

theorem finite_sample (L : List P) {T : Set X} (h : G.AE T) :
    ∃ s ∈ T, Keeps L (G.val · s) ∧ Same G {p | p ∈ L} s := by
  obtain ⟨s,⟨t,m⟩,e⟩ := sample G {p | p ∈ L} L.finite_toSet.countable (h.inter (G.mono_ae L))
  exact ⟨s,t,m,e⟩

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.of_tests
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.finite_sample
