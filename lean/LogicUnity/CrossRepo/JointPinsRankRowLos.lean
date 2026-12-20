import LogicUnity.CrossRepo.JointPinsRankRowUp

/-!
# Łoś's theorem for joint pins

If a pointwise row fails, lift one finite failure. Invert a single
good sample on that test and transport the proposed answer through
it. This would answer the failed test. Uniqueness then identifies the
pointwise relation with the native one at every width.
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

variable [WellFoundedLT P] {n : ℕ} {x y : ℕ → P}

theorem down (q : Shape n x y)
    (h : ∀ F : Finset P, (∀ p ∈ F, p < y n) →
      ∃ r, Response n x y (point G) (point G) F r) : point G n x y := by
  classical
  by_contra ne
  obtain ⟨F,w⟩ := lift_failure G q ne
  have l : ∀ p ∈ F, p < y n := below G (w.mono fun _ t => t.1)
  obtain ⟨r,j⟩ := h F l
  obtain ⟨s,⟨_,no⟩,k,t⟩ := finite_sample G (table n x y F r) w
  obtain ⟨a,b⟩ := covers n x y F r
  let f := fun p => G.val p s
  have v : ∀ z ∈ F.image f, ∃ p ∈ F, f p = z := fun _ u => Finset.mem_image.mp u
  haveI : Nonempty P := ⟨x 0⟩
  choose! g c d using v
  have m (p) (u : p ∈ F.image f) := (b _ (c p u)).1
  have z (p) (u : p ∈ F.image f) := (b _ (c p u)).2
  refine no ⟨fun p => f (r (g p)),?_,?_,?_,?_,?_⟩
  · intro p u q v i
    refine (k _ (z _ u) _ (z _ v)).mp (j.mono _ (c _ u) _ (c _ v) ((k _ (m _ u) _ (m _ v)).mpr ?_))
    change f (g p) < f (g q)
    rwa [d p u,d q v]
  · intro p u i
    have e : g p < x 0 := (k _ (m _ u) _ (entries a 0 (Nat.zero_le _)).1).mpr
      (show f (g p) < f (x 0) by rw [d p u]; exact i)
    change f (r (g p)) = p
    rw [j.fix _ (c _ u) e,d p u]
  · intro i u v
    change f (y i) ∈ F.image f at v
    have e : g (f (y i)) = y i := k.inj (m _ v) (entries a i u).2 (d _ v)
    have t := c _ v
    change f (r (g (f (y i)))) = f (x i)
    rw [e] at t ⊢
    rw [j.pin i u t]
  · intro p u
    exact (k _ (z _ u) _ (entries a n le_rfl).1).mp (j.bound _ (c _ u))
  intro l u v old sub
  have o := (t l (g ∘ u) (g ∘ v) (fun i w => ⟨m _ (sub i w).1,m _ (sub i w).2⟩)).mpr
    (old.congr (fun i w => (d _ (sub i w).1).symm) (fun i w => (d _ (sub i w).2).symm))
  have p := j.keep l _ _ o (fun i w => ⟨c _ (sub i w).1,c _ (sub i w).2⟩)
  exact (t l _ _ (fun i w => ⟨z _ (sub i w).1,z _ (sub i w).2⟩)).mp p

/-- Łoś's theorem for the entire native joint-pin relation. -/
theorem los (n : ℕ) (x y : ℕ → P) :
    E n x y ↔ G.AE {s | E n (vals G x s) (vals G y s)} :=
  (E_unique (point G) (fun _ _ _ => ⟨up G,fun t => down G t.1 t.2⟩) n x y).symm

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.los
