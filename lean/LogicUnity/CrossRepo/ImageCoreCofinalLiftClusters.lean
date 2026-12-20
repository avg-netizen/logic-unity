import LogicUnity.CrossRepo.ImageCoreCofinalLiftReservoirs

/-!
# Ordered forests of pins

A finite ordered forest has each vertex before its descendants and
each subtree contiguous. Cluster records an exact realization by pins
in a bounded interval, with one common anchor. Adjacent clusters can
be joined by verifying the pin relation on pairs across the cut.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

variable {P : Ω → Ω → Prop}

structure Forest (G : Finset Ω) (P : Ω → Ω → Prop) : Prop where
  lt : ∀ i ∈ G, ∀ j ∈ G, P i j → i < j
  trans : ∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G, P i j → P j k → P i k
  contig : ∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G, i < j → j < k → P i k → P i j

omit [WellFoundedLT Ω] in
theorem Forest.subset (t : Forest G P) (s : H ⊆ G) : Forest H P :=
  ⟨fun _ i _ j => t.lt _ (s i) _ (s j),fun _ i _ j _ k => t.trans _ (s i) _ (s j) _ (s k),
    fun _ i _ j _ k => t.contig _ (s i) _ (s j) _ (s k)⟩

structure Cluster (a b c : Ω) (G : Finset Ω) (P : Ω → Ω → Prop) (f : Ω → Ω) : Prop where
  above : ∀ i ∈ G, b < f i
  pins : ∀ i ∈ G, Pin a (f i)
  active : ∀ i ∈ G, ∃ u < c, Pin (f i) u
  strict : ∀ i ∈ G, ∀ j ∈ G, i < j → f i < f j
  rel : ∀ i ∈ G, ∀ j ∈ G, i < j → (Pin (f i) (f j) ↔ P i j)

theorem Cluster.upper (t : Cluster a b c G P f) (i : x ∈ G) : f x < c := by
  obtain ⟨_,s,k⟩ := t.active _ i
  exact k.lt.trans s

theorem Cluster.widen (t : Cluster a b c G P f) (s : d ≤ b) (w : c ≤ e) :
    Cluster a d e G P f := by
  refine ⟨fun i j => s.trans_lt (t.above _ j),t.pins,?_,t.strict,t.rel⟩
  intro i j
  obtain ⟨u,l,k⟩ := t.active i j
  exact ⟨_,l.trans_le w,k⟩

theorem Cluster.parent (t : Cluster p p c G P f) (s : b < p) (w : Pin a p) :
    Cluster a b c G P f :=
  ⟨fun _ j => s.trans (t.above _ j),fun _ j => w.trans (t.pins _ j),
    t.active,t.strict,t.rel⟩

theorem Cluster.join (t : Cluster a b c L P f) (w : Cluster a b c R P g)
    (cross : ∀ i ∈ L, ∀ j ∈ R, i < j ∧ f i < g j ∧ (Pin (f i) (g j) ↔ P i j)) :
    ∃ h, Cluster a b c (L ∪ R) P h ∧ (∀ i ∈ L, h i = f i) ∧ ∀ j ∈ R, h j = g j := by
  let h i := if i ∈ L then f i else g i
  have l (i) (m : i ∈ L) : h i = f i := if_pos m
  have r (i) (m : i ∈ R) : h i = g i := if_neg fun u => (cross _ u _ m).1.false
  have pairs (i) (m : i ∈ L ∪ R) (j) (n : j ∈ L ∪ R) (ij : i < j) :
      h i < h j ∧ (Pin (h i) (h j) ↔ P i j) := by
    rcases Finset.mem_union.mp m with im|im <;> rcases Finset.mem_union.mp n with jm|jm
    · rw [l _ im,l _ jm]
      exact ⟨t.strict _ im _ jm ij,t.rel _ im _ jm ij⟩
    · rw [l _ im,r _ jm]
      exact (cross _ im _ jm).2
    · exact (ij.asymm (cross _ jm _ im).1).elim
    rw [r _ im,r _ jm]
    exact ⟨w.strict _ im _ jm ij,w.rel _ im _ jm ij⟩
  refine ⟨h,⟨?_,?_,?_,fun i m j n ij => (pairs i m j n ij).1,
    fun i m j n ij => (pairs i m j n ij).2⟩,l,r⟩
  · intro i m
    rcases Finset.mem_union.mp m with u|u
    exacts [(t.above i u).trans_eq (l _ u).symm,(w.above i u).trans_eq (r _ u).symm]
  · intro i m
    rcases Finset.mem_union.mp m with u|u
    · rw [l _ u]
      exact t.pins _ u
    rw [r _ u]
    exact w.pins _ u
  intro i m
  rcases Finset.mem_union.mp m with u|u
  · rw [l _ u]
    exact t.active _ u
  rw [r _ u]
  exact w.active _ u

theorem Cluster.cons (t : Cluster p p c G P f) (s : b < p) (w : Pin a p)
    (out : ∃ u < c, Pin p u) (root : ∀ y ∈ G, x < y ∧ P x y) :
    ∃ h, Cluster a b c (insert x G) P h ∧ h x = p := by
  have first : Cluster a b c {x} P (fun _ => p) := by
    exact ⟨fun _ _ => s,fun _ _ => w,fun _ _ => out,by simp,by simp⟩
  have cross (i) (u : i ∈ ({x} : Finset Ω)) (j) (v : j ∈ G) :
      i < j ∧ p < f j ∧ (Pin p (f j) ↔ P i j) := by
    rw [Finset.mem_singleton.mp u]
    exact ⟨(root _ v).1,t.above _ v,iff_of_true (t.pins _ v) (root _ v).2⟩
  obtain ⟨h,k,e,_⟩ := first.join (t.parent s w) cross
  exact ⟨h,by simpa only [Finset.singleton_union] using k,e x (Finset.mem_singleton_self _)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cluster.join
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cluster.cons
