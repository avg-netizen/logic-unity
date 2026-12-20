import LogicUnity.CrossRepo.ImageCoreCofinalLiftFreeVertices

/-!
# Simultaneous finite width truncation at a head

Move an uncapped head down to a predecessor of width n with global
cap n. Closedness of the incoming sets for each finite width permits
one choice retaining both signs of all widths through n and both
reach signs to every prescribed later point.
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

variable (reg : Reg Ω)

theorem width_guard (x : Ω) (n : ℕ) (G : Finset Ω) :
    ∃ F : Finset Ω, (∀ t ∈ F, t < x) ∧
      ∀ r < x, (∀ t ∈ F, t < r) →
        ∀ y ∈ G, x < y → ∀ m ≤ n, Width reg m r y → Width reg m x y := by
  classical
  let T := G ×ˢ Finset.range (n+1)
  have test (p : Ω × ℕ) : ∃ A : Finset Ω, (∀ t ∈ A, t < x) ∧
      ∀ r < x, (∀ t ∈ A, t < r) → x < p.1 → Width reg p.2 r p.1 → Width reg p.2 x p.1 := by
    by_cases u : x < p.1 ∧ ¬Width reg p.2 x p.1
    · have k : ¬Accum x (fun r => Width reg p.2 r p.1) := fun h => u.2 (width_closed u.1 h)
      unfold Accum at k
      push Not at k
      obtain ⟨F,m,w⟩ := k
      exact ⟨F,m,fun r l e _ t => (w r l e t).elim⟩
    exact ⟨∅,by simp,fun _ _ _ e _ => of_not_not fun w => u ⟨e,w⟩⟩
  choose A h k using test
  refine ⟨T.biUnion A,?_,?_⟩
  · intro t i
    obtain ⟨p,_,m⟩ := Finset.mem_biUnion.mp i
    exact h p _ m
  intro r l e y j z m v
  have sub : (y,m) ∈ T := Finset.mem_product.mpr ⟨j,Finset.mem_range.mpr (by omega)⟩
  exact k (y,m) _ l (fun a i => e _ (Finset.mem_biUnion.mpr ⟨_,sub,i⟩)) z

structure Replacement (n : ℕ) (G F : Finset Ω) (x r : Ω) : Prop where
  cap : Cap reg n r
  move : r = x ∨ Width reg n r x
  fixed : Cap reg n x → r = x
  above : ∀ a ∈ F, a < x → a < r
  width : ∀ y ∈ G, x < y → ∀ m ≤ n, Width reg m r y ↔ Width reg m x y
  reach : ∀ y ∈ G, x < y → (Reach r y ↔ Reach x y)

theorem cap_approx (x : Ω) (n : ℕ) (G F : Finset Ω) :
    ∃ r, Replacement reg n G F x r := by
  by_cases u : Cap reg n x
  · exact ⟨x,u,.inl rfl,fun _ => rfl,fun _ _ => id,by simp,by simp⟩
  unfold Cap at u
  push Not at u
  obtain ⟨y,w⟩ := u
  obtain ⟨A,m,h⟩ := width_guard reg x n G
  obtain ⟨B,j,t⟩ := simultaneous_bound x G
  let L := F.filter (· < x) ∪ (A ∪ B)
  have low (a) (i : a ∈ L) : a < x :=
    (Finset.mem_union.mp i).elim (fun q => (Finset.mem_filter.mp q).2)
      (fun q => (Finset.mem_union.mp q).elim (m _) (j _))
  obtain ⟨r,l,v,k,c⟩ := w.marker low
  have g := h _ l (fun _ i => v _ (Finset.mem_union_right _ (Finset.mem_union_left _ i)))
  have s := t _ l (fun _ i => v _ (Finset.mem_union_right _ (Finset.mem_union_right _ i)))
  exact ⟨r,c,.inr k,fun p => (p _ w).elim,fun _ i e =>
    v _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,e⟩)),
    fun _ i e _ d => ⟨g _ i e _ d,(k.mono d).trans⟩,fun _ i e =>
      ⟨(s _ i e).2,k.pin.reach.trans⟩⟩

variable {reg}

theorem Replacement.le (v : Replacement reg n G F x r) : r ≤ x :=
  v.move.elim Eq.le (fun h => h.lt.le)

theorem Replacement.rise (v : Replacement reg n G F x r) (s : ∀ y ∈ H, y < r)
    (j : ∀ y ∈ L, ∃ i ≤ n, y = run reg r i) :
    ∃ f, Copy r (H ∪ L) f ∧ ∀ i, f (run reg r i) = run reg x i := by
  rcases v.move with e|k
  · subst x
    exact ⟨id,copy_id _ _,fun _ => rfl⟩
  obtain ⟨f,t⟩ := translate_exists reg k.lt
  refine ⟨f,k.copy t ?_,t.move⟩
  intro y i
  rcases Finset.mem_union.mp i with l|l
  · exact (s _ l).le.trans (run_ge reg _ _)
  obtain ⟨m,u,rfl⟩ := j _ l
  exact (run_strict reg _).monotone u

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.width_guard
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cap_approx
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Replacement.rise

