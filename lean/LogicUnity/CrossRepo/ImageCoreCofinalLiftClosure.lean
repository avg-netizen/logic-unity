import LogicUnity.CrossRepo.ImageCoreCofinalLiftTree

/-!
# Closure of predecessors and exact sparse finite diagrams

For each target y the possible heads of pins into y are closed below y.
Reach has the same closure. Consequently every finite diagram of both
relations has a simultaneous exact copy at sparse points, weakly below
the original points and above all prescribed earlier parameters.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

omit [WellFoundedLT Ω] in
def Accum (x : Ω) (P : Ω → Prop) :=
  ∀ F : Finset Ω, (∀ a ∈ F, a < x) → ∃ r < x, (∀ a ∈ F, a < r) ∧ P r

theorem not_sparse_iff : ¬Sparse b ↔ Accum b (fun r => Pin r b) := by
  unfold Sparse Accum Pin
  push Not
  rfl

theorem reach_closed (ab : a ≤ b) (v : Accum a (fun r => Reach r b)) : Reach a b := by
  refine ⟨ab,?_⟩
  intro F u
  obtain ⟨r,e,m,t⟩ := v (F.filter (· < a)) (fun _ i => (Finset.mem_filter.mp i).2)
  obtain ⟨f,h,w⟩ := t.2 _ u
  exact ⟨f,⟨h.1,fun _ i j => h.2.1 _ i (m _ (Finset.mem_filter.mpr ⟨i,j⟩)),h.2.2⟩,
    fun _ i => (w _ i).trans e⟩

theorem pin_closed (ab : a < b) (v : Accum a (fun r => Pin r b)) : Pin a b := by
  obtain ⟨_,_,_,⟨c,k⟩⟩ := v ∅ (by simp)
  obtain ⟨d,j,_⟩ := first_successor (triple_shape k).2
  refine ⟨d,(triple_iff ab j.1).mpr ?_⟩
  intro F _ w
  obtain ⟨r,e,m,h⟩ := v (F.filter (· < a)) (fun _ i => (Finset.mem_filter.mp i).2)
  have lim (x) (i : x ∈ F) : x ≤ b := le_of_not_gt fun l => j.2 l (w _ i)
  obtain ⟨f,l,kf,u⟩ := h.test lim
  have small (x) (i : x ∈ F.image f) : x ≤ r := by
    obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp i
    exact u y q
  obtain ⟨g,lg,kg,s⟩ := raise_top (h.reach.trim e.le ab.le) small
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have q := posCopy_comp le_rfl l sub lg
  refine ⟨g ∘ f,⟨q.1,?_,q.2.2⟩,by simp [kf,kg],
    fun _ i => (s _ (sub _ i)).trans_lt (ab.trans j.1)⟩
  exact fun _ i l => q.2.1 _ i (m _ (Finset.mem_filter.mpr ⟨i,l⟩))

/-- A single finite set of earlier parameters rules out every
spurious positive pin or reach into the given finite set. -/
theorem simultaneous_bound (x : Ω) (G : Finset Ω) :
    ∃ L : Finset Ω, (∀ y ∈ L, y < x) ∧
      ∀ r < x, (∀ y ∈ L, y < r) → ∀ z ∈ G, x < z →
        (Pin r z → Pin x z) ∧ (Reach r z → Reach x z) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert z G _ ih =>
    obtain ⟨L,l,u⟩ := ih
    by_cases xz : x < z
    · have e : ∃ A : Finset Ω, (∀ y ∈ A, y < x) ∧
          ∀ r < x, (∀ y ∈ A, y < r) → Pin r z → Pin x z := by
        by_cases a : Pin x z
        · exact ⟨∅,by simp,fun _ _ _ _ => a⟩
        have n : ¬ Accum x (fun r => Pin r z) := fun v => a (pin_closed xz v)
        unfold Accum at n
        push Not at n
        obtain ⟨A,w,j⟩ := n
        exact ⟨A,w,fun _ e m h => (j _ e m h).elim⟩
      have k : ∃ B : Finset Ω, (∀ y ∈ B, y < x) ∧
          ∀ r < x, (∀ y ∈ B, y < r) → Reach r z → Reach x z := by
        by_cases b : Reach x z
        · exact ⟨∅,by simp,fun _ _ _ _ => b⟩
        have n : ¬ Accum x (fun r => Reach r z) := fun v => b (reach_closed xz.le v)
        unfold Accum at n
        push Not at n
        obtain ⟨B,w,j⟩ := n
        exact ⟨B,w,fun _ e m h => (j _ e m h).elim⟩
      obtain ⟨A,w,j⟩ := e
      obtain ⟨B,v,t⟩ := k
      refine ⟨L ∪ (A ∪ B),fun y i => (Finset.mem_union.mp i).elim (l y)
        (fun r => (Finset.mem_union.mp r).elim (w y) (v y)),?_⟩
      intro r rx m y i xy
      rcases Finset.mem_insert.mp i with h|h
      · rw [h]
        exact ⟨j _ rx (fun _ g => m _ (Finset.mem_union_right _ (Finset.mem_union_left _ g))),
          t _ rx (fun _ g => m _ (Finset.mem_union_right _ (Finset.mem_union_right _ g)))⟩
      exact u _ rx (fun _ g => m _ (Finset.mem_union_left _ g)) _ h xy
    refine ⟨L,l,fun _ e m _ i xy => u _ e m _
      ((Finset.mem_insert.mp i).resolve_left (fun h => xz (xy.trans_eq h))) xy⟩

theorem sparse_approx (x : Ω) (G F : Finset Ω) :
    ∃ r, Sparse r ∧ (r = x ∨ Pin r x) ∧ (∀ y ∈ F, y < x → y < r) ∧
      ∀ z ∈ G, x < z → (Pin r z ↔ Pin x z) ∧ (Reach r z ↔ Reach x z) := by
  by_cases v : Sparse x
  · exact ⟨x,v,.inl rfl,fun _ _ => id,by simp⟩
  obtain ⟨L,l,w⟩ := simultaneous_bound x G
  let A := L ∪ F.filter (· < x)
  have low (y) (i : y ∈ A) : y < x :=
    (Finset.mem_union.mp i).elim (l y) (fun j => (Finset.mem_filter.mp j).2)
  obtain ⟨q,_,m,h⟩ := not_sparse_iff.mp v A low
  obtain ⟨r,_,pin,u,s⟩ := h.least_above m
  refine ⟨r,s,.inr pin,fun _ i a =>
    u _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i,a⟩)),?_⟩
  intro z i a
  obtain ⟨p,t⟩ := w _ pin.lt (fun _ j => u _ (Finset.mem_union_left _ j)) _ i a
  exact ⟨⟨p,pin.trans⟩,⟨t,pin.reach.trans⟩⟩

structure SparseCopy (F G : Finset Ω) (f : Ω → Ω) : Prop where
  sparse : ∀ x ∈ G, Sparse (f x)
  below : ∀ x ∈ G, f x = x ∨ Pin (f x) x
  above : ∀ x ∈ G, ∀ a ∈ F ∪ G, a < x → a < f x
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y
  pin : ∀ x ∈ G, ∀ y ∈ G, Pin (f x) (f y) ↔ Pin x y
  reach : ∀ x ∈ G, ∀ y ∈ G, Reach (f x) (f y) ↔ Reach x y

theorem exact_sparse (F G : Finset Ω) : ∃ f, SparseCopy F G f := by
  choose f s j u w using (fun x => sparse_approx x G (F ∪ G))
  have down (x) : f x ≤ x := (j x).elim Eq.le (fun k => k.lt.le)
  have mono (x) (i : x ∈ G) (y) (_ : y ∈ G) (l : x < y) : f x < f y :=
    (down x).trans_lt (u y _ (Finset.mem_union_right _ i) l)
  refine ⟨f,fun x _ => s x,fun x _ => j x,fun x _ => u x,mono,?_,?_⟩
  · intro x i y m
    by_cases l : x < y
    · rw [← (w x y m l).1]
      rcases j y with e|e
      · rw [e]
      exact e.same_below (mono _ i _ m l)
    have no : ¬f x < f y := by
      intro t
      rcases (le_of_not_gt l).eq_or_lt with e|e
      · exact t.ne (congrArg f e.symm)
      exact t.not_gt (mono _ m _ i e)
    exact iff_of_false (fun h => no h.lt) (fun h => l h.lt)
  intro x i y m
  rcases lt_trichotomy x y with l|l|l
  · rw [← (w x y m l).2]
    rcases j y with e|e
    · rw [e]
    exact ⟨fun t => t.trans e.reach,fun t => t.trim (mono _ i _ m l).le e.lt.le⟩
  · rw [l]; exact iff_of_true (reach_refl _) (reach_refl _)
  exact iff_of_false (fun t => (mono _ m _ i l).not_ge t.1) (fun t => l.not_ge t.1)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reach_closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.simultaneous_bound
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.sparse_approx
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.exact_sparse
