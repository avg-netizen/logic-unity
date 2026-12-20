import LogicUnity.CrossRepo.ImageCoreCofinalLiftAlternatives

/-!
# Confining a finite chain strictly inside an interval

A reserve consists of a chain above an anchor and a short witness at
each point of the chain. Minimize its first coordinate while keeping
both endpoints fixed. Even when the right endpoint is far below the
positive core, the minimized chain has a finite bound strictly inside
the interval beyond which the first coordinate cannot reach.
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

variable {u v : Ω → Ω}

/-- A chain of pins with room at each vertex for a separate outgoing
triple, all within the open interval (b,c). -/
structure Reserve (a b c : Ω) (G : Finset Ω) (f u v : Ω → Ω) : Prop where
  above : ∀ i ∈ G, b < f i
  pins : ∀ i ∈ G, Pin a (f i)
  chain : ∀ i ∈ G, ∀ j ∈ G, i < j → Pin (f i) (f j)
  triple : ∀ i ∈ G, Fact [f i,u i,v i] 1
  bound : ∀ i ∈ G, v i < c
  before : ∀ i ∈ G, ∀ j ∈ G, i < j → v i < f j

theorem Reserve.shape (k : Reserve a b c G f u v) (hx : x ∈ G) :
    f x < u x ∧ u x < v x := triple_shape (k.triple x hx)

theorem Reserve.upper (k : Reserve a b c G f u v) (hx : x ∈ G) :
    f x < c := ((k.shape hx).1.trans (k.shape hx).2).trans (k.bound x hx)

theorem Reserve.active (k : Reserve a b c G f u v) (hx : x ∈ G) :
    Pin (f x) (u x) := ⟨v x,k.triple _ hx⟩

variable (reg : Reg Ω)
include reg

/-- Move the tested coordinate to its minimum. Reaching past the
entire finite diagram would allow another decrease. -/
theorem Reserve.confine (k : Reserve a b c G f u v) (hx : x ∈ G) :
    ∃ g h l w, Reserve a b c G g h l ∧ g x ≤ w ∧ w < c ∧
      ∀ z, w < z → ¬ Reach (g x) z := by
  classical
  let S := {p | ∃ g h l, Reserve a b c G g h l ∧ g x = p}
  have ne : S.Nonempty := ⟨_,f,u,v,k,rfl⟩
  obtain ⟨g,h,l,t,m⟩ := wellFounded_lt.min_mem S ne
  let s := stepUp reg ∘ g
  let W := insert a (insert b (G.image g ∪ G.image h ∪ G.image l ∪ G.image s))
  have ia : a ∈ W := Finset.mem_insert_self _ _
  have ib : b ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ig (i) (r : i ∈ G) : g i ∈ W := by simp [W,Finset.mem_image_of_mem g r]
  have ih (i) (r : i ∈ G) : h i ∈ W := by simp [W,Finset.mem_image_of_mem h r]
  have il (i) (r : i ∈ G) : l i ∈ W := by simp [W,Finset.mem_image_of_mem l r]
  have iu (i) (r : i ∈ G) : s i ∈ W := by simp [W,Finset.mem_image_of_mem s r]
  have ls (i) (r : i ∈ G) : s i ≤ h i :=
    le_of_not_gt fun e => (cov_step reg _).2 (t.shape r).1 e
  have hl (i) (r : i ∈ G) := (t.shape r).2.trans (t.bound _ r)
  have inside (y) (hy : y ∈ W) : y < c := by
    simp only [W,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hy
    rcases hy with rfl|rfl|(((⟨i,r,rfl⟩|⟨i,r,rfl⟩)|⟨i,r,rfl⟩)|⟨i,r,rfl⟩)
    · exact (t.pins _ hx).lt.trans (t.upper hx)
    · exact (t.above _ hx).trans (t.upper hx)
    · exact t.upper r
    · exact hl i r
    · exact t.bound _ r
    · exact (ls _ r).trans_lt (hl _ r)
  have non : W.Nonempty := ⟨a,ia⟩
  refine ⟨g,h,l,W.max' non,t,W.le_max' _ (ig _ hx),inside _ (W.max'_mem non),?_⟩
  intro z hz rz
  obtain ⟨r,p,d⟩ := rz.2 W (fun _ j => (W.le_max' _ j).trans_lt hz)
  have fixed := p.2.1 a ia (t.pins _ hx).lt
  have fixed' := p.2.1 b ib (t.above _ hx)
  have test (i) (j : i ∈ G) (y) (z : y ∈ W) (pin : Pin y (g i)) : Pin (r y) (r (g i)) :=
    ⟨r (s i),p.2.2 [y,g i,s i] 1 (by simp [z,ig _ j,iu _ j])
      (pin.at_succ (cov_step reg _))⟩
  have t' : Reserve a b c G (r ∘ g) (r ∘ h) (r ∘ l) := by
    refine ⟨fun i j => fixed'.symm.trans_lt (p.1 _ ib _ (ig _ j) (t.above _ j)),?_,
      fun i j i' j' o => test _ j' _ (ig _ j) (t.chain _ j _ j' o),
      fun i j => p.2.2 [g i,h i,l i] 1 (by simp [ig _ j,ih _ j,il _ j]) (t.triple _ j),
      fun i j => (d _ (il _ j)).trans (t.upper hx),
      fun i j i' j' o => p.1 _ (il _ j) _ (ig _ j') (t.before _ j _ j' o)⟩
    intro i j
    simpa only [fixed,Function.comp_apply] using test _ j _ ia (t.pins _ j)
  have low : (r ∘ g) x ∈ S := ⟨_,_,_,t',rfl⟩
  exact (d _ (ig _ hx)).not_ge (m.le.trans (wellFounded_lt.min_le (s:=S) low))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Reserve.confine
