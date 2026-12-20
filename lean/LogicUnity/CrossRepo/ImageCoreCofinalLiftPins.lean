import LogicUnity.CrossRepo.ImageCoreCofinalLiftRuns

/-!
# Pins and gaps at a common first coordinate

A triple sends its pivot down to its head. These pairs compose,
since we can test through the second pivot and then through the first.
An incoming pin rules out an adjacent outgoing pivot. This excludes
all multi-pin rows whose first shifted gap is a successor step.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {zs : List Ω} {l : ℕ}
variable {F G : Finset Ω} {f : Ω → Ω}

def Pin (a b : Ω) : Prop := ∃ c, Fact [a,b,c] 1

def First (a : Ω) : Prop := ∀ r, ¬ Pin r a

theorem Pin.lt (v : Pin a b) : a < b := by
  obtain ⟨_,u⟩ := v
  exact (triple_shape u).1

theorem Pin.reach (v : Pin a b) : Reach a b := by
  obtain ⟨_,u⟩ := v
  exact triple u

theorem Pin.at_succ (v : Pin a b) (e : b ⋖ c) : Fact [a,b,c] 1 := by
  obtain ⟨_,u⟩ := v
  exact triple_drop u e

theorem Pin.test (v : Pin a b) (w : ∀ x ∈ F, x ≤ b) :
    ∃ f, PosCopy a F f ∧ f b = a ∧ ∀ x ∈ F, f x ≤ a := by
  obtain ⟨c,h⟩ := v
  obtain ⟨ab,bc⟩ := triple_shape h
  have u (x) (i : x ∈ insert b F) : x < c := by
    rcases Finset.mem_insert.mp i with rfl|j
    exacts [bc,(w _ j).trans_lt bc]
  obtain ⟨g,k,e,_⟩ := (triple_iff ab bc).mp h _ (Finset.mem_insert_self _ _) u
  refine ⟨g,posCopy_mono_subset k (Finset.subset_insert _ _),e,?_⟩
  intro x hx
  rcases (w x hx).lt_or_eq with l|rfl
  · exact ((k.1 _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ _) l).trans_eq e).le
  exact e.le

theorem Pin.trans (v : Pin a b) (w : Pin b c) : Pin a c := by
  classical
  obtain ⟨z,t⟩ := w
  have bc := (triple_shape t).1
  obtain ⟨y,e,_⟩ := first_successor (triple_shape t).2
  refine ⟨y,(triple_iff (v.lt.trans bc) e.1).mpr ?_⟩
  intro F hc bnd
  have le (x) (i : x ∈ F) : x ≤ c := le_of_not_gt fun gt => e.2 gt (bnd _ i)
  obtain ⟨f,k,hf,u⟩ := (show Pin b c from ⟨z,t⟩).test le
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have l (x) (i : x ∈ F.image f) : x ≤ b := by
    obtain ⟨r,j,rfl⟩ := Finset.mem_image.mp i
    exact u r j
  obtain ⟨g,j,hg,m⟩ := v.test l
  exact ⟨g ∘ f,posCopy_comp v.lt.le k sub j,by simp [hf,hg],
    fun _ i => (m _ (sub _ i)).trans_lt (v.lt.trans (bc.trans e.1))⟩

theorem Pin.first_below (v : Pin a b) : ∃ r, r ≤ a ∧ First r ∧ Pin r b := by
  let S := {z | Pin z b}
  have e : S.Nonempty := ⟨a,v⟩
  let r := wellFounded_lt.min S e
  have j : Pin r b := wellFounded_lt.min_mem S e
  refine ⟨r,wellFounded_lt.min_le (s:=S) v,?_,j⟩
  intro t ht
  exact wellFounded_lt.not_lt_min S (ht.trans j) ht.lt

theorem First.sparse (h : First a) : Sparse a :=
  ⟨∅,by simp,fun r _ _ t k => h r ⟨t,k⟩⟩

theorem first_of_stopped (h : Stopped a) : First a :=
  fun _ v => h _ v.lt v.reach

theorem Pin.no_prev (v : Pin a b) (p : Ω) : ¬ p ⋖ a := by
  obtain ⟨c,h⟩ := v
  exact fun e => no_triple_succ e _ _ h

/-- A triple ending at b with a sparse head below a precludes a pin
from b to a. Reflection would make a an immediate successor. -/
theorem Pin.no_sparse_roof (v : Pin a b) (low : r < a) (s : Sparse r) (q : Ω) :
    ¬ Fact [r,q,b] 1 := by
  intro u
  obtain ⟨rq,qb⟩ := triple_shape u
  obtain ⟨f,k,e,_⟩ := v.test (F:={r,q,b})
    (by simp [(rq.trans qb).le,qb.le])
  have t := k.2.2 [r,q,b] 1 (by simp) u
  simp only [List.map_cons,List.map_nil,e,k.2.1 _ (by simp) low] at t
  exact v.no_prev _ (s.triple_covBy t)

theorem Pin.no_adjacent_after (v : Pin r a) (t : Pin a b) : ¬ a ⋖ b := by
  obtain ⟨x,_,s,u⟩ := v.first_below
  exact fun e => t.no_sparse_roof u.lt s.sparse _ (u.at_succ e)

theorem Pin.first_of_adjacent (t : Pin a b) (e : a ⋖ b) : First a :=
  fun _ u => u.no_adjacent_after t e

/-- An adjacent first pivot excludes every further pin and all extra
space above the pivot, for every row starting at this same head. -/
theorem adjacent_rows (t : Pin a b) (e : a ⋖ b)
    (v : Fact zs l) (n : l+2 ≤ zs.length) (hd : zs[0]'(by omega) = a)
    (last : zs.getLast? = some z) : zs.length = l+2 ∧ zs[l]'(by omega) ⋖ z :=
  sparse_row v n last (hd.symm ▸ (t.first_of_adjacent e).sparse)

theorem no_second_pin_adjacent (v : Fact zs l) (n : l+3 ≤ zs.length) :
    ¬ zs[0]'(by omega) ⋖ zs[l]'(by omega) := by
  intro e
  have ne : zs ≠ [] := by intro t; simp [t] at n
  have last := List.getLast?_eq_some_getLast ne
  have t : Pin (zs[0]'(by omega)) (zs[l]'(by omega)) :=
    ⟨_,pivot_triple v (by omega) last⟩
  have := (adjacent_rows t e v (by omega) rfl last).1
  omega

/-- All predecessors can be tested together on the same lower image.
At each fixed sparse predecessor the image of the next point must
be the next point of the image. -/
theorem simultaneous_incoming (v : Pin a b) (e : a ⋖ c)
    (u : ∀ x ∈ F, x < a) (w : ∀ x ∈ G, Pin x a) :
    ∃ r < a, (∀ x ∈ F, x < r) ∧ ∃ t ≤ a, r < t ∧
      (∀ x ∈ G, Fact [x,r,t] 1) ∧ ((∃ x ∈ G, Sparse x) → r ⋖ t) := by
  classical
  have cb : c ≤ b := le_of_not_gt fun h => e.2 v.lt h
  let H := insert a (insert c (F ∪ G))
  have ma : a ∈ H := Finset.mem_insert_self _ _
  have mc : c ∈ H := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have subF : F ⊆ H := by intro x hx; simp [H,hx]
  have subG : G ⊆ H := by intro x hx; simp [H,hx]
  have bnd (y) (i : y ∈ H) : y ≤ b := by
    simp only [H,Finset.mem_insert,Finset.mem_union] at i
    rcases i with rfl|rfl|j|j
    exacts [v.lt.le,cb,(u _ j).le.trans v.lt.le,(w _ j).lt.le.trans v.lt.le]
  obtain ⟨f,k,_,m⟩ := v.test bnd
  have next := k.1 _ ma _ mc e.1
  have a' := next.trans_le (m _ mc)
  have rows (x) (i : x ∈ G) : Fact [x,f a,f c] 1 := by
    have t := k.2.2 [x,a,c] 1 (by simp [ma,mc,subG i]) ((w _ i).at_succ e)
    simpa only [List.map_cons,List.map_nil,k.2.1 _ (subG i) (w _ i).lt] using t
  refine ⟨_,a',fun _ i => (k.2.1 _ (subF i) (u _ i)).symm.trans_lt
    (k.1 _ (subF i) _ ma (u _ i)),_,m _ mc,next,rows,?_⟩
  rintro ⟨x,i,y⟩
  exact y.triple_covBy (rows x i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.trans
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.no_sparse_roof
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.first_of_adjacent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_second_pin_adjacent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.simultaneous_incoming
