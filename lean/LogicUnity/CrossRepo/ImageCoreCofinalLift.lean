import LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot

/-!
# Which rows can start at a stopped point?

Every genuine shift projects to its first pin. Testing only up to that
pin truncates the resulting triple to the immediate successor of the
pivot. If the original roof was larger, the lower triple must itself
reflect. This forces incoming triples from arbitrarily close below the
head. The argument also covers all completion rows.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreEscapeBandAndSignedLimit

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t x y z : Ω} {xs ys zs : List Ω} {i l : ℕ}
variable {F G : Finset Ω} {f : Ω → Ω}

theorem first_successor (h : b < c) : ∃ t, b ⋖ t ∧ t ≤ c := by
  let H : Set Ω := {t | b < t}
  have ne : H.Nonempty := ⟨c,h⟩
  exact ⟨wellFounded_lt.min H ne,
    ⟨wellFounded_lt.min_mem H ne,fun _ hk => wellFounded_lt.not_lt_min H hk⟩,
    wellFounded_lt.min_le (s:=H) h⟩

theorem triple_shape (h : Fact [a,b,c] 1) : a < b ∧ b < c := by
  have pw := (fact_shape h).1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at pw
  exact ⟨pw.1.1,pw.2.1⟩

/-- The exact finite positive test for a triple. The pivot is always tested. -/
theorem triple_iff (ab : a < b) (bc : b < c) : Fact [a,b,c] 1 ↔
    ∀ F : Finset Ω, b ∈ F → (∀ x ∈ F, x < c) →
      ∃ f, PosCopy a F f ∧ f b = a ∧ ∀ x ∈ F, f x < c := by
  constructor
  · intro h F hb hf
    obtain ⟨f,k,m,e,g,u⟩ := bounded_refl (xs:=[a,b]) (l:=1)
      (by simp [bc,ab.trans bc]) (fact_unfold (c:=c) rfl h).1.2.1 hf
    refine ⟨f,⟨m,?_,fun ys n s r => u ys n r s⟩,g 0 a b rfl rfl hb,k⟩
    exact fun x v lt => e _ v (by simp [lt,lt.trans ab])
  intro k
  apply fact_of_basic (c:=c) rfl _ (fun h => by have := h.2; omega)
  refine ⟨⟨by simp [ab,bc,ab.trans bc],by decide,by simp⟩,?_,by omega⟩
  intro F hf
  have h' : ∀ x ∈ insert b F, x < c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|v
    exacts [bc,hf _ v]
  obtain ⟨f,e,g,u⟩ := k (insert b F) (Finset.mem_insert_self _ _) h'
  have sub := Finset.subset_insert b F
  refine ⟨f,fun x hx y hy => e.1 _ (sub hx) _ (sub hy),
    fun x hx t => e.2.1 _ (sub hx) (t a (by simp)),?_,?_⟩
  · intro i x y hx hy _
    cases i with
    | zero => simp at hx hy; subst x; subst y; exact g
    | succ i => simp at hy
  intro ys m v onF
  exact ⟨e.2.2 ys m (fun _ s => sub (onF _ s)) v.1, fun d hd => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
    exact u x (sub (onF _ hx))⟩

theorem pivot_order (h : Fact zs l) (v : l + 2 ≤ zs.length) (last : zs.getLast? = some c) :
    zs[0]'(by omega) < zs[l]'(by omega) ∧ zs[l]'(by omega) < c := by
  have k := fact_shape h
  refine ⟨List.pairwise_iff_getElem.mp k.1 _ _ _ _ k.2.1,?_⟩
  have ne : zs ≠ [] := by intro e; simp [e] at v
  rw [List.getLast?_eq_some_getLast ne] at last
  rw [← Option.some.inj last,List.getLast_eq_getElem ne]
  exact List.pairwise_iff_getElem.mp k.1 _ _ _ _ (by omega)

/-- Forget every pin except the first, at the original roof. -/
theorem pivot_triple (h : Fact zs l) (v : l + 2 ≤ zs.length) (last : zs.getLast? = some c) :
    Fact [zs[0]'(by omega),zs[l]'(by omega),c] 1 := by
  obtain ⟨ab,bc⟩ := pivot_order h v last
  refine (triple_iff ab bc).mpr ?_
  intro F hb hf
  have sub : ∀ y ∈ zs.dropLast, y < c := by
    have ne : zs ≠ [] := by intro e; simp [e] at v
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last]
    exact before_last (xs:=zs.dropLast) (l:=l) (by rw [List.dropLast_append_getLast ne]; exact h)
  obtain ⟨f,t,m,e,g,u⟩ := bounded_refl sub (fact_unfold last h).1.2.1 hf
  have idx (i : ℕ) (q : i+1 < zs.length) :
      zs.dropLast[i]? = some (zs[i]'(by omega)) := by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  refine ⟨f,⟨m,?_,fun ys n s r => u ys n r s⟩,
    g 0 _ _ (idx 0 (by omega)) (by simpa using idx l (by omega)) hb,t⟩
  intro x hx w
  apply e _ hx
  intro y hy
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast hy)
  exact w.trans_le (low_of_at (fact_shape h).1 k (Nat.zero_le _) le_rfl)

/-- The same triple works with the smallest possible roof. -/
theorem triple_drop (h : Fact [a,b,c] 1) (s : b ⋖ t) : Fact [a,b,t] 1 := by
  obtain ⟨ab,bc⟩ := triple_shape h
  refine (triple_iff ab s.1).mpr ?_
  intro F hb hf
  have r (x) (hx : x ∈ F) : x ≤ b := le_of_not_gt fun z => s.2 z (hf _ hx)
  obtain ⟨f,k,e,_⟩ := (triple_iff ab bc).mp h F hb (fun x hx => (r x hx).trans_lt bc)
  refine ⟨f,k,e,?_⟩
  intro x hx
  rcases (r x hx).lt_or_eq with l|rfl
  · exact ((k.1 _ hx _ hb l).trans_eq e).trans (ab.trans s.1)
  exact e.trans_lt (ab.trans s.1)


/-- Every shorter roof of the same triple reflects at once. -/
theorem reflect_roofs (h : Fact [a,b,c] 1) (T L : Finset Ω)
    (ht : ∀ t ∈ T, t < c ∧ Fact [a,b,t] 1) (hl : ∀ x ∈ L, x < a) :
    ∃ r < a, (∀ x ∈ L, x < r) ∧ ∃ g : Ω → Ω,
      (∀ t ∈ T, ∀ z ∈ T, t < z → g t < g z) ∧
      ∀ t ∈ T, g t < c ∧ Fact [r,a,g t] 1 := by
  obtain ⟨ab,bc⟩ := triple_shape h
  let W := insert a (insert b (T ∪ L))
  have ha : a ∈ W := by simp [W]
  have hb : b ∈ W := by simp [W]
  have cT : T ⊆ W := by intro t k; simp [W,k]
  have cL : L ⊆ W := by intro x k; simp [W,k]
  have w : ∀ x ∈ W, x < c := by
    intro x hx
    simp only [W,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl|rfl|s|s
    exacts [ab.trans bc,bc,(ht _ s).1,(hl _ s).trans (ab.trans bc)]
  obtain ⟨f,k,e,t⟩ := (triple_iff ab bc).mp h W hb w
  refine ⟨f a,(k.1 _ ha _ hb ab).trans_eq e,?_,f,
    fun _ i _ j => k.1 _ (cT i) _ (cT j),?_⟩
  · intro x hx
    exact (k.2.1 _ (cL hx) (hl _ hx)).symm.trans_lt (k.1 _ (cL hx) _ ha (hl _ hx))
  intro z hz
  refine ⟨t _ (cT hz),?_⟩
  have q := k.2.2 [a,b,z] 1 (by simp [ha,hb,cT hz]) (ht z hz).2
  simpa only [List.map_cons,List.map_nil,e] using q

/-- A roof with room above the pivot forces incoming triples cofinal below
the head. All these triples have the head itself as their pivot. -/
theorem incoming (h : Fact [a,b,c] 1) (gap : ¬ b ⋖ c) (L : Finset Ω)
    (hl : ∀ x ∈ L, x < a) :
    ∃ r < a, (∀ x ∈ L, x < r) ∧ ∃ z < c, Fact [r,a,z] 1 := by
  obtain ⟨t,s,tc⟩ := first_successor (triple_shape h).2
  have v : t < c := tc.lt_of_ne (fun e => gap (e ▸ s))
  obtain ⟨r,w,m,f,_,t'⟩ := reflect_roofs h {t} L
    (by intro y hy; rw [Finset.mem_singleton.mp hy]; exact ⟨v,triple_drop h s⟩) hl
  exact ⟨r,w,m,f t,t' t (Finset.mem_singleton_self _)⟩

/-- No incoming triples sufficiently close below the head. Every stopped
point satisfies this, as does every point with finitely many predecessors
reaching it, even in the middle of a component. -/
def Sparse (a : Ω) : Prop :=
  ∃ L : Finset Ω, (∀ x ∈ L, x < a) ∧
    ∀ r < a, (∀ x ∈ L, x < r) → ∀ z, ¬ Fact [r,a,z] 1

theorem sparse_of_stopped (h : Stopped a) : Sparse a :=
  ⟨∅,by simp,fun _ v _ _ u => h _ v (triple u)⟩

theorem sparse_of_finite (h : {r | r < a ∧ Reach r a}.Finite) : Sparse a := by
  classical
  refine ⟨h.toFinset,fun x v => (h.mem_toFinset.mp v).1,?_⟩
  intro r v w z k
  exact (lt_irrefl r) (w r (h.mem_toFinset.mpr ⟨v,triple k⟩))

theorem Sparse.triple_covBy (s : Sparse a) (h : Fact [a,b,c] 1) : b ⋖ c := by
  obtain ⟨L,l,e⟩ := s
  by_contra v
  obtain ⟨r,k,t,z,_,q⟩ := incoming h v L l
  exact e r k t z q

/-- At a sparse head a nontrivial row has a single pin, and its roof
immediately follows the pivot. -/
theorem sparse_row (h : Fact zs l) (v : l + 2 ≤ zs.length) (last : zs.getLast? = some c)
    (s : Sparse (zs[0]'(by omega))) :
    zs.length = l + 2 ∧ zs[l]'(by omega) ⋖ c := by
  have u := s.triple_covBy (pivot_triple h v last)
  refine ⟨?_,u⟩
  by_contra k
  have ne : zs ≠ [] := by intro e; simp [e] at v
  rw [List.getLast?_eq_some_getLast ne] at last
  have pw := (fact_shape h).1
  apply u.2 (List.pairwise_iff_getElem.mp pw l (l+1) _ (by omega) (by omega))
  rw [← Option.some.inj last,List.getLast_eq_getElem ne]
  exact List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)

theorem stopped_row (h : Fact zs l) (v : l + 2 ≤ zs.length) (last : zs.getLast? = some c)
    (s : Stopped (zs[0]'(by omega))) :
    zs.length = l + 2 ∧ zs[l]'(by omega) ⋖ c :=
  sparse_row h v last (sparse_of_stopped s)

theorem sparse_not_suitable (h : Fact (xs ++ [c]) l) (hd : xs.head? = some p)
    (s : Sparse p) : ¬ Suitable (xs ++ [c]) l := by
  intro q
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp hd
  have n := q.1
  have t := q.2
  have e := (sparse_row h (by omega) (c:=c) List.getLast?_concat s).1
  omega

theorem sparse_closed (s : Sparse p) (d : Ω) : ClosedHead d p := by
  intro xs l e t
  obtain ⟨z,_,g⟩ := t.first
  exact t.nonsuitable (by simpa only [Suitable,List.length_append,List.length_singleton]
    using sparse_not_suitable g e s)

theorem sparse_no_escape (s : Sparse p) (d : Ω) : ¬ EscapeAt d p := by
  rintro ⟨xs,l,_,e,h,t,_⟩
  exact sparse_not_suitable (sparse_closed s d _ _ e h) e s t

theorem stopped_no_escape (s : Stopped p) (d : Ω) : ¬ EscapeAt d p :=
  sparse_no_escape (sparse_of_stopped s) d

/-- A shaped row with exactly one shifted pin reduces to a triple.
The intervening entries impose no further tests. -/
theorem one_pin_iff (s : ShapedFacts.Shape zs l) (n : zs.length = l+2)
    (last : zs.getLast? = some c) :
    Fact zs l ↔ Fact [zs[0]'(by omega),zs[l]'(by omega),c] 1 := by
  refine ⟨fun h => pivot_triple h n.ge last,?_⟩
  intro h
  obtain ⟨ab,bc⟩ := triple_shape h
  apply fact_of_basic last _ (fun q => by have := q.1; have := q.2; omega)
  refine ⟨s,?_,by omega⟩
  intro F k
  let b := zs[l]'(by omega)
  have cf : ∀ x ∈ insert b F, x < c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | w
    exacts [bc,k x w]
  obtain ⟨f,m,kb,w⟩ := (triple_iff ab bc).mp h _ (Finset.mem_insert_self b F) cf
  have sub := Finset.subset_insert b F
  refine ⟨f,fun _ i _ j => m.1 _ (sub i) _ (sub j),?_,?_,?_⟩
  · intro x hx u
    apply m.2.1 _ (sub hx)
    apply u
    exact List.mem_of_getElem? (i:=0)
      (by rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)])
  · intro i x y ex ey _
    rw [List.getElem?_dropLast] at ey
    have le : i+l+1 < zs.length := by
      by_contra q
      rw [if_neg (by omega)] at ey
      contradiction
    have iz : i = 0 := by omega
    subst i
    rw [Nat.zero_add,if_pos (by omega),List.getElem?_eq_getElem (by omega)] at ey
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)] at ex
    rw [← Option.some.inj ey,← Option.some.inj ex]
    exact kb
  intro ys j v t
  exact ⟨m.2.2 _ _ (fun _ i => sub (t _ i)) v.1,fun d hd => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
    exact w _ (sub (t _ hx))⟩

theorem sparse_iff (s : ShapedFacts.Shape zs l) (n : l+2 ≤ zs.length)
    (last : zs.getLast? = some c) (ha : Sparse (zs[0]'(by omega))) :
    Fact zs l ↔ zs.length = l+2 ∧ Fact [zs[0]'(by omega),zs[l]'(by omega),c] 1 :=
  ⟨fun h => ⟨(sparse_row h n last ha).1,pivot_triple h n last⟩,
    fun h => (one_pin_iff s h.1 last).mpr h.2⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pivot_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reflect_roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stopped_row
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.sparse_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.sparse_iff
