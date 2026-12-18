
import LogicUnity.CrossRepo.DotDoubleTreeLiveParent

namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent
open LogicUnity.TrackA LogicUnity.TrackA.Raw RankLowerBounds

/-- Size of the subtree rooted at each vertex, in ordinary raw row order. -/
def spans : F → List ℕ
  | .nil =>  []
  | .snoc i c =>  spans i ++ (size c+1) :: spans c

theorem spans_length (x : F) : (spans x).length=size x := by
  induction x <;>  simp_all [spans,size] <;>  omega

theorem size_app (x y : F) : size (append x y)=size x+size y := by
  induction y with
  | nil =>  simp [fapp,size]
  | snoc i c ih =>  simp [fapp,size,ih]; omega

theorem spans_app (x y : F) : spans (append x y)=spans x ++ spans y := by
  induction y with
  | nil =>  simp [fapp,spans]
  | snoc i c ih =>  simp [fapp,spans,ih,List.append_assoc]

@[simp] theorem spans_unit (c : F) : spans (unit c)=(size c+1)::spans c := rfl

theorem span_le (x : F) (i : ℕ) (hi : i < size x) :
    i+(spans x).getD i 0 ≤ size x := by
  induction x generalizing i with
  | nil =>  simp [size] at hi
  | snoc w c ihw ihc => 
    change i <  size w + size c+1 at hi
    rw [spans]
    by_cases h : i < size w
    · rw [List.getD_append _ _ _ _ (by simpa [spans_length] using h)]
      exact (ihw _ h).trans (by simp only [size]; omega)
    · rw [List.getD_append_right _ _ _ _ (by simpa [spans_length] using not_lt.mp h),spans_length]
      rcases (Nat.le_iff_lt_or_eq.mp (not_lt.mp h)) with l|e
      · have v : i-size w = i-size w-1+1 := by omega
        rw [v]
        have j := ihc (i-size w-1) (by omega)
        change i+(spans c).getD (i-size w-1) 0 ≤ size w+size c+1
        omega
      · subst i
        simp [size]
        omega

def Pos (x y : F) (f : ℕ→ℕ) := 
  (∀ i < size x, f i < size y) ∧
  (∀ i j, i < j → j < size x → f i < f j) ∧
  (∀ i j, i < j → j < size x → j < i+(spans x).getD i 0 →
     f j < f i + (spans y).getD (f i) 0)

def NoCross (x : F) (k : ℕ) := ∀ i j, i < k → k ≤ j → j < size x →
    i+(spans x).getD i 0 ≤ j

/-- A cut through a preorder list that crosses no ancestor interval is
exactly a split between roots, not a split inside one cyclic occurrence. -/
theorem split_at (x : F) (k : ℕ) (le : k ≤ size x) (h : NoCross x k) :
    ∃ p q, x=append p q ∧ size p=k := by
  induction x generalizing k with
  | nil =>  exact ⟨.nil,.nil,by rfl, by simp [size] at le; simp [size,le]⟩
  | snoc i c ih _ => 
    by_cases ki : k ≤ size i
    · obtain ⟨p,q,e,hs⟩ := ih k ki (by
        intro u v uk kv vi
        have ub : u < size i := uk.trans_le ki
        have q := h u v uk kv (vi.trans_le (by simp only [size]; omega))
        rw [spans,List.getD_append _ _ _ _ (by simpa [spans_length] using ub)] at q
        exact q)
      exact ⟨p,.snoc q c,by rw [e];rfl,hs⟩
    · have eq : k=size (.snoc i c) := by
        by_contra! ne
        have fit := h (size i) k (Nat.lt_of_not_ge ki) le_rfl (lt_of_le_of_ne le ne)
        simp only [spans,List.getD_eq_getElem?_getD,List.getElem?_append_right
          (by simp [spans_length] : (spans i).length ≤ size i),spans_length,Nat.sub_self] at fit
        simp only [←List.getD_eq_getElem?_getD] at fit
        simp only [List.getD_cons_zero,size] at fit ne le
        omega
      exact ⟨.snoc i c,.nil,rfl,eq.symm⟩

theorem first_tree {x : F} (h : x≠.nil) : ∃ c r, x=append (unit c) r := by
  induction x with
  | nil =>  exact (h rfl).elim
  | snoc i c ih _ => 
    by_cases ni : i=.nil
    · subst i; exact ⟨c,.nil,rfl⟩
    · obtain ⟨a,b,e⟩ := ih ni
      exact ⟨a,.snoc b c,by rw [e];rfl⟩

#print axioms split_at


private theorem getD_before (l r : List ℕ) (i : ℕ) (hi : i < l.length) :
    (l++r).getD i 0=l.getD i 0 := List.getD_append _ _ _ _ hi

private theorem getD_after (l r : List ℕ) (i : ℕ) (hi : l.length ≤ i) :
    (l++r).getD i 0=r.getD (i-l.length) 0 := by simp [List.getD_eq_getElem?_getD,List.getElem?_append_right hi]

theorem crossing_free {x y z : F} {f : ℕ→ℕ} (h : Pos x (append y z) f)
    {k : ℕ} (L : ∀ i < k,f i < size y) (R : ∀ i,size x > i → k ≤ i → size y ≤ f i) :
    NoCross x k := by
  intro i j ik kj jx
  by_contra! ij
  have iy := L i ik
  have jy := R j jx kj
  have z := h.2.2 i j (ik.trans_le kj) jx ij
  rw [spans_app,getD_before _ _ _ (by simpa [spans_length] using iy)] at z
  have contra : f i+(spans y).getD (f i) 0 ≤ f j := (span_le y (f i) iy).trans jy
  exact (not_lt_of_ge contra) z

theorem split_map {p q y z : F} {f : ℕ→ℕ} (h : Pos (append p q) (append y z) f)
    (L : ∀ i < size p,f i < size y)
    (R : ∀ i,size (append p q) > i → size p ≤ i → size y ≤ f i) :
    Pos p y f ∧ Pos q z (fun j =>  f (size p+j)-size y) := by
  have pt (i) (hi : i < size p) : i < size (append p q) := by rw [size_app];omega
  have qt (i) (hi : i < size q) : size p+i < size (append p q) := by rw [size_app];omega
  refine ⟨⟨L,fun i j e jL =>  h.2.1 i j e (pt j jL),?_⟩,⟨?_,?_,?_⟩⟩
  · intro i j ij hj rel
    have xp : i < size p := ij.trans hj
    have z := h.2.2 i j ij (pt j hj) (by
      rwa [spans_app,getD_before _ _ _ (by simpa [spans_length] using xp)])
    rwa [spans_app,getD_before _ _ _ (by simpa [spans_length] using L i xp)] at z
  · intro i hi
    have e := h.1 _ (qt i hi)
    rw [size_app] at e
    exact by have l := R _ (qt i hi) (by omega); dsimp; omega
  · intro i j ij hj
    have q := h.2.1 (size p+i) (size p+j) (by omega) (qt j hj)
    have bp := R _ (qt i (ij.trans hj)) (by omega)
    dsimp
    omega
  · intro i j ij hj rel
    have ip := R _ (qt i (ij.trans hj)) (by omega)
    have jp := R _ (qt j hj) (by omega)
    have hrel : size p+j < (size p+i)+(spans (append p q)).getD (size p+i) 0 := by
      rw [spans_app,getD_after _ _ _ (by simp [spans_length]),spans_length,Nat.add_sub_cancel_left]
      omega
    have ff := h.2.2 (size p+i) (size p+j) (by omega) (qt j hj) hrel
    rw [spans_app,getD_after _ _ _ (by simpa [spans_length] using ip),spans_length] at ff
    dsimp
    omega

theorem split_at_target {x y z : F} {f : ℕ→ℕ} (h : Pos x (append y z) f) :
    ∃ p q g, x=append p q ∧ Pos p y f ∧ Pos q z g := by
  classical
  have ex : ∃ k, k=size x ∨ (k < size x ∧ size y ≤ f k) := ⟨size x,Or.inl rfl⟩
  let k := Nat.find ex
  have ks : k=size x ∨ (k < size x ∧ size y ≤ f k) := Nat.find_spec ex
  have le : k ≤ size x := by rcases ks with e|e <;>  omega
  have L : ∀ i < k,f i < size y := by
    intro i ik
    by_contra! notL
    exact (Nat.find_min' ex (Or.inr ⟨ik.trans_le le,notL⟩)).not_gt ik
  have R : ∀ i,size x > i → k ≤ i → size y ≤ f i := by
    intro i ix ki
    rcases ks with e|⟨kx,kr⟩
    · omega
    rcases eq_or_lt_of_le ki with rfl|lt
    · exact kr
    · exact kr.trans (h.2.1 k i lt ix).le
  obtain ⟨p,q,e,sz⟩ := split_at x k le (crossing_free h L R)
  subst x
  rw [←sz] at L R
  exact ⟨p,q,fun j => f (size p+j)-size y,rfl,(split_map h L R).1,(split_map h L R).2⟩

theorem unit_pos_skip {x k : F} {f : ℕ→ℕ} (h : Pos x (unit k) f)
    (h0 : ∀ i < size x,0 < f i) : Pos x k (fun i=> f i-1) := by
  have len : size (unit k)=size k+1 := by simp [size]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have b := h.1 i hi
    rw [len] at b
    dsimp
    have l := h0 i hi
    omega
  · intro i j ij hj
    have b := h.2.1 i j ij hj
    dsimp
    have l := h0 i (ij.trans hj)
    omega
  · intro i j ij hj E
    have b := h.2.2 i j ij hj E
    have l := h0 i (ij.trans hj)
    have l' := h0 j hj
    rw [spans_unit,show f i=(f i-1)+1 by omega,List.getD_cons_succ] at b
    dsimp
    omega

theorem unit_pos_keep {c r k : F} {f : ℕ→ℕ} (h : Pos (append (unit c) r) (unit k) f)
    (h0 : f 0=0) : Pos (append c r) k (fun j =>  f (j+1)-1) := by
  have sz : size (append (unit c) r)=size (append c r)+1 := by rw [size_app,size_app];simp [size];omega
  have hi (i) (hi : i < size (append c r)) : i+1 < size (append (unit c) r) := by omega
  have nz (i) (bi : i < size (append c r)) : 0 < f (i+1) := by
    have x := h.2.1 0 (i+1) (by omega) (hi i bi)
    rwa [h0] at x
  have sk : size (unit k)=size k+1 := by simp [size]
  refine ⟨?_,?_,?_⟩
  · intro i ix
    have b := h.1 _ (hi i ix)
    rw [sk] at b
    have p := nz i ix
    dsimp
    omega
  · intro i j ij jx
    have b := h.2.1 (i+1) (j+1) (by omega) (hi j jx)
    have p := nz i (ij.trans jx)
    dsimp
    omega
  · intro i j ij jx e
    have et : j+1 < i+1+(spans (append (unit c) r)).getD (i+1) 0 := by
      rw [spans_app,spans_unit,List.cons_append,List.getD_cons_succ,←spans_app]
      omega
    have b := h.2.2 (i+1) (j+1) (by omega) (hi j jx) et
    have p := nz i (ij.trans jx)
    have q := nz j jx
    rw [spans_unit,show f (i+1)=(f (i+1)-1)+1 by omega,List.getD_cons_succ] at b
    dsimp
    omega

theorem blocks_of_positive {x y : F} {f : ℕ→ℕ} (h : Pos x y f) : Blocks x y := by
  induction n : size y using Nat.strong_induction_on generalizing x y f with
  | h n ih => 
    rename_i N
    by_cases x0 : x=.nil
    · subst x; exact .nil _
    cases y with
    | nil => 
      have pos : 0 < size x := by cases x <;>  simp_all [size] <;>  omega
      have B := h.1 0 pos
      simp [size] at B
    | snoc p c => 
      by_cases p0 : p=.nil
      · subst p
        change Pos x (unit c) f at h
        have sc : size c < N := by rw [←n];simp [size]
        by_cases h0 : f 0=0
        · obtain ⟨a,r,e⟩ := first_tree x0
          subst x
          exact .keep (ih (size c) sc (unit_pos_keep h h0) rfl)
        · have pos : ∀ i < size x,0 < f i := by
            intro i B
            cases i with
            | zero =>  exact Nat.pos_of_ne_zero h0
            | succ i =>  exact Nat.zero_lt_of_lt (h.2.1 0 _ (Nat.succ_pos _) B)
          exact .hide (ih (size c) sc (unit_pos_skip h pos) rfl)
      · have ps : 0 < size p := by cases p <;>  simp_all [size]
        change Pos x (append p (unit c)) f at h
        obtain ⟨a,b,g,e,l,r⟩ := split_at_target h
        subst x
        have pp : size p < N := by simp only [←n,size]; omega
        have cc : size (unit c) < N := by simp only [←n,size];omega
        exact .join (ih (size p) pp l rfl) (ih (size (unit c)) cc r rfl)

theorem positive_rank {x y : F} {f : ℕ→ℕ} (h : Pos x y f) : x.o ≤ y.o :=
  (blocks_of_positive h).rank

#print axioms crossing_free
#print axioms positive_rank

end LogicUnity.CrossRepo.DotDoubleTreeLiveParent
