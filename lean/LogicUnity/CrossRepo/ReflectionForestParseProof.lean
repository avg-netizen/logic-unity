import LogicUnity.CrossRepo.ReflectionForestFootprint
import LogicUnity.CrossRepo.ReflectionSignedForestSolver

/-! Structural completeness of the executable interval parser. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestParseProof
open TwoScaleAllocator ForestFootprint SignedForestSolver TwoScaleTransfer
abbrev Edge := ForestFootprint.Edge

def Nest (outer inner : Edge) : Prop := outer.1 < inner.1 ∧ inner.2 < outer.2

structure Wf (ps : RawPairs) (lo hi : ℕ) : Prop where
  fit : ∀ p∈ps, lo ≤ p.1 ∧ p.1+1 < p.2 ∧ p.2 < hi
  laminar : ∀ p∈ps, ∀ q∈ps, p=q ∨ p.2 < q.1 ∨ q.2 < p.1 ∨ Nest p q ∨ Nest q p
  depth : ∀ p∈ps, ∀ q∈ps, ∀ r∈ps, Nest p q → Nest q r → False

def FlatLimit (ps : RawPairs) : Prop := ∀ p∈ps, ∀ q∈ps, ¬ Nest p q

def Over (S : Shape) (ps : RawPairs) (lo hi : ℕ) : Prop :=
  S.size=hi-lo ∧ ∀ p, p∈S.links.map (shift lo) ↔ p∈ps

theorem shift_comp (i j : ℕ) : shift i ∘ shift j = shift (i+j) := by
  funext p
  cases p
  simp [shift,Nat.add_assoc]

theorem over_append {A B : Shape} {ps qs : RawPairs} {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k)
    (ha : Over A ps i j) (hb : Over B qs j k) : Over (append A B) (ps++qs) i k := by
  refine ⟨by simp only [append,ha.1,hb.1]; omega,?_⟩
  intro p
  simp only [append,List.map_append,List.map_map,shift_comp,List.mem_append,ha.2]
  have eq : i+A.size=j := by rw [ha.1]; omega
  rw [eq,hb.2]

theorem over_bracket {A : Shape} {ps : RawPairs} {i j : ℕ} (ij : i+1 ≤ j)
    (h : Over A ps (i+1) j) : Over (bracket A) ((i,j)::ps) i (j+1) := by
  refine ⟨by simp only [bracket,h.1]; omega,?_⟩
  intro p
  simp only [bracket,List.map_cons,List.map_map,shift_comp,List.mem_cons,h.2,shift,Nat.add_zero]
  have eq : i+(A.size+1)=j := by rw [h.1]; omega
  rw [eq]

theorem over_congr {A : Shape} {ps qs : RawPairs} {lo hi : ℕ}
    (h : Over A ps lo hi) (eq : ∀ p, p∈ps ↔ p∈qs) : Over A qs lo hi :=
  ⟨h.1,fun p => (h.2 p).trans (eq p)⟩

theorem empty_of_no_room {ps : RawPairs} {lo hi : ℕ} (h : Wf ps lo hi) (stop : hi ≤ lo) :
    Over emptyShape ps lo hi := by
  refine ⟨by simp [emptyShape,Nat.sub_eq_zero_of_le stop],?_⟩
  intro p
  exact iff_of_false (by simp [emptyShape]) (fun pm => by obtain ⟨a,b,c⟩ := h.fit p pm; omega)

theorem firstEnd_some {ps : RawPairs} {i hi j : ℕ} (h : firstEnd ps i hi=some j) :
    (i,j)∈ps ∧ i+1 < j ∧ j < hi := by
  unfold firstEnd at h
  obtain ⟨p,yes,ej⟩ := Option.map_eq_some_iff.mp h
  have pm := List.mem_of_find?_eq_some yes
  have passed := List.find?_some (p := fun q : Edge => decide (q.1=i ∧ i+1 < q.2 ∧ q.2 < hi)) yes
  have test : p.1=i ∧ i+1 < p.2 ∧ p.2 < hi := of_decide_eq_true passed
  rcases p with ⟨x,y⟩
  rcases test with ⟨rfl,b,c⟩
  change y=j at ej
  subst y
  exact ⟨pm,b,c⟩

theorem firstEnd_none {ps : RawPairs} {i hi : ℕ} (h : Wf ps i hi) (no : firstEnd ps i hi=none) :
    Wf ps (i+1) hi := by
  have none : ps.find? (fun p => decide (p.1=i ∧ i+1 < p.2 ∧ p.2 < hi))=none := by
    unfold firstEnd at no
    cases e : ps.find? (fun p => decide (p.1=i ∧ i+1 < p.2 ∧ p.2 < hi)) with
    | none => rfl
    | some p => rw [e] at no; cases no
  refine ⟨?_,h.laminar,h.depth⟩
  intro p pm
  obtain ⟨a,b,c⟩ := h.fit p pm
  have n := List.find?_eq_none.mp none p pm
  have ne : p.1≠i := fun e => n (decide_eq_true ⟨e,by omega,c⟩)
  exact ⟨by omega,by omega,c⟩

theorem following_wf {ps : RawPairs} {i hi j : ℕ} (h : Wf ps i hi) :
    Wf (following ps j) (j+1) hi := by
  refine ⟨?_,?_,?_⟩
  · intro p pm
    obtain ⟨old,jp⟩ := List.mem_filter.mp pm
    obtain ⟨_,mid,upper⟩ := h.fit p old
    exact ⟨of_decide_eq_true jp,mid,upper⟩
  · intro p pm q qm
    exact h.laminar p (List.mem_filter.mp pm).1 q (List.mem_filter.mp qm).1
  · intro p pm q qm r rm
    exact h.depth p (List.mem_filter.mp pm).1 q (List.mem_filter.mp qm).1 r (List.mem_filter.mp rm).1

theorem interior_wf {ps : RawPairs} {i hi j : ℕ} (h : Wf ps i hi) :
    Wf (interior ps i j) (i+1) j := by
  refine ⟨?_,?_,?_⟩
  · intro p pm
    obtain ⟨old,inside⟩ := List.mem_filter.mp pm
    obtain ⟨_,mid,_⟩ := h.fit p old
    have step : i < p.1 ∧ p.2 < j := of_decide_eq_true inside
    exact ⟨step.1,mid,step.2⟩
  · intro p pm q qm
    exact h.laminar p (List.mem_filter.mp pm).1 q (List.mem_filter.mp qm).1
  · intro p pm q qm r rm
    exact h.depth p (List.mem_filter.mp pm).1 q (List.mem_filter.mp qm).1 r (List.mem_filter.mp rm).1

theorem interior_flat {ps : RawPairs} {i hi j : ℕ} (h : Wf ps i hi) (root : (i,j)∈ps) :
    FlatLimit (interior ps i j) := by
  intro p pm q qm nested
  obtain ⟨pOld,inside⟩ := List.mem_filter.mp pm
  obtain ⟨qOld,_⟩ := List.mem_filter.mp qm
  have nest : i < p.1 ∧ p.2 < j := of_decide_eq_true inside
  exact h.depth _ root p pOld q qOld nest nested

theorem partition_head {ps : RawPairs} {i hi j : ℕ} (h : Wf ps i hi) (root : (i,j)∈ps) :
    ∀ p, p∈((i,j)::interior ps i j)++following ps j ↔ p∈ps := by
  intro p
  constructor
  · intro m
    rcases List.mem_append.mp m with left|right
    · rcases List.mem_cons.mp left with rfl|h
      · exact root
      · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp right).1
  · intro pm
    have pfit := h.fit p pm
    rcases h.laminar (i,j) root p pm with eq|right|left|nest|outer
    · exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl eq.symm))
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨pm,decide_eq_true right⟩)
    · change p.2 < i at left; omega
    · change i < p.1 ∧ p.2 < j at nest
      exact List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨pm,decide_eq_true nest⟩))
    · change p.1 < i ∧ j < p.2 at outer; omega

theorem no_interior_of_flat {ps : RawPairs} {i j : ℕ} (flat : FlatLimit ps) (root : (i,j)∈ps) :
    ∀ p, ¬ p∈interior ps i j := by
  intro p pm
  obtain ⟨old,h⟩ := List.mem_filter.mp pm
  have m : i < p.1 ∧ p.2 < j := of_decide_eq_true h
  exact flat _ root p old m

theorem no_interior_of_test {ps : RawPairs} {i j hi : ℕ} (valid : Wf ps i hi)
    (no : ¬ hasChild ps i j=true) : ∀ p, ¬ p∈interior ps i j := by
  intro p pm
  obtain ⟨old,h⟩ := List.mem_filter.mp pm
  have m : i < p.1 ∧ p.2 < j := of_decide_eq_true h
  have lt : p.1 < p.2 := by have f := valid.fit p old; omega
  exact no (List.any_eq_true.mpr ⟨p,old,decide_eq_true ⟨m.1,lt,m.2⟩⟩)

theorem flat_following {ps : RawPairs} {j : ℕ} (flat : FlatLimit ps) : FlatLimit (following ps j) :=
  fun p pm q qm => flat p (List.mem_filter.mp pm).1 q (List.mem_filter.mp qm).1

theorem over_free (i : ℕ) : Over ⟨1,[]⟩ [] i (i+1) :=
  ⟨by simp,by simp⟩

theorem over_pair {i j : ℕ} (ij : i+1 < j) :
    Over (flatToken (.pair (j-i-2))) [(i,j)] i (j+1) := by
  have inner : Over ⟨j-i-2+1,[]⟩ [] (i+1) j := ⟨by simp; omega,by simp⟩
  exact over_bracket ij.le inner

theorem partition_no_inner {ps : RawPairs} {i hi j : ℕ} (valid : Wf ps i hi)
    (root : (i,j)∈ps) (no : ∀ p, ¬p∈interior ps i j) :
    ∀ p, p∈[(i,j)]++following ps j ↔ p∈ps := by
  intro p
  simpa [no p] using partition_head valid root p

theorem flat_exact (hi fuel : ℕ) (ps : RawPairs) (i : ℕ)
    (enough : hi-i ≤ fuel) (valid : Wf ps i hi) (flat : FlatLimit ps) :
    Over (flatShape (parseFlat hi fuel ps i)) ps i hi := by
  induction fuel generalizing ps i with
  | zero =>
    have endp : hi ≤ i := by omega
    exact empty_of_no_room valid endp
  | succ fuel ih =>
    by_cases lo : i < hi
    · rw [parseFlat,if_pos lo]
      cases ep : firstEnd ps i hi with
      | none =>
        rw [flatShape]
        have right := ih ps (i+1) (by omega) (firstEnd_none valid ep) flat
        exact over_append (by omega) (by omega) (over_free i) right
      | some j =>
        obtain ⟨root,ij,jh⟩ := firstEnd_some ep
        rw [flatShape]
        have tail := ih (following ps j) (j+1) (by omega) (following_wf valid) (flat_following flat)
        exact over_congr (over_append (by omega) (by omega) (over_pair ij) tail)
          (partition_no_inner valid root (no_interior_of_flat flat root))
    · rw [parseFlat,if_neg lo]
      exact empty_of_no_room valid (by omega)

theorem flat_has_pair {body : List Flat} (nonempty : (flatShape body).links≠[]) :
    ∃ n, Flat.pair n∈body := by
  induction body with
  | nil => exact (nonempty rfl).elim
  | cons a as ih =>
    cases a with
    | pair n => exact ⟨n,List.mem_cons_self⟩
    | free =>
      have rest : (flatShape as).links≠[] := by
        intro e
        exact nonempty (by simp [flatShape,flatToken,append,e])
      obtain ⟨n,nm⟩ := ih rest
      exact ⟨n,List.mem_cons_of_mem _ nm⟩

theorem blocks_exact (hi fuel : ℕ) (ps : RawPairs) (i : ℕ)
    (enough : hi-i ≤ fuel) (valid : Wf ps i hi) :
    Over (shape (parseBlocks hi fuel ps i)) ps i hi ∧ Good (parseBlocks hi fuel ps i) := by
  induction fuel generalizing ps i with
  | zero =>
    exact ⟨empty_of_no_room valid (by omega),by simp [parseBlocks,Good]⟩
  | succ fuel ih =>
    by_cases lo : i < hi
    · rw [parseBlocks,if_pos lo]
      cases ep : firstEnd ps i hi with
      | none =>
        obtain ⟨right,good⟩ := ih ps (i+1) (by omega) (firstEnd_none valid ep)
        refine ⟨?_,?_⟩
        · rw [shape]; exact over_append (by omega) (by omega) (over_free i) right
        · intro b bm
          rcases List.mem_cons.mp bm with rfl|r
          · trivial
          · exact good b r
      | some j =>
        obtain ⟨root,ij,jh⟩ := firstEnd_some ep
        obtain ⟨tail,good⟩ := ih (following ps j) (j+1) (by omega) (following_wf valid)
        by_cases child : hasChild ps i j=true
        · dsimp only
          rw [if_pos child]
          have inner := flat_exact j (j-i-1) (interior ps i j) (i+1)
            (by omega) (interior_wf valid) (interior_flat valid root)
          refine ⟨?_,?_⟩
          · rw [shape]
            exact over_congr (over_append (by omega) (by omega) (over_bracket ij.le inner) tail)
              (partition_head valid root)
          · intro b bm
            rcases List.mem_cons.mp bm with rfl|rest
            · apply flat_has_pair
              intro empty
              obtain ⟨p,pm,test⟩ := List.any_eq_true.mp child
              obtain ⟨a,_,c⟩ := of_decide_eq_true test
              have mem : p∈interior ps i j := List.mem_filter.mpr ⟨pm,decide_eq_true ⟨a,c⟩⟩
              have h := (inner.2 p).mpr mem
              rw [empty] at h
              exact (List.not_mem_nil h)
            · exact good b rest
        · dsimp only
          rw [if_neg child]
          refine ⟨?_,?_⟩
          · rw [shape]
            exact over_congr (over_append (by omega) (by omega) (over_pair ij) tail)
              (partition_no_inner valid root (no_interior_of_test valid child))
          · intro b bm
            rcases List.mem_cons.mp bm with rfl|rest
            · trivial
            · exact good b rest
    · rw [parseBlocks,if_neg lo]
      exact ⟨empty_of_no_room valid (by omega),by simp [Good]⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestParseProof

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestParseProof.blocks_exact
