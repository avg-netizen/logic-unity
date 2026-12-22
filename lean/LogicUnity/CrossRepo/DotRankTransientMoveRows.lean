import LogicUnity.TrackA.RawRank3
import LogicUnity.CrossRepo.BOPathProductRows

namespace LogicUnity.CrossRepo.DotRankTransientMoveRows

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawFrozenSuffixCopy
open LogicUnity.CrossRepo.BOPath.Above.Product
open U3

/-- Literal ownership and the linked-row grammar at a chosen starting address. -/
structure Laid (i : ℕ) (X : Pat) : Prop where
  rows : ∀ k (h : k < X.length), RowAt (i+k) X[k]
  linked : Linked X

theorem Laid.nil (i : ℕ) : Laid i [] :=
  ⟨fun k h => (Nat.not_lt_zero _ h).elim,fun _ h => (List.not_mem_nil h).elim⟩

theorem Laid.single {i : ℕ} {r : Row × ℕ} (V : RowAt i r) (F : Form r) : Laid i [r] := by
  refine ⟨?_,?_⟩
  · intro k h
    have Z : k = 0 := by simp at h; omega
    subst k
    simpa using V
  · intro s h
    obtain rfl : s = r := List.mem_singleton.mp h
    exact F

theorem Laid.append {i : ℕ} {X Y : Pat} (H : Laid i X)
    (K : Laid (i+X.length) Y) : Laid i (X++Y) := by
  refine ⟨?_,Linked.cat.mpr ⟨H.linked,K.linked⟩⟩
  intro k h
  by_cases A : k < X.length
  · rw [List.getElem_append_left A]
    exact H.rows k A
  · have L : k-X.length < Y.length := by simp only [List.length_append] at h; omega
    rw [List.getElem_append_right (by omega)]
    have E : i + X.length + (k-X.length) = i+k := by omega
    exact E ▸ K.rows _ L

theorem laid_node {a i : ℕ} (A : 3 ≤ a) (I : a < i) : Laid i [nodeRow a i] := by
  have N : a ≠ 0 := by omega
  rw [nodeRow,if_neg N]
  refine Laid.single ⟨?_,by change 3 ≤ 6; decide,?_,?_,by change StepAllowed 6 3; norm_num [StepAllowed]⟩
    (Form.link (w:=[a,i,i+1]) rfl ?_)
  · simp [Increasing,List.pairwise_cons]
    omega
  · rfl
  · rfl
  · intro z m
    simp at m
    rcases m with rfl | rfl | rfl <;> omega

theorem laid_unit {u a i : ℕ} (U : 3 ≤ u) (V : u < a) (I : a < i) :
    Laid i [([u,a,i,i+1],1)] := by
  refine Laid.single ⟨?_,by change 3 ≤ 4; decide,?_,?_,by change StepAllowed 4 1; norm_num [StepAllowed]⟩
    (Form.upper ⟨?_,by change 1 + 3 ≤ 4; decide⟩)
  · simp [Increasing,List.pairwise_cons]
    omega
  · rfl
  · rfl
  · intro z m
    simp at m
    rcases m with rfl | rfl | rfl | rfl <;> omega

theorem laid_transfer {u v a i : ℕ} (U : 3 ≤ u) (V : u < v) (A : v < a) (I : a < i) :
    Laid i [([u,v,a,i,i+1],2)] := by
  refine Laid.single ⟨?_,by change 3 ≤ 5; decide,?_,?_,by change StepAllowed 5 2; norm_num [StepAllowed]⟩
    (Form.upper ⟨?_,by change 2 + 3 ≤ 5; decide⟩)
  · simp [Increasing,List.pairwise_cons]
    omega
  · rfl
  · rfl
  · intro z m
    simp at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Ordinary contexts and continuation contexts transport the literal row
grammar together; the hypotheses are about addresses, not values/ranks. -/
theorem laid_enc3 (x : U3) :
    (Ok x → ∀ {a u i : ℕ}, 3 ≤ u → u < a → a < i → Laid i (enc3 x a u 0 i)) ∧
    (OkF x → ∀ {a u v i : ℕ}, 3 ≤ u → u < v → v < a → a < i →
      Laid i (enc3 x a u v i)) := by
  induction x with
  | nil => exact ⟨fun _ {_ _ i} _ _ _ => Laid.nil i,
      fun _ {_ _ _ i} _ _ _ _ => Laid.nil i⟩
  | child init k IHinit IHk =>
    refine ⟨?_,?_⟩
    · intro H a u i U UA AI
      cases H with
      | child X Y =>
        have A := IHinit.1 X U UA AI
        have N := laid_node (a:=a) (i:=i+size3 init) (by omega) (by omega)
        have B : Laid (i+size3 init+1) (enc3 k (i+size3 init) a 0 (i+size3 init+1)) := by
          apply IHk.1 Y <;> omega
        simpa only [enc3,List.singleton_append,length_enc3,List.length_singleton] using
          A.append (show Laid (i+(enc3 init a u 0 i).length)
            ([nodeRow a (i+size3 init)]++enc3 k (i+size3 init) a 0 (i+size3 init+1)) from by
            rw [length_enc3]
            exact N.append (by simpa using B))
    · intro H a u v i U UV VA AI
      cases H with
      | root X Y =>
        have A := IHinit.2 X U UV VA AI
        have N := laid_node (a:=a) (i:=i+size3 init) (by omega) (by omega)
        have B : Laid (i+size3 init+1) (enc3 k (i+size3 init) a 0 (i+size3 init+1)) := by
          apply IHk.1 Y <;> omega
        simpa only [enc3,List.singleton_append,length_enc3,List.length_singleton] using
          A.append (show Laid (i+(enc3 init a u v i).length)
            ([nodeRow a (i+size3 init)]++enc3 k (i+size3 init) a 0 (i+size3 init+1)) from by
            rw [length_enc3]
            exact N.append (by simpa using B))
  | unit init l IHinit IHl =>
    refine ⟨?_,?_⟩
    · intro H a u i U UA AI
      cases H with
      | unit X Y =>
        have A := IHinit.1 X U UA AI
        have N := laid_unit (u:=u) (a:=a) (i:=i+size3 init) U UA (by omega)
        have B : Laid (i+size3 init+1) (enc3 l (i+size3 init) u a (i+size3 init+1)) := by
          apply IHl.2 Y <;> omega
        simpa only [enc3,List.singleton_append,length_enc3,List.length_singleton] using
          A.append (show Laid (i+(enc3 init a u 0 i).length)
            ([([u,a,i+size3 init,i+size3 init+1],1)]++
                enc3 l (i+size3 init) u a (i+size3 init+1)) from by
            rw [length_enc3]
            exact N.append (by simpa using B))
    · intro H
      cases H
  | tr init IH =>
    refine ⟨?_,?_⟩
    · intro H
      cases H
    · intro H a u v i U UV VA AI
      cases H with
      | tr X =>
        have A := IH.2 X U UV VA AI
        have N := laid_transfer (u:=u) (v:=v) (a:=a) (i:=i+size3 init) U UV VA (by omega)
        simpa only [enc3,length_enc3] using A.append (by rw [length_enc3]; exact N)

theorem laid_top {x : U3} (H : Top x) {q i : ℕ} (Q : 3 ≤ q) (I : q < i) :
    Laid i (enc3 x q 0 0 i) := by
  induction H with
  | nil => exact Laid.nil i
  | @child init k Hinit Hk IH =>
    have N := laid_node (a:=q) (i:=i+size3 init) Q (by omega)
    have B : Laid (i+size3 init+1) (enc3 k (i+size3 init) q 0 (i+size3 init+1)) := by
      apply (laid_enc3 k).1 Hk.ok <;> omega
    simpa only [enc3,List.singleton_append,length_enc3,List.length_singleton] using
      IH.append (show Laid (i+(enc3 init q 0 0 i).length)
        ([nodeRow q (i+size3 init)]++enc3 k (i+size3 init) q 0 (i+size3 init+1)) from by
        rw [length_enc3]
        exact N.append (by simpa using B))

theorem Laid.valid_append {P X : Pat} (V : Valid P) (L : Laid (P.length+1) X) :
    Valid (P++X) := by
  refine ⟨V.starts.trans (List.prefix_append ..),?_⟩
  intro k h
  by_cases A : k < P.length
  · rw [List.getElem_append_left A]
    exact V.rows k A
  · have J : k-P.length < X.length := by simp only [List.length_append] at h; omega
    rw [List.getElem_append_right (by omega)]
    have E : P.length+1+(k-P.length) = k+1 := by omega
    exact E ▸ L.rows _ J

#print axioms laid_enc3
#print axioms laid_top
#print axioms Laid.valid_append
end LogicUnity.CrossRepo.DotRankTransientMoveRows
