import LogicUnity.CrossRepo.LevelBarrier

/-! Anchoring a first tuple at x forces its copy to live over a
lower member of the intersection, at the same finite level. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
private noncomputable abbrev M := nextEpsLevel hQ
variable {x : O} {k n m l : ℕ} {v : ℕ→O} {w f : Fin (m+1)→O}

/-- A test internal to two finite IV-6 levels. The first coordinates
of w and f name the two anchors x and p. -/
def LevelMatch (x : O) (k n : ℕ) {m : ℕ} (v : ℕ→O) (w f : Fin (m+1)→O) (l : ℕ) : Prop :=
  f 0 < x ∧ f 0 ∈ allEpsLevels Q ∧ (∀ i<n,v i<f 0) ∧ (∀ j,f j<M (f 0) k) ∧
  ∀ u : Fin l→O, (∀ j,u j<M (f 0) (max k l)) →
    ∃ g : Fin l→O, (∀ j,g j<M x (max k l)) ∧
      AgreeMatrices Q 1 true (l+(m+1+n)) (push l u (push (m+1) f v)) (push l g (push (m+1) w v))

private def Replies (n : ℕ) (v : ℕ→O) (w f : Fin (m+1)→O) (l : ℕ) : Prop :=
  ∀ u : Fin l→O, ∃ g : Fin l→O,
    AgreeMatrices Q 1 true (l+(m+1+n)) (push l u (push (m+1) f v)) (push l g (push (m+1) w v))

private theorem Replies.truncate {d : ℕ} (H : Replies n v w f d) (ld : l≤d) :
    Replies n v w f l := by
  intro u
  let t (j : Fin d) := if h : j.val<l then u ⟨_,h⟩ else 0
  obtain ⟨g,A⟩ := H t
  refine ⟨fun j=>g (Fin.castLE ld j),project_agreement A ?_⟩
  intro i hi
  by_cases il : i<l
  · refine ⟨i,by omega,?_⟩
    simp [push,t,il,il.trans_le ld,Fin.castLE]
  · refine ⟨d+(i-l),by omega,?_⟩
    simp only [push,dif_neg il,dif_neg (show ¬d+(i-l)<d by omega),Nat.add_sub_cancel_left]
    trivial

private theorem level_match_of_replies (X : x∈allEpsLevels Q)
    (hv : ∀ i<n,v i<x) (hw : ∀ j,w j<M x k) (head : w 0=x) (fx : f 0<x)
    (test : Replies n v w f (k+2)) (H : Replies n v w f l) :
    LevelMatch x k n v w f l := by
  let r := push (m+1) f v
  let s := push (m+1) w v
  have r0 : r 0=f 0 := by simp [r,push]
  have s0 : s 0=x := by simp [s,push,head]
  have h0 : 0<m+1+n := by omega
  have P := anchor_intersection hQ h0 (show s 0∈allEpsLevels Q by rwa [s0])
    (show Replies n v w f 1 from test.truncate (by omega))
  change r 0∈allEpsLevels Q at P
  rw [r0] at P
  refine ⟨fx,P,?_,?_,?_⟩
  · intro i hi
    have T : Replies n v w f 0 := test.truncate (by omega)
    obtain ⟨g,A⟩ := T Fin.elim0
    have E := A (.le 0 (m+1+i)) ⟨by omega,by omega⟩
    have E' : f 0≤v i ↔ x≤v i := by simpa [Matrix.eval,push,head,show ¬m+1+i≤m by omega] using E
    exact lt_of_not_ge (E'.not.mpr (hv i hi).not_ge)
  · intro j
    have sj : s j=w j := dif_pos j.isLt
    have rj : r j=f j := dif_pos j.isLt
    exact rj.symm.trans_lt (level_barrier hQ k h0 (show j.val<m+1+n by omega)
      r0 s0 (sj.trans_lt (hw j)) test)
  · intro u _
    obtain ⟨g,A⟩ := H u
    have xy := (nextEpsLevel_isLeast hQ x k).1.2
    obtain ⟨t,ht,_,B⟩ := level_reply hQ X k (push_below (fun i hi=>(hv i hi).trans xy) hw) g
    exact ⟨t,ht,fun a ha=>(A a ha).trans (B a ha)⟩

private theorem LevelMatch.replies (H : LevelMatch x k n v w f l) : Replies n v w f l := by
  obtain ⟨_,P,vp,hf,F⟩ := H
  intro u
  have pm := (nextEpsLevel_isLeast hQ (f 0) k).1.2
  obtain ⟨s,hs,_,A⟩ := level_reply hQ P k (push_below (fun i hi=>(vp i hi).trans pm) hf) u
  obtain ⟨g,_,B⟩ := F s hs
  exact ⟨g,fun a ha=>(A a ha).trans (B a ha)⟩

private theorem drop_anchor {w : Fin m→O} (H : Replies n v (Fin.cons x w) f l) (u : Fin l→O) :
    ∃ g : Fin l→O, AgreeMatrices Q 1 true (l+(m+n))
      (push l u (push m (fun j=>f j.succ) v)) (push l g (push m w v)) := by
  obtain ⟨g,A⟩ := H u
  refine ⟨g,project_agreement A ?_⟩
  intro i hi
  by_cases il : i<l
  · exact ⟨i,by omega,by simp [push,il]⟩
  refine ⟨i+1,by omega,?_⟩
  simp only [push,dif_neg il,dif_neg (show ¬i+1<l by omega),show i+1-l=i-l+1 by omega]
  by_cases im : i-l<m
  · simp only [dif_pos im,dif_pos (Nat.succ_lt_succ im)]
    exact ⟨rfl,Fin.cons_succ _ _ ⟨_,im⟩⟩
  · simp [im]

private theorem LevelMatch.below (X : x∈allEpsLevels Q) (H : LevelMatch x k n v w f l) :
    ∀ j, f j<x := fun j=>(H.2.2.2.1 j).trans_le ((nextEpsLevel_isLeast hQ _ k).2 ⟨X _,H.1⟩)

theorem ordinary_level_iff (X : x∈allEpsLevels Q) (k : ℕ) :
    GlobalExtensionTest x (M x k) ↔
    ∀ (n m l : ℕ) (v : ℕ→O) (w : Fin (m+1)→O), (∀ i<n,v i<x) →
      (∀ j,w j<M x k) → w 0=x → ∃ f, LevelMatch x k n v w f l := by
  constructor
  · intro H n m l v w hv hw head
    obtain ⟨f,hf,F⟩ := H n _ (max (k+2) l) v w hv hw
    have T : Replies n v w f (max (k+2) l) := F
    exact ⟨f,level_match_of_replies X hv hw head (hf 0)
      (T.truncate (le_max_left _ _)) (T.truncate (le_max_right _ _))⟩
  intro H n m l v w hv hw
  have small (j : Fin (m+1)) : (Fin.cons x w : Fin (m+1)→O) j<M x k :=
    Fin.cases (by simpa using (nextEpsLevel_isLeast hQ x k).1.2)
      (fun i=>by simpa using hw i) j
  obtain ⟨f,F⟩ := H n m l v (Fin.cons x w) hv small rfl
  exact ⟨fun j=>f j.succ,fun j=>F.below X _,drop_anchor F.replies⟩

theorem uniform_level_iff (X : x∈allEpsLevels Q) (k : ℕ) :
    UniformExtensionTest x (M x k) ↔
    ∀ (n m : ℕ) (v : ℕ→O) (w : Fin (m+1)→O), (∀ i<n,v i<x) →
      (∀ j,w j<M x k) → w 0=x → ∃ f, ∀ l, LevelMatch x k n v w f l := by
  constructor
  · intro H n m v w hv hw head
    obtain ⟨f,hf,F⟩ := H n _ v w hv hw
    exact ⟨f,fun l=>level_match_of_replies X hv hw head (hf 0) (F _) (F l)⟩
  intro H n m v w hv hw
  have small (j : Fin (m+1)) : (Fin.cons x w : Fin (m+1)→O) j<M x k :=
    Fin.cases (by simpa using (nextEpsLevel_isLeast hQ x k).1.2)
      (fun i=>by simpa using hw i) j
  obtain ⟨f,F⟩ := H n m v (Fin.cons x w) hv small rfl
  exact ⟨fun j=>f j.succ,fun j=>(F 0).below X _,fun l=>drop_anchor (F l).replies⟩

/-- A larger first tuple may include certificates in addition to the
requested sample. Project the replacement without changing any arity. -/
private theorem Replies.select {d : ℕ} {W F : Fin (d+1)→O}
    (H : Replies n v W F l) (e : Fin (m+1)→Fin (d+1))
    (hw : ∀ j,W (e j)=w j) : Replies n v w (F ∘ e) l := by
  intro u
  obtain ⟨g,G⟩ := H u
  refine ⟨g,project_agreement G ?_⟩
  intro i hi
  by_cases il : i<l
  · exact ⟨i,by omega,by simp [push,il]⟩
  by_cases im : i-l<m+1
  · let j : Fin (m+1) := ⟨i-l,im⟩
    refine ⟨l+(e j).val,by have := (e j).isLt; omega,?_⟩
    simp only [push,dif_neg il,dif_pos im,dif_neg (show ¬l+(e j).val<l by omega),
      Nat.add_sub_cancel_left,dif_pos (e j).isLt,Function.comp_apply]
    exact ⟨rfl,hw j⟩
  · let a := i-l-(m+1)
    refine ⟨l+(d+1+a),by unfold a; omega,?_⟩
    simp [push,il,im,a,show ¬d+1+(i-l-(m+1))≤d by omega]

/-- Append a certificate at the previous boundary. It forces a lower
bound in the copy. The k+2 challenge forces the opposite inequality. -/
private theorem rigid_sample (x : O) (k : ℕ) (w : Fin (m+1)→O)
    (head : w 0=x) (hw : ∀ j,w j<M x (k+1)) :
    ∃ W : Fin (k+2+(m+1))→O, (∀ j,W j<M x (k+1)) ∧
      (∀ j,W (Fin.natAdd (k+2) j)=w j) ∧
      ∀ (n : ℕ) (v : ℕ→O) (F : Fin (k+2+(m+1))→O),
        Replies n v W F (k+2) →
        ∀ j,w j=M x k → F (Fin.natAdd (k+2) j)=M (F (Fin.natAdd (k+2) 0)) k := by
  obtain ⟨c,c0,small,force⟩ := finite_level_obstruction hQ x k
  let W := Fin.append c w
  refine ⟨W,?_,Fin.append_right _ _,?_⟩
  · intro j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · exact (Fin.append_left _ _ i).trans_lt (small i)
    · exact (Fin.append_right _ _ i).trans_lt (hw i)
  intro n v F T j eq
  let e : Fin (m+1)→Fin (k+2+(m+1)) := Fin.natAdd (k+2)
  let r := push (k+2+(m+1)) F v
  let s := push (k+2+(m+1)) W v
  let N := k+2+(m+1)+n
  have idx (i : Fin (k+2+(m+1))) : i.val<N := by unfold N; omega
  have rf (i : Fin (k+2+(m+1))) : r i=F i := dif_pos i.isLt
  have sw (i : Fin (k+2+(m+1))) : s i=W i := dif_pos i.isLt
  have anc : s (e 0)=x := (sw _).trans ((Fin.append_right _ _ _).trans head)
  have atj : s (e j)=M x k := (sw _).trans ((Fin.append_right _ _ _).trans eq)
  apply le_antisymm
  · exact (rf (e j)).symm.trans_le
      (level_barrier_le hQ k (idx (e 0)) (idx (e j)) (rf _) anc atj.le T)
  have R0 : Replies n v W F 0 := T.truncate (by omega)
  obtain ⟨g,A⟩ := R0 Fin.elim0
  have B : AgreeMatrices Q 1 true N r s := by
    have nil (u : Fin 0→O) (a : ℕ→O) : push 0 u a=a := by funext i; simp [push]
    rw [nil,nil,zero_add] at A
    exact A
  let d := fun i : Fin (k+2)=>F (Fin.castAdd (m+1) i)
  have D : M (F (e 0)) k ≤ d 0 := by
    apply force _ d
    apply project_agreement (show AgreeMatrices Q 1 true N s r from fun a ha=>(B a ha).symm)
    intro i hi
    by_cases h : i<k+2
    · let t := Fin.castAdd (m+1) (⟨i,h⟩ : Fin (k+2))
      refine ⟨t,idx t,?_,?_⟩
      · exact (sw t).trans ((Fin.append_left _ _ _).trans (by simp [push,h]))
      · exact (rf t).trans (by simp [push,h,d,t])
    · exact ⟨e 0,idx _,anc.trans (by simp [push,h]),(rf _).trans (by simp [push,h])⟩
  let z := Fin.castAdd (m+1) (0 : Fin (k+2))
  have hz := (B (.eqn z (e j)) ⟨idx _,idx _⟩).mpr
    (show s z=s (e j) from (sw z).trans ((Fin.append_left _ _ _).trans (c0.trans atj.symm)))
  exact D.trans_eq ((rf z).symm.trans (hz.trans (rf _)))

/-- The successor step can require exact agreement at the previous
level boundary, with a single replacement for every challenge length. -/
theorem uniform_rigid_step_iff (X : x∈allEpsLevels Q) (k : ℕ) :
    UniformExtensionTest x (M x (k+1)) ↔
    ∀ (n m : ℕ) (v : ℕ→O) (w : Fin (m+1)→O), (∀ i<n,v i<x) →
      (∀ j,w j<M x (k+1)) → w 0=x → ∃ f : Fin (m+1)→O,
        (∀ j,w j=M x k → f j=M (f 0) k) ∧ ∀ l, LevelMatch x (k+1) n v w f l := by
  constructor
  · intro H n m v w hv hw head
    obtain ⟨W,small,sub,force⟩ := rigid_sample x k w head hw
    obtain ⟨F,hf,T⟩ := H n _ v W hv small
    let e : Fin (m+1)→Fin (k+2+(m+1)) := Fin.natAdd (k+2)
    have A (l : ℕ) : Replies n v W F l := T l
    exact ⟨F ∘ e,force n v F (A _),fun l=>level_match_of_replies X hv hw head (hf _)
      ((A _).select e sub) ((A l).select e sub)⟩
  intro H
  apply (uniform_level_iff X _).mpr
  intro n m v w hv hw head
  obtain ⟨f,_,F⟩ := H n m v w hv hw head
  exact ⟨f,F⟩

theorem ordinary_rigid_step_iff (X : x∈allEpsLevels Q) (k : ℕ) :
    GlobalExtensionTest x (M x (k+1)) ↔
    ∀ (n m l : ℕ) (v : ℕ→O) (w : Fin (m+1)→O), (∀ i<n,v i<x) →
      (∀ j,w j<M x (k+1)) → w 0=x → ∃ f : Fin (m+1)→O,
        (∀ j,w j=M x k → f j=M (f 0) k) ∧ LevelMatch x (k+1) n v w f l := by
  constructor
  · intro H n m l v w hv hw head
    obtain ⟨W,small,sub,force⟩ := rigid_sample x k w head hw
    obtain ⟨F,hf,T⟩ := H n _ (max (k+1+2) l) v W hv small
    let e : Fin (m+1)→Fin (k+2+(m+1)) := Fin.natAdd (k+2)
    have A : Replies n v W F (max (k+1+2) l) := T
    have B := A.truncate (le_max_left _ _)
    exact ⟨F ∘ e,force n v F (B.truncate (by omega)),level_match_of_replies X hv hw head
      (hf _) (B.select e sub) ((A.truncate (le_max_right _ _)).select e sub)⟩
  intro H
  apply (ordinary_level_iff X _).mpr
  intro n m l v w hv hw head
  obtain ⟨f,_,F⟩ := H n m l v w hv hw head
  exact ⟨f,F⟩

end LogicUnity.CrossRepo
