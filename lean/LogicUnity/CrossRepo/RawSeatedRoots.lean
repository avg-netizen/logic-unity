import LogicUnity.CrossRepo.RawShortRanked
import LogicUnity.CrossRepo.RawStablePrefixAccess
import LogicUnity.TrackA.RawRank3

/-! Seated roots (note A-R965).

A *seated root* is a five-entry row `(a, b+1, b+2, b+3, b+4)/2` at list index
`b+2` whose two rows below are `(a, b+1, b+2)/1` and `(a, b+1, b+2, b+3)/1`.
The literal root over the base is the case `a = 0`, `b = 0`; the others are
copies of the base and the root re-based at `(a, b+1, b+2)`.

`Seated P`: every row of `P` has at most five entries, every five-entry row
is a seated root, and no later row of at most four entries has its lower cut
at one of the two upper addresses of a seated root.

`Th P` replaces each five-entry row at list index `i` by `(i, i+1, i+2)/1`,
the row it turns into when it is last. `seated_step` shows that a raw call on
a seated pattern either leaves `Th` unchanged and removes a five-entry row,
or is a raw call on `Th P`, or removes the last row of `Th P`.
`seated_ranked` deduces a rank from `thin_ranked`.

`p2_ranked`: the pattern `(0,1,2)/1, (0,1,2,3)/1, (0,1,2,3,4)/2, (2,4,5)/1`,
Qi's first E state of the pattern of the ordinal 2 before copying, has a
rank. It was the one valid pattern with two rows above the base not covered
by an earlier class. -/
namespace LogicUnity.CrossRepo.RawSeatedRoots

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy
open LogicUnity.CrossRepo.RawMacroLeaves RawTransientClosure RawAffineTransient
open LogicUnity.CrossRepo.RawCallOrder (rawStep StepR)
open LogicUnity.Lanes.AstraA7 (Short Thin thin_ranked thin_stable)
open Relation

/-- The row a five-entry row at list index `i` is replaced by. -/
def th (i : ℕ) (r : Row×ℕ) : Row×ℕ := if r.1.length=5 then ([i,i+1,i+2],1) else r

def Th (P : Pat) : Pat := P.mapIdx th

structure Seated (P : Pat) : Prop where
  short : ∀ r∈P,r.1.length≤5
  seat : ∀ i (h : i<P.length),P[i].1.length=5→∃ a b,i=b+2 ∧ P[i]=([a,b+1,b+2,b+3,b+4],2) ∧
    P[b]?=some ([a,b+1,b+2],1) ∧ P[b+1]?=some ([a,b+1,b+2,b+3],1)
  quiet : ∀ i j (hi : i<P.length) (hj : j<P.length),P[i].1.length=5→i<j→P[j].1.length≤4→
    cutLo P[j]≠i ∧ cutLo P[j]≠i+1

def wideCount (P : Pat) : ℕ := P.countP (fun r=>r.1.length=5)

/-! ### The projection -/

theorem th_len (i : ℕ) (r : Row×ℕ) (h : r.1.length≤5) : (th i r).1.length≤4 := by
  unfold th
  split
  · simp
  · omega

theorem th_thin {i : ℕ} {r : Row×ℕ} (h : r.1.length≠5) : th i r=r := if_neg h

theorem Th_length (P : Pat) : (Th P).length=P.length := List.length_mapIdx

theorem Th_get {P : Pat} {i : ℕ} (h : i<P.length) :
    (Th P)[i]'(by rw [Th_length]; exact h)=th i P[i] := List.getElem_mapIdx ..

theorem Th_append (A B : Pat) : Th (A++B)=Th A++B.mapIdx (fun i=>th (i+A.length)) :=
  List.mapIdx_append

theorem Th_snoc_thin (A : Pat) {t : Row×ℕ} (h : t.1.length≠5) : Th (A++[t])=Th A++[t] := by
  rw [Th_append]
  simp [List.mapIdx_cons,th_thin h]

theorem Th_snoc_wide (A : Pat) {t : Row×ℕ} (h : t.1.length=5) :
    Th (A++[t])=Th A++[([A.length,A.length+1,A.length+2],1)] := by
  rw [Th_append]
  simp [List.mapIdx_cons,th,h]

theorem Th_short {P : Pat} (h : ∀ r∈P,r.1.length≤5) : ∀ r∈Th P,r.1.length≤4 := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  rw [Th_length] at hi
  rw [Th_get hi]
  exact th_len i _ (h _ (List.getElem_mem hi))

theorem tri_rowAt (i : ℕ) : RowAt (i+1) ([i,i+1,i+2],1) where
  increasing := by simp [Increasing]
  nontrivial := by simp
  own := by simp [fromEnd]
  next := by simp [fromEnd]
  step := .inl (by simp)

theorem Th_valid {P : Pat} (v : Valid P) : Valid (Th P) := by
  refine ⟨?_,?_⟩
  · obtain ⟨D,rfl⟩ := v.starts
    rw [Th_append]
    exact ⟨_,rfl⟩
  · intro i hi
    have hp : i<P.length := by rwa [Th_length] at hi
    rw [Th_get hp]
    unfold th
    split
    · exact tri_rowAt i
    · exact v.rows i hp

theorem Th_ranked {P : Pat} (v : Valid P) (s : ∀ r∈P,r.1.length≤5) :
    Valid (Th P) ∧ Thin (Th P) ∧ Ranked (Th P) := by
  have tv := Th_valid v
  have tt := RawShortRanked.valid_thin tv (Th_short s)
  exact ⟨tv,tt,thin_ranked tv tt⟩

/-! ### Prefixes -/

theorem get?_of_prefix {A B : Pat} (pre : A<+:B) {i : ℕ} (hi : i<A.length) {x : Row×ℕ}
    (h : B[i]?=some x) : A[i]?=some x := by
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_eq_getElem hi,pre.getElem hi]
  exact congrArg some e

theorem Seated.pre {A B : Pat} (h : Seated B) (pre : A<+:B) : Seated A := by
  have len : A.length≤B.length := pre.length_le
  have get : ∀ i (hi : i<A.length),A[i]=B[i] := fun i hi=>pre.getElem hi
  refine ⟨fun r hr=>h.short r (pre.subset hr),?_,?_⟩
  · intro i hi w
    rw [get i hi] at w ⊢
    obtain ⟨a,b,e,row,lo,mid⟩ := h.seat i (by omega) w
    exact ⟨a,b,e,row,get?_of_prefix pre (by omega) lo,get?_of_prefix pre (by omega) mid⟩
  · intro i j hi hj w ij tj
    rw [get i hi] at w
    rw [get j hj] at tj ⊢
    exact h.quiet i j (by omega) (by omega) w ij tj

theorem Seated.dropLast {P : Pat} (h : Seated P) : Seated P.dropLast :=
  h.pre (List.dropLast_prefix P)

/-! ### The copy made by a short last row -/

/-- A short row at address `n` is `(s, n, n+1)/1` or `(x, s, n, n+1)/1`. -/
theorem short_shape {t : Row×ℕ} {n : ℕ} (tag : RowAt n t) (len : t.1.length≤4) :
    (t=([cutLo t,n,n+1],1) ∨ ∃ x,x<cutLo t ∧ t=([x,cutLo t,n,n+1],1)) ∧ cutLo t<n := by
  rcases RawShortRanked.rowAt_short tag len with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩
  · have o := tag.own
    have x := tag.next
    have inc := tag.increasing
    simp [fromEnd] at o x
    simp [Increasing] at inc
    subst o x
    exact ⟨.inl (by simp [cutLo,fromEnd]),by simp [cutLo,fromEnd]; omega⟩
  · have o := tag.own
    have x := tag.next
    have inc := tag.increasing
    simp [fromEnd] at o x
    simp [Increasing] at inc
    subst o x
    exact ⟨.inr ⟨b,by simp [cutLo,fromEnd]; omega,by simp [cutLo,fromEnd]⟩,
      by simp [cutLo,fromEnd]; omega⟩

/-- Names from the lower cut on are translated. -/
theorem img_shift {t : Row×ℕ} {n : ℕ} (tag : RowAt n t) (len : t.1.length≤4) {x : ℕ}
    (lo : cutLo t≤x) (hi : x≤n) : apEntry t.1 t.2 x=some (n+x-cutLo t) := by
  obtain ⟨sh,sn⟩ := short_shape tag len
  generalize cutLo t=s at sh sn lo
  rcases sh with rfl|⟨y,ys,rfl⟩
  · simp only [apEntry,fromEnd]
    simp
    exact ⟨hi,by rw [if_neg (by omega),if_neg (by omega)]⟩
  · simp only [apEntry,fromEnd]
    simp
    exact ⟨hi,by rw [if_neg (by omega),if_neg (by omega)]⟩

/-- A name below the lower cut is kept or sent to the lower cut. -/
theorem img_low {t : Row×ℕ} {n : ℕ} (tag : RowAt n t) (len : t.1.length≤4) {x y : ℕ}
    (lo : x<cutLo t) (h : apEntry t.1 t.2 x=some y) : y=x ∨ y=cutLo t := by
  obtain ⟨sh,sn⟩ := short_shape tag len
  generalize cutLo t=s at sh sn lo
  rcases sh with rfl|⟨z,zs,rfl⟩
  · simp [apEntry,fromEnd] at h
    have h2 := h.2
    rw [if_pos lo] at h2
    exact .inl (Option.some.inj h2).symm
  · by_cases xz : x=z
    · subst xz
      simp [apEntry,fromEnd] at h
      have h2 := h.2
      rw [if_pos zs] at h2
      exact .inr (Option.some.inj h2).symm
    · simp [apEntry,fromEnd] at h
      have h2 := h.2
      by_cases c : x<z
      · rw [if_pos c] at h2
        exact .inl (Option.some.inj h2).symm
      · rw [if_neg c,if_pos lo,if_neg (by omega)] at h2
        cases h2

theorem optMap_of_rel {α β : Type} (f : α→Option β) :
    ∀ {s : List α} {t : List β},List.Forall₂ (fun a b=>f a=some b) s t → optMap f s=some t
  | [],_,h => by cases h; rfl
  | a::s,_,h => by
    obtain ⟨b,u,fa,rest,rfl⟩ := List.forall₂_cons_left_iff.mp h
    simp [optMap,fa,optMap_of_rel f rest]

/-- The rows appended by a successful copy, one by one. -/
theorem copied_desc {A C : Pat} {t : Row×ℕ} (big : 2≤A.length) (tag : RowAt (A.length+1) t)
    (hc : copied (A++[t])=some C) :
    0<cutLo t ∧ ∃ D,C=A++D ∧ D.length=cutHi t-cutLo t ∧
      ∀ k (hk : k<D.length),∃ (h : cutLo t-1+k<A.length) (row : Row),
        ap A[cutLo t-1+k].1 t.1 t.2=some row ∧ D[k]=(row,A[cutLo t-1+k].2) := by
  rw [copied_concat (by omega)] at hc
  have bound := cuts tag
  change (if t.1.length<t.2+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows (A++[t]) t)).map ((A++[t]).dropLast++·))=some C at hc
  split at hc
  · contradiction
  rename_i ok
  have pos : 0<cutLo t := by
    by_contra h
    exact ok (.inr (by omega))
  refine ⟨pos,?_⟩
  cases mapE : optMap (remap t) (spanRows (A++[t]) t) with
  | none => simp [mapE] at hc
  | some D =>
    have eq : A++D=C := by simpa [mapE] using hc
    have rel := optMap_rel _ mapE
    have fits : cutHi t≤(A++[t]).length := by simpa using bound.2
    have lenD : D.length=cutHi t-cutLo t := rel.length_eq.symm.trans (span_length pos fits)
    refine ⟨D,eq.symm,lenD,?_⟩
    intro k hk
    have ks : k<(spanRows (A++[t]) t).length := by rw [rel.length_eq]; exact hk
    obtain ⟨ki,se⟩ := span_get k ks
    have inA : cutLo t-1+k<A.length := by omega
    have hm := rel.get ks hk
    change remap t (spanRows (A++[t]) t)[k]=some D[k] at hm
    rw [se,List.getElem_append_left inA] at hm
    unfold remap at hm
    cases img : ap A[cutLo t-1+k].1 t.1 t.2 with
    | none => simp [img] at hm
    | some row => exact ⟨inA,row,img,by simpa [img] using hm.symm⟩

/-- The converse: a row-by-row copy is the copy. -/
theorem copied_of {A D : Pat} {t : Row×ℕ} (big : 2≤A.length) (fit : t.2+2≤t.1.length)
    (pos : 0<cutLo t)
    (rel : List.Forall₂ (fun a b=>remap t a=some b) (spanRows (A++[t]) t) D) :
    copied (A++[t])=some (A++D) := by
  rw [copied_concat (by omega)]
  change (if t.1.length<t.2+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows (A++[t]) t)).map ((A++[t]).dropLast++·))=some (A++D)
  rw [if_neg (by omega),optMap_of_rel _ rel]
  simp

/-! ### Building a seated pattern -/

theorem Seated.append {A D : Pat} (hA : Seated A) (short : ∀ r∈D,r.1.length≤5)
    (seat : ∀ k (hk : k<D.length),D[k].1.length=5→∃ a b,A.length+k=b+2 ∧
      D[k]=([a,b+1,b+2,b+3,b+4],2) ∧ (A++D)[b]?=some ([a,b+1,b+2],1) ∧
      (A++D)[b+1]?=some ([a,b+1,b+2,b+3],1))
    (quietOld : ∀ i k (hi : i<A.length) (hk : k<D.length),A[i].1.length=5→D[k].1.length≤4→
      cutLo D[k]≠i ∧ cutLo D[k]≠i+1)
    (quietNew : ∀ k k' (hk : k<D.length) (hk' : k'<D.length),D[k].1.length=5→k<k'→
      D[k'].1.length≤4→cutLo D[k']≠A.length+k ∧ cutLo D[k']≠A.length+k+1) :
    Seated (A++D) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact hA.short r h
    · exact short r h
  · intro i hi w
    by_cases old : i<A.length
    · rw [List.getElem_append_left old] at w ⊢
      obtain ⟨a,b,e,row,lo,mid⟩ := hA.seat i old w
      refine ⟨a,b,e,row,?_,?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact lo
      · rw [List.getElem?_append_left (by omega)]; exact mid
    · have ge : A.length ≤ i := by omega
      rw [List.getElem_append_right ge] at w ⊢
      have hk : i-A.length<D.length := by simp only [List.length_append] at hi; omega
      obtain ⟨a,b,e,row,lo,mid⟩ := seat (i-A.length) hk w
      exact ⟨a,b,by omega,row,lo,mid⟩
  · intro i j hi hj w ij tj
    by_cases oi : i<A.length
    · rw [List.getElem_append_left oi] at w
      by_cases oj : j<A.length
      · rw [List.getElem_append_left oj] at tj ⊢
        exact hA.quiet i j oi oj w ij tj
      · have ge : A.length ≤ j := by omega
        rw [List.getElem_append_right ge] at tj ⊢
        have hk : j-A.length<D.length := by simp only [List.length_append] at hj; omega
        exact quietOld i (j-A.length) oi hk w tj
    · have gi : A.length ≤ i := by omega
      have gj : A.length ≤ j := by omega
      rw [List.getElem_append_right gi] at w
      rw [List.getElem_append_right gj] at tj ⊢
      have hk : i-A.length<D.length := by simp only [List.length_append] at hi; omega
      have hk' : j-A.length<D.length := by simp only [List.length_append] at hj; omega
      have := quietNew (i-A.length) (j-A.length) hk hk' w (by omega) tj
      have e : A.length+(i-A.length)=i := by omega
      rwa [e] at this

/-- No completion occurs in a seated pattern. -/
theorem seated_triv {C : Pat} (h : Seated C) : ∀ r∈C,suitable r.1=true→Triv C r := by
  intro r hr su
  have le := h.short r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at su
  obtain ⟨a,b,_,row,_,mid⟩ := h.seat i hi (by omega)
  rw [row]
  have q : C.getD (b+2-1) ([],0)=([a,b+1,b+2,b+2+1],1) := by
    rw [List.getD_eq_getElem?_getD,show b+2-1=b+1 by omega,mid]
    rfl
  exact triv_T C (u:=a) (v:=b+1) (c:=b+2) (j:=b+3) (by omega) q

theorem short_triv {C : Pat} (h : ∀ r∈C,r.1.length≤4) : ∀ r∈C,suitable r.1=true→Triv C r :=
  fun r hr su=>(RawShortRanked.short_not_suitable (h r hr) su).elim

/-! ### Images of explicit rows -/

theorem ap3 {t r : Row} {l e1 e2 e3 : ℕ} (h : ap [e1,e2,e3] t l=some r) :
    ∃ y1 y2 y3,r=[y1,y2,y3] ∧ apEntry t l e1=some y1 ∧ apEntry t l e2=some y2 ∧
      apEntry t l e3=some y3 := by
  obtain ⟨y1,u1,h1,r1,rfl⟩ := List.forall₂_cons_left_iff.mp (ap_rel h)
  obtain ⟨y2,u2,h2,r2,rfl⟩ := List.forall₂_cons_left_iff.mp r1
  obtain ⟨y3,u3,h3,r3,rfl⟩ := List.forall₂_cons_left_iff.mp r2
  obtain rfl := List.forall₂_nil_left_iff.mp r3
  exact ⟨y1,y2,y3,rfl,h1,h2,h3⟩

theorem ap4 {t r : Row} {l e1 e2 e3 e4 : ℕ} (h : ap [e1,e2,e3,e4] t l=some r) :
    ∃ y1 y2 y3 y4,r=[y1,y2,y3,y4] ∧ apEntry t l e1=some y1 ∧ apEntry t l e2=some y2 ∧
      apEntry t l e3=some y3 ∧ apEntry t l e4=some y4 := by
  obtain ⟨y1,u1,h1,r1,rfl⟩ := List.forall₂_cons_left_iff.mp (ap_rel h)
  obtain ⟨y2,u2,h2,r2,rfl⟩ := List.forall₂_cons_left_iff.mp r1
  obtain ⟨y3,u3,h3,r3,rfl⟩ := List.forall₂_cons_left_iff.mp r2
  obtain ⟨y4,u4,h4,r4,rfl⟩ := List.forall₂_cons_left_iff.mp r3
  obtain rfl := List.forall₂_nil_left_iff.mp r4
  exact ⟨y1,y2,y3,y4,rfl,h1,h2,h3,h4⟩

theorem ap5 {t r : Row} {l e1 e2 e3 e4 e5 : ℕ} (h : ap [e1,e2,e3,e4,e5] t l=some r) :
    ∃ y1 y2 y3 y4 y5,r=[y1,y2,y3,y4,y5] ∧ apEntry t l e1=some y1 ∧ apEntry t l e2=some y2 ∧
      apEntry t l e3=some y3 ∧ apEntry t l e4=some y4 ∧ apEntry t l e5=some y5 := by
  obtain ⟨y1,u1,h1,r1,rfl⟩ := List.forall₂_cons_left_iff.mp (ap_rel h)
  obtain ⟨y2,u2,h2,r2,rfl⟩ := List.forall₂_cons_left_iff.mp r1
  obtain ⟨y3,u3,h3,r3,rfl⟩ := List.forall₂_cons_left_iff.mp r2
  obtain ⟨y4,u4,h4,r4,rfl⟩ := List.forall₂_cons_left_iff.mp r3
  obtain ⟨y5,u5,h5,r5,rfl⟩ := List.forall₂_cons_left_iff.mp r4
  obtain rfl := List.forall₂_nil_left_iff.mp r5
  exact ⟨y1,y2,y3,y4,y5,rfl,h1,h2,h3,h4,h5⟩

/-! ### A seated root in last position -/

/-- A seated root other than the literal one turns into a three-entry row. -/
theorem wide_step {A : Pat} {a b : ℕ} (v : Valid (A++[([a,b+1,b+2,b+3,b+4],2)]))
    (h : Seated (A++[([a,b+1,b+2,b+3,b+4],2)])) (len : A.length=b+2) (b0 : 0<b) :
    Raw.case (A++[([a,b+1,b+2,b+3,b+4],2)])=.M ∧
      M (A++[([a,b+1,b+2,b+3,b+4],2)])=some (A++[([b+2,b+3,b+4],1)]) ∧
      Seated (A++[([b+2,b+3,b+4],1)]) := by
  set w : Row×ℕ := ([a,b+1,b+2,b+3,b+4],2) with wdef
  have hA : Seated A := h.pre (List.prefix_append A [w])
  have tag : RowAt (A.length+1) w := by
    have := v.rows A.length (by simp)
    simpa using this
  have ab : a<b+1 := by
    have inc := tag.increasing
    simp [wdef,Increasing] at inc
    omega
  obtain ⟨a₁,b₁,e,row,lo,mid⟩ := h.seat A.length (by simp) (by simp [wdef])
  have bb : b=b₁ := by omega
  subst bb
  have aa : a=a₁ := by
    have : (A++[w])[A.length]=w := by simp
    rw [this,wdef] at row
    simpa using (congrArg (fun r : Row×ℕ=>r.1.head?) row)
  subst aa
  rw [List.getElem?_append_left (by omega)] at lo mid
  obtain ⟨lb,loE⟩ := List.getElem?_eq_some_iff.mp lo
  obtain ⟨mb,midE⟩ := List.getElem?_eq_some_iff.mp mid
  have span : spanRows (A++[w]) w=[([a,b+1,b+2],1)] := by
    have c1 : cutLo w=b+1 := by simp [wdef,cutLo,fromEnd]
    have c2 : cutHi w=b+2 := by simp [wdef,cutHi,fromEnd]
    unfold spanRows
    rw [c1,c2,show b+1-1=b by omega,show b+2-(b+1)=1 by omega,
      List.take_one_drop_eq_of_lt_length (by simp; omega)]
    simp [List.getElem_append_left lb,loE]
  have img : remap w ([a,b+1,b+2],1)=some ([b+2,b+3,b+4],1) := by
    have e1 : apEntry [a,b+1,b+2,b+3,b+4] 2 a=some (b+2) := by
      simp [apEntry,fromEnd]
      omega
    have e2 : apEntry [a,b+1,b+2,b+3,b+4] 2 (b+1)=some (b+3) := by
      simp [apEntry,fromEnd]
      omega
    have e3 : apEntry [a,b+1,b+2,b+3,b+4] 2 (b+2)=some (b+4) := by
      simp [apEntry,fromEnd]
      rw [if_neg (by omega)]
      exact congrArg some (by omega)
    simp only [remap,wdef,ap]
    rw [if_neg (by simp [fromEnd]),optMap_of_rel _ (.cons e1 (.cons e2 (.cons e3 .nil)))]
    rfl
  have hc : copied (A++[w])=some (A++[([b+2,b+3,b+4],1)]) := by
    apply copied_of (by omega) (by simp [wdef]) (by simp [wdef,cutLo,fromEnd])
    rw [span]
    exact .cons img .nil
  have seated : Seated (A++[([b+2,b+3,b+4],1)]) := by
    apply hA.append
    · simp
    · intro k hk wk
      simp at hk
      subst hk
      simp at wk
    · intro i k hi hk wi _
      simp at hk
      subst hk
      have cut : cutLo ([b+2,b+3,b+4],1)=b+2 := by simp [cutLo,fromEnd]
      simp only [List.getElem_cons_zero,cut]
      refine ⟨by omega,?_⟩
      intro e
      have ib : i=b+1 := by omega
      subst ib
      rw [midE] at wi
      simp at wi
    · intro k k' hk hk' wk
      simp at hk
      subst hk
      simp at wk
  refine ⟨?_,M_of_triv hc (seated_triv seated),seated⟩
  unfold Raw.case
  rw [if_neg (by simp; omega),hc,kind_concat (by omega)]
  simp
  omega

/-! ### A short row in last position -/

theorem case_short {B C : Pat} {t : Row×ℕ} (big : 2≤B.length) (len : t.1.length≤4)
    (hc : copied (B++[t])=some C) : Raw.case (B++[t])=.M := by
  have k := kind_concat (q:=B) (s:=t.1) (l:=t.2) (by omega)
  change kind (B++[t])=_ at k
  unfold Raw.case
  rw [if_neg (by simp; omega),hc,if_neg (by simp),k,if_neg (fun c=>by have := c.2.1; omega),
    if_neg (fun c=>by have := c.2; omega)]

theorem raw_of_M {P Q : Pat} (c : Raw.case P=.M) (m : M P=some Q) : rawStep P 0=some Q := by
  simp [rawStep,c,m]

theorem M_of_raw {P Q : Pat} {m : ℕ} (c : Raw.case P=.M) (st : rawStep P m=some Q) :
    M P=some Q := by
  by_cases m0 : m=0
  · simpa [rawStep,c,m0] using st
  · simp [rawStep,c,m0] at st

theorem get_of_get? {A : Pat} {j : ℕ} (hj : j<A.length) {X : Row×ℕ} (h : A[j]?=some X) :
    A[j]=X := by
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp h
  exact e

/-- A short last row that copies: the copy is seated again, the call is an `M` call
without completion, and the projection commutes with it. -/
theorem thin_copy {A C : Pat} {t : Row×ℕ} (v : Valid (A++[t])) (h : Seated (A++[t]))
    (big : 2≤A.length) (len : t.1.length≤4) (hc : copied (A++[t])=some C) :
    Raw.case (A++[t])=.M ∧ M (A++[t])=some C ∧ Seated C ∧
      rawStep (Th A++[t]) 0=some (Th C) := by
  have hA : Seated A := h.pre (List.prefix_append A [t])
  have tag : RowAt (A.length+1) t := by simpa using v.rows A.length (by simp)
  obtain ⟨shape,sn⟩ := short_shape tag len
  have t2 : t.2=1 := by rcases shape with e|⟨x,_,e⟩ <;> rw [e]
  have hi : cutHi t=A.length+1 := by unfold cutHi; rw [t2]; exact tag.own
  obtain ⟨pos,D,rfl,lenD,desc⟩ := copied_desc big tag hc
  rw [hi] at lenD
  have rowA : ∀ m (hm : m<A.length),RowAt (m+1) A[m] := by
    intro m hm
    have := v.rows m (by simp; omega)
    rwa [List.getElem_append_left hm] at this
  have qt : ∀ m (hm : m<A.length),A[m].1.length=5→cutLo t≠m ∧ cutLo t≠m+1 := by
    intro m hm w
    have := h.quiet m A.length (by simp; omega) (by simp)
      (by rwa [List.getElem_append_left hm]) hm (by simpa using len)
    simpa using this
  -- the image of a seated root and of its two rows
  have wide : ∀ k (hk : k<D.length),D[k].1.length=5→∃ a a' b c,cutLo t-1+k=b+2 ∧
      cutLo t≤b+1 ∧ c+cutLo t=A.length+1+b ∧ A[b]?=some ([a,b+1,b+2],1) ∧
      A[b+1]?=some ([a,b+1,b+2,b+3],1) ∧ apEntry t.1 t.2 a=some a' ∧
      D[k]=([a',c+1,c+2,c+3,c+4],2) := by
    intro k hk w
    obtain ⟨inA,row,img,eq⟩ := desc k hk
    have wr : row.length=5 := by rw [eq] at w; exact w
    have ws : A[cutLo t-1+k].1.length=5 := (ap_length img).trans wr
    obtain ⟨a,b,e,rowE,lo,mid⟩ := hA.seat _ inA ws
    obtain ⟨n1,n2⟩ := qt _ inA ws
    have sb : cutLo t≤b+1 := by omega
    rw [rowE] at img eq
    obtain ⟨y1,y2,y3,y4,y5,rfl,h1,h2,h3,h4,h5⟩ := ap5 img
    rw [img_shift tag len (by omega) (by omega)] at h2 h3 h4 h5
    obtain rfl := Option.some.inj h2
    obtain rfl := Option.some.inj h3
    obtain rfl := Option.some.inj h4
    obtain rfl := Option.some.inj h5
    refine ⟨a,y1,b,A.length+1+b-cutLo t,e,sb,by omega,lo,mid,h1,?_⟩
    rw [eq]
    refine Prod.ext ?_ rfl
    simp only [List.cons.injEq,and_true,true_and]
    omega
  -- the lower cut of the image of a short row
  have thin : ∀ k (hk : k<D.length),D[k].1.length≤4→∃ (inA : cutLo t-1+k<A.length),
      A[cutLo t-1+k].1.length≤4 ∧
      apEntry t.1 t.2 (cutLo A[cutLo t-1+k])=some (cutLo D[k]) := by
    intro k hk w
    obtain ⟨inA,row,img,eq⟩ := desc k hk
    have ls : A[cutLo t-1+k].1.length≤4 := by
      rw [ap_length img]; rw [eq] at w; exact w
    refine ⟨inA,ls,?_⟩
    have s2 : A[cutLo t-1+k].2=1 := by
      rcases RawShortRanked.rowAt_short (rowA _ inA) ls with ⟨a,i,j,e⟩|⟨b,a,i,j,e⟩ <;> rw [e]
    have := ap_fromEnd img (j:=3) (by omega) (rowA _ inA).nontrivial
    have key : ∀ r : Row×ℕ,r.2=1→cutLo r=fromEnd r.1 3 := fun r e=>by simp [cutLo,e]
    rw [eq,key _ s2,key (row,_) s2]
    exact this
  have seated : Seated (A++D) := by
    apply hA.append
    · intro r hr
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hr
      obtain ⟨inA,row,img,eq⟩ := desc k hk
      rw [eq]
      exact (ap_length img).symm.le.trans (hA.short _ (List.getElem_mem inA))
    · intro k hk w
      obtain ⟨a,a',b,c,e,sb,ce,lo,mid,ha,rowE⟩ := wide k hk w
      have lb : b<A.length := (List.getElem?_eq_some_iff.mp lo).1
      have mb : b+1<A.length := (List.getElem?_eq_some_iff.mp mid).1
      have k2 : 2≤k := by omega
      refine ⟨a',c,by omega,rowE,?_,?_⟩
      · obtain ⟨inA,row,img,eq⟩ := desc (k-2) (by omega)
        have src : A[cutLo t-1+(k-2)]=([a,b+1,b+2],1) :=
          get_of_get? inA (by rw [show cutLo t-1+(k-2)=b by omega]; exact lo)
        rw [src] at img eq
        obtain ⟨y1,y2,y3,rfl,h1,h2,h3⟩ := ap3 img
        rw [img_shift tag len (by omega) (by omega)] at h2 h3
        obtain rfl := Option.some.inj (h1.symm.trans ha)
        obtain rfl := Option.some.inj h2
        obtain rfl := Option.some.inj h3
        have at2 : (A++D)[c]?=some D[k-2] := by
          rw [List.getElem?_append_right (by omega),show c-A.length=k-2 by omega,
            List.getElem?_eq_getElem (by omega)]
        rw [at2,eq]
        refine congrArg some (Prod.ext ?_ rfl)
        simp only [List.cons.injEq,and_true,true_and]
        omega
      · obtain ⟨inA,row,img,eq⟩ := desc (k-1) (by omega)
        have src : A[cutLo t-1+(k-1)]=([a,b+1,b+2,b+3],1) :=
          get_of_get? inA (by rw [show cutLo t-1+(k-1)=b+1 by omega]; exact mid)
        rw [src] at img eq
        obtain ⟨y1,y2,y3,y4,rfl,h1,h2,h3,h4⟩ := ap4 img
        rw [img_shift tag len (by omega) (by omega)] at h2 h3 h4
        obtain rfl := Option.some.inj (h1.symm.trans ha)
        obtain rfl := Option.some.inj h2
        obtain rfl := Option.some.inj h3
        obtain rfl := Option.some.inj h4
        have at2 : (A++D)[c+1]?=some D[k-1] := by
          rw [List.getElem?_append_right (by omega),show c+1-A.length=k-1 by omega,
            List.getElem?_eq_getElem (by omega)]
        rw [at2,eq]
        refine congrArg some (Prod.ext ?_ rfl)
        simp only [List.cons.injEq,and_true,true_and]
        omega
    · intro i k hi hk wi tk
      obtain ⟨inA,ls,img⟩ := thin k hk tk
      obtain ⟨q1,q2⟩ := qt i hi wi
      have cut := cuts (rowA _ inA)
      by_cases low : cutLo A[cutLo t-1+k]<cutLo t
      · rcases img_low tag len low img with e|e
        · rw [e]
          rcases lt_trichotomy i (cutLo t-1+k) with lt|eq|gt
          · exact hA.quiet i _ hi inA wi lt ls
          · subst eq; omega
          · omega
        · rw [e]; exact ⟨q1,q2⟩
      · rw [img_shift tag len (by omega) (by omega)] at img
        have := Option.some.inj img
        omega
    · intro k k' hk hk' wk kk tk'
      obtain ⟨a,a',b,c,e,sb,ce,lo,mid,ha,rowE⟩ := wide k hk wk
      obtain ⟨inA,ls,img⟩ := thin k' hk' tk'
      obtain ⟨inK,row,imgK,eqK⟩ := desc k hk
      have wsrc : A[cutLo t-1+k].1.length=5 := by
        rw [ap_length imgK]; rw [eqK] at wk; exact wk
      have q := hA.quiet _ _ inK inA wsrc (by omega) ls
      have cut := cuts (rowA _ inA)
      by_cases low : cutLo A[cutLo t-1+k']<cutLo t
      · rcases img_low tag len low img with e|e <;> rw [e] <;> omega
      · rw [img_shift tag len (by omega) (by omega)] at img
        have := Option.some.inj img
        omega
  have cM := case_short big len hc
  have mEq := M_of_triv hc (seated_triv seated)
  refine ⟨cM,mEq,seated,?_⟩
  -- the same call on the projection
  have fit : t.2+2≤t.1.length := by have := tag.nontrivial; omega
  have relT : List.Forall₂ (fun a b=>remap t a=some b) (spanRows (Th A++[t]) t)
      (D.mapIdx (fun i=>th (i+A.length))) := by
    have spanLen : (spanRows (Th A++[t]) t).length=A.length+1-cutLo t := by
      rw [span_length pos (by simp [hi,Th_length]),hi]
    refine List.forall₂_iff_get.mpr ⟨by rw [spanLen,List.length_mapIdx,lenD],?_⟩
    intro k h1 h2
    simp only [List.get_eq_getElem,List.getElem_mapIdx]
    have hk : k<D.length := by rwa [List.length_mapIdx] at h2
    obtain ⟨ki,se⟩ := span_get k h1
    obtain ⟨inA,row,img,eq⟩ := desc k hk
    rw [se,List.getElem_append_left (by rw [Th_length]; exact inA),Th_get inA]
    by_cases w : A[cutLo t-1+k].1.length=5
    · have wD : D[k].1.length=5 := by rw [eq]; exact (ap_length img).symm.trans w
      obtain ⟨a,a',b,c,e,sb,ce,lo,mid,ha,rowE⟩ := wide k hk wD
      have f1 : apEntry t.1 t.2 (cutLo t-1+k)=some (k+A.length) := by
        rw [img_shift tag len (by omega) (by omega)]
        exact congrArg some (by omega)
      have f2 : apEntry t.1 t.2 (cutLo t-1+k+1)=some (k+A.length+1) := by
        rw [img_shift tag len (by omega) (by omega)]
        exact congrArg some (by omega)
      have f3 : apEntry t.1 t.2 (cutLo t-1+k+2)=some (k+A.length+2) := by
        rw [img_shift tag len (by omega) (by omega)]
        exact congrArg some (by omega)
      simp only [th,if_pos w,if_pos wD,remap,ap]
      rw [if_neg (by change ¬(t.1.length<t.2+2 ∨ cutLo t=0); omega),
        optMap_of_rel _ (.cons f1 (.cons f2 (.cons f3 .nil)))]
      rfl
    · have wD : D[k].1.length≠5 := by
        rw [eq]; exact fun c=>w ((ap_length img).trans c)
      rw [th_thin w,th_thin wD,eq]
      simp [remap,img]
  have hcT : copied (Th A++[t])=some (Th (A++D)) := by
    rw [Th_append]
    exact copied_of (by rw [Th_length]; exact big) fit pos relT
  have bigT : 2≤(Th A).length := by rw [Th_length]; exact big
  exact raw_of_M (case_short bigT len hcT) (M_of_triv hcT (short_triv (Th_short seated.short)))

/-! ### One raw call on a seated pattern -/

theorem Th_dropLast (P : Pat) : Th P.dropLast=(Th P).dropLast := by
  rcases List.eq_nil_or_concat P with rfl|⟨A,t,e⟩
  · rfl
  · have e' : P=A++[t] := by simpa using e
    subst e'
    rw [List.dropLast_concat,Th_append]
    simp [List.mapIdx_cons]

theorem seated_step {P Q : Pat} {m : ℕ} (v : Valid P) (h : Seated P)
    (st : rawStep P m=some Q) :
    Seated Q ∧ ((Th Q=Th P ∧ wideCount Q<wideCount P) ∨ StepR rawStep (Th Q) (Th P) ∨
      (Th Q=(Th P).dropLast ∧ 2<P.length)) := by
  have base2 := v.base_len
  by_cases two : P.length=2
  · have c : Raw.case P=.zero := by unfold Raw.case; rw [if_pos two]
    exact (step_zero c st).elim
  have big3 : 2<P.length := by omega
  obtain ⟨A,t,rfl⟩ : ∃ A t,P=A++[t] := by
    rcases List.eq_nil_or_concat P with e|⟨A,t,e⟩
    · subst e; simp at base2
    · exact ⟨A,t,by simpa using e⟩
  have big : 2≤A.length := by simp at big3; omega
  by_cases w : t.1.length=5
  · obtain ⟨a,b,e,row,lo,mid⟩ := h.seat A.length (by simp) (by simpa using w)
    have tE : t=([a,b+1,b+2,b+3,b+4],2) := by simpa using row
    subst tE
    by_cases b0 : b=0
    · subst b0
      obtain ⟨D,eD⟩ := v.starts
      obtain ⟨eA,-⟩ := List.append_inj eD (by simp [base]; omega)
      subst eA
      have a0 : a=0 := by
        have := get_of_get? (by simp [base]) lo
        simpa [base] using (congrArg (fun r : Row×ℕ=>r.1.head?) this).symm
      subst a0
      have c : Raw.case (base++[([0,0+1,0+2,0+3,0+4],2)])=.successor := by decide
      obtain rfl := step_succ c st
      exact ⟨h.dropLast,.inr (.inr ⟨by rw [Th_dropLast],big3⟩)⟩
    · obtain ⟨cM,mEq,seated⟩ := wide_step v h (by omega) (by omega)
      obtain rfl := Option.some.inj (mEq.symm.trans (M_of_raw cM st))
      refine ⟨seated,.inl ⟨?_,?_⟩⟩
      · rw [Th_snoc_thin A (by simp),Th_snoc_wide A (by simp),e]
      · simp [wideCount,List.countP_append]
  · have len : t.1.length≤4 := by have := h.short t (by simp); omega
    cases hc : copied (A++[t]) with
    | none =>
      have c : Raw.case (A++[t])=.del := by unfold Raw.case; rw [if_neg two,if_pos hc]
      obtain rfl := step_del c st
      exact ⟨h.dropLast,.inr (.inr ⟨by rw [Th_dropLast],big3⟩)⟩
    | some C =>
      obtain ⟨cM,mEq,seated,thStep⟩ := thin_copy v h big len hc
      obtain rfl := Option.some.inj (mEq.symm.trans (M_of_raw cM st))
      exact ⟨seated,.inr (.inl ⟨0,by rw [Th_snoc_thin A w]; exact thStep⟩)⟩

/-! ### The rank -/

/-- Every valid seated pattern has a rank. -/
theorem seated_ranked {P : Pat} (v : Valid P) (h : Seated P) : Ranked P := by
  have key : ∀ W,Acc (TransGen (StepR rawStep)) W→∀ n P,wideCount P=n→Valid P→Seated P→
      Th P=W→Ranked P := by
    intro W acc
    induction acc with
    | intro W _ ih =>
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro P wc v h e
        rw [ranked_iff_acc v]
        refine .intro P ?_
        rintro Q ⟨m,st⟩
        have vq := raw_call_valid v st
        obtain ⟨hq,alt⟩ := seated_step v h st
        rw [←ranked_iff_acc vq]
        rcases alt with ⟨same,less⟩|step|⟨pre,big⟩
        · exact ihn (wideCount Q) (wc ▸ less) Q rfl vq hq (same.trans e)
        · exact ih (Th Q) (e ▸ .single step) (wideCount Q) Q rfl vq hq rfl
        · obtain ⟨tv,tt,tr⟩ := Th_ranked v h.short
          have strict := RawStablePrefixAccess.complete_proper_prefix_strict tv (thin_stable tt) tr
            (k:=P.length-1) (by omega) (by rw [Th_length]; omega)
          have eq : (Th P).take (P.length-1)=Th Q := by
            rw [pre,List.dropLast_eq_take,Th_length]
          rw [eq,e] at strict
          exact ih (Th Q) strict (wideCount Q) Q rfl vq hq rfl
  obtain ⟨tv,_,tr⟩ := Th_ranked v h.short
  exact key (Th P) ((ranked_iff_acc tv).mp tr).transGen _ P rfl v h rfl

/-! ### The pattern `P2` -/

/-- Qi's first E state of the pattern of the ordinal 2, before copying. -/
def p2 : Pat := base++[([0,1,2,3,4],2),([2,4,5],1)]
def p2a : Pat := base++[([0,1,2,3,4],2),([0,1,4,5],1),([0,1,4,5,6],2)]
def p2b : Pat :=
  base++[([0,1,2,3,4],2),([0,1,4,5],1),([4,5,6],1),([4,5,6,7],1),([4,5,6,7,8],2)]
def p2c : Pat := base++[([0,1,2,3,4],2),([0,1,4,5],1),([4,5,6],1),([4,5,6,7],1),([6,7,8],1)]

theorem p2c_seated : Seated p2c := by
  refine ⟨by simp [p2c,base],?_,?_⟩
  · intro i hi w
    have i7 : i<7 := by simpa [p2c,base] using hi
    interval_cases i <;> first | exact ⟨0,0,rfl,rfl,rfl,rfl⟩ | (simp [p2c,base] at w)
  · intro i j hi hj w ij tj
    have i7 : i<7 := by simpa [p2c,base] using hi
    have j7 : j<7 := by simpa [p2c,base] using hj
    interval_cases i <;> interval_cases j <;> simp_all [p2c,base,cutLo,fromEnd]

theorem p2c_ranked : Ranked p2c := seated_ranked (valid_iff_syntax.mpr (by decide)) p2c_seated

theorem p2_ranked : Ranked p2 := by
  obtain ⟨α,r⟩ := p2c_ranked
  exact ⟨α,.trans (by decide) (by decide : M p2=some p2a)
    (.trans (by decide) (by decide : M p2a=some p2b)
      (.trans (by decide) (by decide : M p2b=some p2c) r))⟩

/-- The same statement on the literal rows. -/
theorem p2_literal_ranked :
    Ranked [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,4,5],1)] := p2_ranked

end LogicUnity.CrossRepo.RawSeatedRoots

#print axioms LogicUnity.CrossRepo.RawSeatedRoots.seated_ranked
#print axioms LogicUnity.CrossRepo.RawSeatedRoots.p2_literal_ranked
