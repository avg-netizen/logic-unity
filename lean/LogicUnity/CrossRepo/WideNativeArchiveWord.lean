import LogicUnity.CrossRepo.WideNativeCompanionReplay

/-! A native archive is not an untyped block. It is a word
of full native bodies with a nonincreasing number of X rows.
The final segment is nonempty and has no X rows. -/
namespace LogicUnity.CrossRepo.WideNativeArchiveWord

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeX WideNativeWarmReduce
open LogicUnity.CrossRepo.WideNativeCompanionSource WideNativeCompanionScope
open LogicUnity.CrossRepo.WideNativeCompanionCopy WideNativeCompanionReplay
open LogicUnity.CrossRepo.WideArchiveStore WideReadChart WideCompletionWord
open LogicUnity.CrossRepo.WideXDrain WideMixedLimit WideArchiveFrame
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def word (u v a n d : ℕ) : Pat :=
  bodyAt u v a n++xRows u v a (a+3*n+4) d

def width (n d : ℕ) : ℕ := 3*n+4+d

theorem word_length (u v a n d : ℕ) :
    (word u v a n d).length=width n d := by simp [word,width,bodyAt_length,xRows_length]

def span (n : ℕ) : List ℕ→ℕ
  | [] => 0
  | d::ds => width n d+span n ds

def words (u v a n : ℕ) : List ℕ→Pat
  | [] => []
  | d::ds => word u v a n d++words u v (a+width n d) n ds

theorem words_length (u v a n : ℕ) :
    ∀ w,(words u v a n w).length=span n w
  | [] => rfl
  | d::ds => by simp [words,span,word_length,words_length]

theorem words_append (u v a n : ℕ) (w z : List ℕ) :
    words u v a n (w++z)=words u v a n w++words u v (a+span n w) n z := by
  induction w generalizing a with
  | nil => simp [words,span]
  | cons d ds ih => simp [words,span,ih,List.append_assoc,Nat.add_assoc]

theorem span_replicate (n d q : ℕ) : span n (List.replicate q d)=width n d*q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ,span,ih,Nat.mul_succ,Nat.add_comm]

theorem replicate_snoc {α : Type} (x : α) (q : ℕ) :
    List.replicate q x++[x]=List.replicate (q+1) x := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ,ih]

theorem word_shift {u v a n d : ℕ} (uv : u<v) (va : v+1<a) (e : ℕ) :
    (word u v a n d).map (mapRow (sh a e))=word u v (a+e) n d := by
  unfold word
  rw [List.map_append,bodyAt_shift uv va,xRows_shift _ _ _ _ _ _ uv va (by omega)]
  rw [show a+3*n+4+e=a+e+3*n+4 by omega]

theorem frame_band {u v d : ℕ} (F : XFrame u v d) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) :
    F.band=word u v F.owner n d := by
  have e := F.start_at
  rw [form,bodyAt_length] at e
  simp [XFrame.band,word,form,←e,Nat.add_assoc]

theorem frame_width {u v d : ℕ} (F : XFrame u v d) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) : F.layout.width=width n d := by
  change F.band.length=_
  rw [frame_band F form,word_length]

theorem replicated {u v d : ℕ} (F : XFrame u v d) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (q : ℕ) :
    F.layout.blocks F.owner q=words u v F.owner n (List.replicate q d) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Layout.blocks,ih,←replicate_snoc,words_append,span_replicate]
    change _++F.band.map (mapRow (sh F.owner (F.owner+F.layout.width*q-F.owner)))=_
    rw [Nat.add_sub_cancel_left,frame_width F form,frame_band F form,word_shift F.head_order F.owner_lo]
    simp [words]

structure Typed {u v d : ℕ} (Q : Pat) (F : XFrame u v d) (n : ℕ) where
  tape : List ℕ
  shape : F.older=Q++words u v (Q.length+1) n tape
  form : F.window=bodyAt u v F.owner n
  ordered : tape.Pairwise (·≥·)
  lower : ∀ x∈tape,d≤x

theorem Typed.owner_at {u v d n : ℕ} {Q : Pat} {F : XFrame u v d} (K : Typed Q F n) :
    F.owner=Q.length+1+span n K.tape := by
  have h := F.owner_at
  rw [K.shape,List.length_append,words_length] at h
  omega

def Typed.next {u v d n : ℕ} {Q : Pat} {F : XFrame u v (d+1)}
    (K : Typed Q F n) (m : ℕ) : Typed Q (F.next m) n := by
  let q := XFrame.cutCount m
  refine ⟨K.tape++List.replicate q (d+1),?_,?_,?_,?_⟩
  · simp only [XFrame.next,K.shape,words_append,List.append_assoc]
    rw [←K.owner_at,←replicated F K.form]
  · change F.window.map (mapRow (sh F.owner (F.shiftBy m)))=_
    rw [K.form,bodyAt_shift F.head_order F.owner_lo]
    rfl
  · apply List.pairwise_append.mpr
    refine ⟨K.ordered,by simp,?_⟩
    intro x hx y hy
    have h := List.eq_of_mem_replicate hy
    rw [h]
    exact K.lower x hx
  · intro x hx
    rcases List.mem_append.mp hx with old|new
    · exact (K.lower x old).trans' (Nat.le_succ _)
    · rw [List.eq_of_mem_replicate new]
      omega

def drain {u v n : ℕ} {Q : Pat} :
    ∀ d (F : XFrame u v d) (K : Typed Q F n) (x : Choices d),Typed Q (xDrain d F x) n
  | 0,_,K,_ => K
  | d+1,F,K,x => drain d (F.next x.1) (K.next x.1) x.2

def Typed.cold {u v n : ℕ} {Q : Pat} {F : XFrame u v 0}
    (K : Typed Q F n) (m : ℕ) : Typed Q (nativeOuter F m) n := by
  let q := 2^(m+1)-1
  refine ⟨K.tape++List.replicate q 0,?_,outer_bodyAt F n m K.form,?_,by simp⟩
  · simp only [nativeOuter,XFrame.atCopy,K.shape,words_append,List.append_assoc]
    rw [←K.owner_at,←replicated F K.form]
  · simp [List.pairwise_append,K.ordered]

def initial {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (d : ℕ) :
    Typed C.fixed (nativeFrame C N d) N.index :=
  ⟨[],by simp [nativeFrame,words],initial_body C N,by simp,by simp⟩

def actualTape {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (i : Args) :
    Typed C.fixed (cold C N i.1 i.2.1 i.2.2) N.index :=
  (drain _ _ (initial C N _) i.2.1).cold i.2.2

theorem actualTape_cut {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (D : ReadSource C N i Q) :
    D.archive.tape=words C.anchor C.site (C.site+2) N.index (actualTape C N i).tape := by
  let K := actualTape C N i
  have eq := D.archive.shape.symm.trans K.shape
  rw [C.fixedAt] at eq
  exact List.append_cancel_left eq

end LogicUnity.CrossRepo.WideNativeArchiveWord

#print axioms LogicUnity.CrossRepo.WideNativeArchiveWord.actualTape_cut
