import LogicUnity.CrossRepo.WideWarmYShift

/-! The two classified body forms survive every allowed
affine copy, with their original completion lookups
preserved in the unchanged earlier prefix. -/
namespace LogicUnity.CrossRepo.WideWarmSourceCopies

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideHeadEven WideHeadOdd
open LogicUnity.CrossRepo.WideAlternatingSeam WideWarmSweep WideWarmBareLate WideWarmSweepSource WideWarmYShift
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadTail WideCroppedHeadHistory
open LogicUnity.CrossRepo.WideNormalizationTrace WideEmptySpine
open LogicUnity.CrossRepo.WideWarmPair (currentRows shiftedPrefix)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

theorem split_body {h d : ℕ} (B : Body h d) {P W : Pat}
    (eq : B.prefix=P++W) (a : P.length+1=B.H.a) : B.pre=P ∧ B.block=W := by
  have n : B.pre.length=P.length := by have := B.addr; omega
  have bp : B.pre<+:B.prefix := List.prefix_append ..
  have pp : P<+:B.prefix := eq.symm ▸ List.prefix_append ..
  have pre := (shorter_prefix bp pp n.le).eq_of_length n
  have b : B.pre++B.block=P++W := eq
  rw [pre] at b
  exact ⟨pre,by simpa only [List.drop_left] using congrArg (fun X : Pat=>X.drop P.length) b⟩

def leadX {k : ℕ} (S : HeadSite k) : Row×ℕ :=
  X_head S.u S.v (S.spine.getLastD 0) S.parent S.seam

theorem leadX_shift {k : ℕ} (S : HeadSite k) (e : ℕ) (top : S.spine.getLastD 0<S.parent) :
    mapRow (sh S.seam e) (leadX S)=
      X_head S.u S.v (S.spine.getLastD 0) S.parent (S.seam+e) := by
  have uv := S.head_increases
  have bp := S.parent_before
  have vp := S.parent_large
  have low (x : ℕ) (h : x<S.seam) : sh S.seam e x=x := if_pos h
  have hi (x : ℕ) (h : S.seam≤x) : sh S.seam e x=x+e := if_neg (not_lt.mpr h)
  simp only [leadX,mapRow,X_head,List.map_cons,List.map_nil,
    low _ (by omega : S.u<S.seam),low _ (by omega : S.v<S.seam),low _ (top.trans bp),low _ bp,
    hi _ le_rfl,hi _ (by omega : S.seam≤S.seam+1),show S.seam+1+e=S.seam+e+1 by omega]

theorem early_copied {h d : ℕ} {B D : Body h d} (S : HeadSite 0)
    (e : B.prefix=S.cut) (a : B.H.a=S.start) (move : B.reads D) :
    ∃ T : HeadSite 0,D.prefix=T.cut ∧ T.u=S.u ∧ T.v=S.v ∧ T.parent=S.parent ∧ T.spine=S.spine ∧ S.preRows<+:T.preRows := by
  rw [cut_tail] at e
  obtain ⟨p,w⟩ := split_body B e (S.start_at.trans a.symm)
  obtain ⟨δ,n,shape,keep,_⟩ := move
  have q := D.addr
  rw [n] at q
  change D.pre.length+1=B.H.a+δ at q
  rw [a] at q
  have stable := pre_stable D
  have oldKept : S.preRows<+:D.pre := p ▸ keep
  have ps : 0<S.parent := by have := S.parent_large; omega
  have fit : S.parent≤S.preRows.length := by
    have := S.parent_before
    have := S.seam_before
    have := S.start_at
    omega
  have retain := linked_predecessor oldKept ps fit
  let T := remade S D.pre S.seam (S.start+δ) stable q S.parent_before
    (S.seam_before.trans_le (Nat.le_add_right ..)) retain
  refine ⟨T,?_,rfl,rfl,rfl,rfl,oldKept⟩
  have seep : T.seam=sh S.start δ S.seam := (if_pos S.seam_before).symm
  have map := tail_shift S (cut:=S.start) (S.parent_before.trans S.seam_before) le_rfl (T:=T)
    rfl rfl rfl rfl seep rfl
  rw [Body.prefix,shape,w,a,map,cut_tail]
  rfl

theorem late_prefix_fields {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) :
    let T := lateSite S e J ready ok
    T.preRows=currentRows S J.preRows J.anchor J.start++[leadX T] ∧ T.start=T.seam+1 ∧
      T.spine.getLastD 0<T.parent ∧ T.seam=place S J := by
  let T := lateSite S e J ready ok
  have ne : T.spine≠[] := by
    change S.middleSpine.map (rename S e J)≠[]
    simp [HeadSite.middleSpine]
  have last := T.small
  rw [lowAt_nonempty _ ne] at last
  exact ⟨rfl,rfl,last,rfl⟩

/-- The copied parent stays at the end of this consecutive older spine. -/
def Packed {k : ℕ} (S : HeadSite k) : Prop :=
  S.spine=List.range' (S.v+2) S.spine.length ∧ S.parent=S.v+2+S.spine.length

theorem late_copied_exact {h d : ℕ} {B D : Body h d} {F : Pat} {r : ℕ} (S : HeadSite (2*r+1))
    (e : Bool) (J : Frame F) (ready : Ready F S) (ok : AnchorOK S e J.anchor)
    (src : B.prefix=shiftedPrefix S e J.preRows J.anchor J.start)
    (a : B.H.a=place S J) (move : B.reads D) :
    ∃ T : HeadSite (2*r),D.prefix=T.pattern ∧
      T.spine.Pairwise (·<·) ∧ (∀ x∈T.spine,T.v+1<x) ∧
      Packed T ∧ T.start=T.seam+1 ∧ T.spine≠[] ∧ T.preRows=D.pre++[leadX T] ∧
      currentRows S J.preRows J.anchor J.start<+:D.pre ∧
      T.u=J.anchor ∧ T.v=J.start ∧ T.spine.length=S.spine.length+1 := by
  let L := lateSite S e J ready ok
  let A := currentRows S J.preRows J.anchor J.start
  obtain ⟨lp,ls,top,lseam⟩ := late_prefix_fields S e J ready ok
  have shape : B.prefix=A++([leadX L]++tail L++[y L]) := by
    rw [src,←late_site_pattern S e J ready ok,pattern_tail,lp]
    simp only [A,L,List.append_assoc]
  have atL : A.length+1=B.H.a := a.symm
  obtain ⟨bp,bw⟩ := split_body B shape atL
  obtain ⟨δ,head,block,keep,_⟩ := move
  have ea : B.H.a=L.seam := a.trans lseam.symm
  have addr := D.addr
  rw [head] at addr
  change D.pre.length+1=B.H.a+δ at addr
  rw [ea] at addr
  let S' := X_head L.u L.v (L.spine.getLastD 0) L.parent (L.seam+δ)
  let Q := D.pre++[S']
  have st : Stable Q := stable_even_suffix (pre_stable D) (by simp [S',X_head,suitable])
  have keepA : A<+:D.pre := bp ▸ keep
  have pre : L.parent≤A.length := by
    have := L.parent_before
    have s : L.seam=A.length+1 := lseam
    omega
  have pos : 0<L.parent := by have := L.parent_large; omega
  have pEq : completionPredecessor Q L.parent=completionPredecessor L.preRows L.parent := by
    rw [linked_predecessor (keepA.trans (List.prefix_append ..)) pos pre]
    exact (linked_predecessor (lp.symm ▸ List.prefix_append A [leadX L]) pos pre).symm
  have len : Q.length+1=L.start+δ := by
    have aj : L.start=L.seam+1 := ls
    simp only [Q,List.length_append,List.length_singleton]
    omega
  let T := remade L Q (L.seam+δ) (L.start+δ) st len
    (L.parent_before.trans_le (Nat.le_add_right ..)) (Nat.add_lt_add_right L.seam_before _)
    pEq
  have b : T.seam=sh L.seam δ L.seam := (if_neg (lt_irrefl _)).symm
  have tailMove := tail_shift L L.parent_before L.seam_before.le (T:=T) rfl rfl rfl rfl b rfl
  have yMove := y_shift L L.parent_before L.seam_before.le (T:=T) rfl rfl b rfl
  have lMove : mapRow (sh L.seam δ) (leadX L)=S' := leadX_shift L δ top
  refine ⟨T,?_,?_,?_,?_,?_,?_,rfl,keepA,rfl,rfl,?_⟩
  · rw [Body.prefix,block,bw,ea,List.map_append,List.map_append,List.map_singleton,
      List.map_singleton,tailMove,yMove,lMove,pattern_tail]
    change D.pre++([S']++tail T++[y T])=(Q++tail T)++[y T]
    simp only [Q,List.append_assoc]
  · change L.spine.Pairwise (·<·)
    rw [show L.spine=List.range' (J.start+2) S.middleSpine.length from spine_images S e J ready ok]
    exact List.pairwise_lt_range' 1
  · change ∀ x∈L.spine,J.start+1<x
    rw [show L.spine=List.range' (J.start+2) S.middleSpine.length from spine_images S e J ready ok]
    intro x hx
    obtain ⟨j,lt,jx⟩ := List.mem_range'.mp hx
    omega
  · change Packed L
    constructor
    · change S.middleSpine.map (rename S e J) =
          List.range' (J.start+2) (S.middleSpine.map (rename S e J)).length
      rw [List.length_map]
      exact spine_images S e J ready ok
    · change rename S e J S.start=J.start+2+(S.middleSpine.map (rename S e J)).length
      rw [(images S e J ready ok).start,List.length_map,HeadSite.middleSpine,
        List.length_append,List.length_singleton]
      omega
  · change L.start+δ=L.seam+δ+1
    rw [show L.start=L.seam+1 from ls]
    omega
  · change S.middleSpine.map (rename S e J)≠[]
    simp [HeadSite.middleSpine]
  · change (S.middleSpine.map (rename S e J)).length=_
    simp [HeadSite.middleSpine]

theorem late_copied {h d : ℕ} {B D : Body h d} {F : Pat} {r : ℕ} (S : HeadSite (2*r+1))
    (e : Bool) (J : Frame F) (ready : Ready F S) (ok : AnchorOK S e J.anchor)
    (src : B.prefix=shiftedPrefix S e J.preRows J.anchor J.start)
    (a : B.H.a=place S J) (move : B.reads D) :
    ∃ T : HeadSite (2*r),D.prefix=T.pattern ∧
      T.spine.Pairwise (·<·) ∧ (∀ x∈T.spine,T.v+1<x) := by
  obtain ⟨T,eq,ord,above,_⟩ := late_copied_exact S e J ready ok src a move
  exact ⟨T,eq,ord,above⟩

inductive CopiedSource (P : Pat) : Prop
  | early (T : HeadSite 0) : P=T.cut→CopiedSource P
  | late {r : ℕ} (T : HeadSite (2*r)) :
      T.spine.Pairwise (·<·)→(∀ x∈T.spine,T.v+1<x)→Packed T→T.start=T.seam+1→
      T.spine≠[]→P=T.pattern→CopiedSource P

theorem copy_source {h d : ℕ} {B D : Body h d} (src : BodySource B.prefix B.H.a) (move : B.reads D) :
    CopiedSource D.prefix := by
  cases src with
  | early S e a =>
    obtain ⟨T,shape,_,_,_,_,_⟩ := early_copied S e a move
    exact .early T shape
  | late S ready e J ok eq a =>
    obtain ⟨T,shape,ordered,above,pack,adj,ne,_,_,_⟩ := late_copied_exact S e J ready ok eq a move
    exact .late T ordered above pack adj ne shape

theorem replay_copied_source {P : Pat} (src : CopiedSource P) :
    (∃ T : HeadSite 0,P=T.cut) ∨
      ∃ (r : ℕ) (T : HeadSite (2*r)) (e : Bool) (Q : Pat) (a c : ℕ),
        AnchorBottom T e a ∧ Stable Q ∧ Q.length+1=c ∧ a<c ∧ T.preRows<+:Q ∧
        Replay (7*r+1) P (bottom T e Q a c) := by
  cases src with
  | early T e => exact Or.inl ⟨T,e⟩
  | @late r T ordered above _ _ _ e =>
    obtain ⟨b,Q,a,c,ok,stable,len,ac,keep,rtn⟩ := even_sweep_to_bottom r T ordered above
    have move := (HeadSite.run (2*r) T).append rtn
    rw [show 2*(2*r)+1+3*r=7*r+1 by omega,←e] at move
    exact Or.inr ⟨r,T,b,Q,a,c,ok,stable,len,ac,keep,move⟩

end LogicUnity.CrossRepo.WideWarmSourceCopies
