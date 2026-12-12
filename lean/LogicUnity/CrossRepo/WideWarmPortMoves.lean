import LogicUnity.CrossRepo.WideHeadOdd

/-! Port-parametric warm copying. The affine arguments need only
the order u < v < q < parent; they do not require q = v+1.
The retained completion spine is checked against actual rows. -/
namespace LogicUnity.CrossRepo.WideWarmPortMoves

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideAlternatingSeam WideWarmRibbon
open LogicUnity.CrossRepo.WideHeadCompletion WideNormalizationTrace
open LogicUnity.CrossRepo.WideHeadEven (endY tape_head_length tape_head_entries ribbon_head_entries tape_head_unsuitable)
open LogicUnity.CrossRepo.WideHeadOdd (pair_length pair_entries pair_unsuitable)

def readY (u v q : ℕ) (w : List ℕ) (p b c k : ℕ) : Pat :=
  ribbonHead [u,v,q] w p c++tape_head u v p b c (c+w.length+2) k

def cutY (P : Pat) (u v q : ℕ) (w : List ℕ) (p b c k : ℕ) : Pat :=
  P++readY u v q w p b c k++[X_head u v p c (c+w.length+2+3*k)]

theorem cut_lengthY (P : Pat) (u v q : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) : (cutY P u v q w p b c k).length+1=endY w c k := by
  simp [cutY,readY,ribbonHead_length,tape_head_length,endY]
  omega

theorem copy_head_Y (P : Pat) (u v q : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (uv : u<v) (vq : v<q) (vp : q<p)
    (pb : p<b) (bc : b<c) (older : ∀ x∈w,x<p) :
    let L := endY w c k
    let Q := cutY P u v q w p b c k
    copied (Q++[Y p b c L]) =
      some (Q++(ribbonHead [u,v,q] w c L++
        tape_head u v c (L-1) L (L+w.length+2) k)) := by
  let L := endY w c k
  let Q := cutY P u v q w p b c k
  let f := liftY p b c L
  let d := c+w.length+2
  have cl : c<L-1 := by dsimp [L,endY]; omega
  have LL : L-1=d+3*k := by simp [L,endY,d]
  have fu : f u=u := by simp [f,liftY,show u<p by omega]
  have fv : f v=v := by simp [f,liftY,show v<p by omega]
  have fv1 : f q=q := by simp [f,liftY,vp]
  have fw : w.map f=w :=
    (List.map_congr_left (fun x hx=>by simp [f,liftY,older x hx])).trans (List.map_id w)
  have fp : f p=c := by simp [f,liftY]
  have fb : f b=L-1 := by simp [f,liftY,show ¬b<p by omega,show b≠p by omega]
  have aff (i : ℕ) : f (c+i)=L+i := by
    simp [f,liftY,show ¬c+i<p by omega,show c+i≠p by omega,show c+i≠b by omega]
    omega
  have rib : (ribbonHead [u,v,q] w p c).map (mapRow f)=ribbonHead [u,v,q] w c L := by
    rw [ribbonHead_map (c':=L) (fun i _=>aff i),fw,fp]
    simp [fu,fv,fv1]
  have tap : (tape_head u v p b c d k).map (mapRow f)=tape_head u v c (L-1) L (L+w.length+2) k := by
    rw [tape_head_map (j':=L+w.length+2) (fun i _=>by
      simpa [d,Nat.add_assoc] using aff (w.length+2+i)),fu,fv,fp,fb]
    rw [show f c=L by simpa using aff 0]
  have map : optMap (fun r : Row×ℕ=>
      (ap r.1 (Y p b c L).1 2).map (fun s=>(s,r.2))) (readY u v q w p b c k) =
      some (ribbonHead [u,v,q] w c L++tape_head u v c (L-1) L (L+w.length+2) k) := by
    rw [←rib,←tap,←List.map_append]
    apply optMap_eq_map
    intro r hr
    have ok : ∀ x∈r.1,x≤L-1 ∧ (x≤p ∨ x=b ∨ c≤x) := by
      intro x hx
      change r∈ribbonHead [u,v,q] w p c++tape_head u v p b c d k at hr
      rcases List.mem_append.mp hr with A|B
      · rcases ribbon_head_entries _ _ _ _ _ A _ hx with H|ow|rfl|⟨a,h⟩
        · simp at H
          omega
        · have := older _ ow
          omega
        · omega
        · dsimp [d] at LL
          omega
      · have h := tape_head_entries _ _ _ _ _ _ _ _ B _ hx
        dsimp [d] at *
        omega
    have cop := ap_of_entries (s:=r.1) (t:=(Y p b c L).1) (l:=2) (g:=f)
      (by simp [Y,fromEnd]; omega)
      (fun x hx=>liftY_entry pb bc cl (ok x hx).1 (ok x hx).2)
    rw [cop]
    rfl
  exact copied_block (pre:=P) (blk:=readY u v q w p b c k)
    (mid:=[X_head u v p c (c+w.length+2+3*k)]) (by simp) pre
    (by simp [readY,ribbonHead_length,tape_head_length,fromEnd,endY]; omega)
    (by simp [readY,ribbonHead_length,tape_head_length]) map

theorem raw_head_Y (P : Pat) (u v q : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (uv : u<v) (vq : v<q) (vp : q<p)
    (pb : p<b) (bc : b<c) (older : ∀ x∈w,x<p) (nonempty : w≠[])
    (stable : Stable (cutY P u v q w p b c k))
    (low : w.getLastD 0<p)
    (pred_p : completionPredecessor (cutY P u v q w p b c k) p=w.getLastD 0)
    (pred_c : completionPredecessor (cutY P u v q w p b c k) c=p) :
    let L := endY w c k
    let Q := cutY P u v q w p b c k
    M (Q++[Y p b c L]) =
      some (Q++ribbonHead [u,v,q] (w++[p]) c L++
        tape_head u v c (L-1) L (L+w.length+3) k) := by
  let L := endY w c k
  let Q := cutY P u v q w p b c k
  let a := L+w.length+2
  let i := L+w.length+1
  have cl : c<L := by dsimp [L,endY]; omega
  have ll := cut_lengthY P u v q w p b c k pre
  have cop := copy_head_Y P u v q w p b c k pre uv vq vp pb bc older
  have mv := M_finish_head Q [] (tape_head u v c (L-1) L a k) (Y p b c L)
    [u,v,q] w p c L stable (by simpa only [List.nil_append] using cop) (by simp)
    (tape_head_unsuitable u v c (L-1) L a k) rfl nonempty
    (by simpa only [List.append_nil] using ll) low (by omega)
    (by simpa only [List.append_nil] using pred_c) (by simpa only [List.append_nil] using pred_p) cl
  have fixed (x : ℕ) (h : x≤L) : bump i x=x := by unfold bump; exact if_neg (by dsimp [i]; omega)
  have S : (tape_head u v c (L-1) L a k).map (mapRow (bump i))=
      tape_head u v c (L-1) L (L+w.length+3) k := by
    rw [tape_head_map (j':=L+w.length+3) (fun x _=>by
      have h : i<a+x := by dsimp [a,i]; omega
      simp [bump,h,a]
      omega)]
    rw [fixed u (by omega),fixed v (by omega),fixed c (by omega),fixed (L-1) (by omega),
      fixed L le_rfl]
  simp only [List.append_nil] at mv
  rw [S] at mv
  exact mv

def readZ (u v q : ℕ) (w : List ℕ) (p b k : ℕ) : Pat :=
  let c := b+1
  let d := c+w.length+2
  [X_head u v (w.getLastD 0) p b]++ribbonHead [u,v,q] w p c++
    tape_head u v p b c d k++pair_head u v p b c (d+3*k)

def cutZ (P : Pat) (u v q : ℕ) (w : List ℕ) (p b k : ℕ) : Pat :=
  P++readZ u v q w p b k

theorem read_length (u v q : ℕ) (w : List ℕ) (p b k : ℕ) :
    (readZ u v q w p b k).length=atZ w b k-b := by
  simp [readZ,atZ,ribbonHead_length,tape_head_length,pair_length]
  omega

theorem cut_lengthZ (P : Pat) (u v q : ℕ) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) : (cutZ P u v q w p b k).length+1=atZ w b k := by
  simp [cutZ,read_length,atZ]
  omega

theorem copy_head_Z (P : Pat) (u v q : ℕ) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) (uv : u<v) (vq : v<q) (vp : q<p) (pb : p<b)
    (older : ∀ a∈w,a<p) (lowlt : w.getLastD 0<p) :
    let L := atZ w b k
    let Q := cutZ P u v q w p b k
    let d' := L+1+w.length+2
    copied (Q++[Z p b L]) =
      some (Q++([X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,q] w b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k)))) := by
  let L := atZ w b k
  let c := b+1
  let d := c+w.length+2
  let Q := cutZ P u v q w p b k
  let F := sub p b (L-b)
  let d' := L+1+w.length+2
  have bl : b<L := by dsimp [L,atZ]; omega
  have fu : F u=u := by simp [F,sub,show u<p by omega]
  have fv : F v=v := by simp [F,sub,show v<p by omega]
  have fv1 : F q=q := by simp [F,sub,vp]
  have fw : w.map F=w :=
    (List.map_congr_left (fun x hx=>by simp [F,sub,older x hx])).trans (List.map_id w)
  have fp : F p=b := by simp [F,sub]
  have affine (i : ℕ) : F (b+i)=L+i := by
    simp [F,sub,show ¬b+i<p by omega,show b+i≠p by omega]
    omega
  have fb : F b=L := by simpa using affine 0
  have fc : F c=L+1 := affine 1
  have hp : F (w.getLastD 0)=w.getLastD 0 := by
    unfold F sub
    rw [if_pos lowlt]
  have first : mapRow F (X_head u v (w.getLastD 0) p b)=X_head u v (w.getLastD 0) b L := by
    simp only [mapRow,X_head,List.map_cons,List.map_nil,fu,fv,hp,fp,fb,affine 1]
  have rib : (ribbonHead [u,v,q] w p c).map (mapRow F)=ribbonHead [u,v,q] w b (L+1) := by
    rw [ribbonHead_map (c':=L+1) (fun i _=>by simpa [c,Nat.add_assoc] using affine (1+i)),fw,fp]
    simp [fu,fv,fv1]
  have tap : (tape_head u v p b c d k).map (mapRow F)=tape_head u v b L (L+1) d' k := by
    have af (i : ℕ) : F (d+i)=d'+i := by
      simpa [d,d',c,Nat.add_assoc] using affine (1+w.length+2+i)
    rw [tape_head_map (j':=d') (fun i _=>af i),fu,fv,fp,fb,fc]
  have pair : (pair_head u v p b c (d+3*k)).map (mapRow F)=
      pair_head u v b L (L+1) (d'+3*k) := by
    have af (i : ℕ) : F (d+3*k+i)=d'+3*k+i := by
      simpa [d,d',c,Nat.add_assoc] using affine (1+w.length+2+3*k+i)
    rw [pair_head_map (j':=d'+3*k) (fun i _=>af i),fu,fv,fp,fb,fc]
  have relabel : optMap (fun r : Row × ℕ =>
        (ap r.1 (Z p b L).1 1).map (fun s=>(s,r.2))) (readZ u v q w p b k) =
      some ([X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,q] w b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k))) := by
    have target : (readZ u v q w p b k).map (mapRow F) =
        [X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,q] w b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k)) := by
      change ([X_head u v (w.getLastD 0) p b]++ribbonHead [u,v,q] w p c++
        tape_head u v p b c d k++pair_head u v p b c (d+3*k)).map (mapRow F)=_
      simp only [List.map_append,List.map_cons,List.map_nil,first,rib,tap,pair,List.append_assoc]
    rw [←target]
    apply optMap_eq_map
    intro r hr
    have bound : ∀ x∈r.1,x≤L ∧ (x≤p ∨ b≤x) := by
      intro x hx
      change r∈[X_head u v (w.getLastD 0) p b]++ribbonHead [u,v,q] w p c++
        tape_head u v p b c d k++pair_head u v p b c (d+3*k) at hr
      simp only [List.mem_append,List.mem_singleton] at hr
      have LL : L=d+3*k+2 := rfl
      rcases hr with ((rfl|hr)|hr)|hr
      · simp only [X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
        dsimp [d,c] at LL
        omega
      · rcases ribbon_head_entries _ _ _ _ _ hr _ hx with H|hw|rfl|⟨lo,hi⟩
        · simp at H
          dsimp [d,c] at LL
          omega
        · have := older x hw
          dsimp [d,c] at LL
          omega
        · omega
        · dsimp [d,c] at *
          omega
      · have h := tape_head_entries _ _ _ _ _ _ _ _ hr _ hx
        dsimp [d,c] at *
        omega
      · have h := pair_entries _ _ _ _ _ _ _ hr _ hx
        dsimp [d,c] at *
        omega
    have h := ap_of_entries (s:=r.1) (t:=(Z p b L).1) (l:=1) (g:=F)
      (by simp [Z,fromEnd]; omega)
      (fun x hx=>apEntry_C pb bl (bound x hx).1 (bound x hx).2)
    rw [h]
    rfl
  have cp := copied_block (pre:=P) (blk:=readZ u v q w p b k) (mid:=[])
    (by simp [Z] : 1+2≤(Z p b L).1.length) pre
    (by change (readZ u v q w p b k).length=L-b; exact read_length _ _ _ _ _ _ _)
    (by rw [read_length]; dsimp [L,atZ]; omega) relabel
  simpa only [cutZ,List.append_nil,Z] using cp

theorem raw_head_Z (P : Pat) (u v q : ℕ) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) (uv : u<v) (vq : v<q) (vp : q<p) (pb : p<b)
    (older : ∀ a∈w,a<p) (nonempty : w≠[]) (lowlt : w.getLastD 0<p)
    (stable : Stable (cutZ P u v q w p b k))
    (ppred : completionPredecessor (cutZ P u v q w p b k) p=w.getLastD 0)
    (bpred : completionPredecessor (cutZ P u v q w p b k) b=p) :
    let L := atZ w b k
    let Q := cutZ P u v q w p b k
    let d' := L+1+w.length+3
    M (Q++[Z p b L]) =
      some (Q++[X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,q] (w++[p]) b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k))) := by
  let L := atZ w b k
  let Q := cutZ P u v q w p b k
  let c := L+1
  let d := c+w.length+2
  let i := c+w.length+1
  let A := [X_head u v (w.getLastD 0) b L]
  let D := tape_head u v b L c d k++pair_head u v b L c (d+3*k)
  have bl : b<L := by dsimp [L,atZ]; omega
  have ll : Q.length+1=L := cut_lengthZ P u v q w p b k pre
  have qc : (Q++A).length+1=c := by simp [A,c]; omega
  have bp : completionPredecessor (Q++A) b=p := by
    rw [predecessor_append _ _ (by omega)]
    exact bpred
  have pp : completionPredecessor (Q++A) p=w.getLastD 0 := by
    rw [predecessor_append _ _ (by omega)]
    exact ppred
  have eA : ∀ r∈A,suitable r.1=false := by simp [A,X_head,suitable]
  have eD : ∀ r∈D,suitable r.1=false := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact tape_head_unsuitable _ _ _ _ _ _ _ _ h
    · exact pair_unsuitable _ _ _ _ _ _ _ h
  have out := M_finish_head Q A D (Z p b L) [u,v,q] w p b c
    stable (copy_head_Z P u v q w p b k pre uv vq vp pb older lowlt)
    eA eD rfl nonempty qc lowlt pb bp pp (by dsimp [c]; omega)
  have H (x : ℕ) (le : x≤c) : bump i x=x := by
    unfold bump
    exact if_neg (by dsimp [i]; omega)
  have ht (x : ℕ) : bump i (d+x)=d+1+x := by
    unfold bump
    rw [if_pos (by dsimp [i,d]; omega)]
    omega
  have tm : (tape_head u v b L c d k).map (mapRow (bump i))=
      tape_head u v b L c (d+1) k := by
    rw [tape_head_map (j':=d+1) (fun x _=>ht x)]
    rw [H u (by dsimp [c]; omega),H v (by dsimp [c]; omega),H b (by dsimp [c]; omega),
      H L (by dsimp [c]; omega),H c le_rfl]
  have pm : (pair_head u v b L c (d+3*k)).map (mapRow (bump i))=
      pair_head u v b L c (d+1+3*k) := by
    rw [pair_head_map (j':=d+1+3*k) (fun x _=>by simpa only [Nat.add_assoc] using ht (3*k+x))]
    rw [H u (by dsimp [c]; omega),H v (by dsimp [c]; omega),H b (by dsimp [c]; omega),
      H L (by dsimp [c]; omega),H c le_rfl]
  have T : D.map (mapRow (bump i)) =
      tape_head u v b L c (d+1) k++pair_head u v b L c (d+1+3*k) := by
    unfold D
    rw [List.map_append,tm,pm]
  rw [T] at out
  have h : d+1=L+1+w.length+3 := rfl
  rw [h] at out
  exact out

end LogicUnity.CrossRepo.WideWarmPortMoves

#print axioms LogicUnity.CrossRepo.WideWarmPortMoves.raw_head_Y
#print axioms LogicUnity.CrossRepo.WideWarmPortMoves.raw_head_Z
