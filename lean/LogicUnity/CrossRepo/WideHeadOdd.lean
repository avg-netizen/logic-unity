import LogicUnity.CrossRepo.WideHeadEven

/-! The translated Z step. The warm ribbon retains its three older
columns across the actual copy, and appends the predecessor of
the copied parent, not another arbitrary earlier address. -/
namespace LogicUnity.CrossRepo.WideHeadOdd

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideAlternatingSeam WideWarmRibbon
open LogicUnity.CrossRepo.WideHeadCompletion WideHeadEven WideNormalizationTrace

def readZ (u v : ℕ) (w : List ℕ) (p b k : ℕ) : Pat :=
  let c := b+1
  let d := c+w.length+2
  [X_head u v (w.getLastD 0) p b]++ribbonHead [u,v,v+1] w p c++
    tape_head u v p b c d k++pair_head u v p b c (d+3*k)

def cutZ (P : Pat) (u v : ℕ) (w : List ℕ) (p b k : ℕ) : Pat :=
  P++readZ u v w p b k

theorem pair_length (u v p b c d : ℕ) :
    (pair_head u v p b c d).length=2 := rfl

theorem pair_unsuitable (u v p b c d : ℕ) :
    ∀ r∈pair_head u v p b c d,suitable r.1=false := by
  intro r hr
  simp only [pair_head,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp [X_head,Y,suitable]

theorem pair_entries (u v p b c d : ℕ) :
    ∀ r∈pair_head u v p b c d, ∀ x∈r.1,
      x=u ∨ x=v ∨ x=p ∨ x=b ∨ x=c ∨ (d≤x ∧ x≤d+2) := by
  intro r hr x hx
  simp only [pair_head,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp [X_head,Y] at hx <;> omega

theorem read_length (u v : ℕ) (w : List ℕ) (p b k : ℕ) :
    (readZ u v w p b k).length=atZ w b k-b := by
  simp [readZ,atZ,ribbonHead_length,tape_head_length,pair_length]
  omega

theorem cut_length (P : Pat) (u v : ℕ) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) : (cutZ P u v w p b k).length+1=atZ w b k := by
  simp [cutZ,read_length,atZ]
  omega

theorem copy_head_Z (P : Pat) (u v : ℕ) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) (uv : u<v) (vp : v+1<p) (pb : p<b)
    (older : ∀ a∈w,a<p) (lowlt : w.getLastD 0<p) :
    let L := atZ w b k
    let Q := cutZ P u v w p b k
    let d' := L+1+w.length+2
    copied (Q++[Z p b L]) =
      some (Q++([X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,v+1] w b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k)))) := by
  let L := atZ w b k
  let c := b+1
  let d := c+w.length+2
  let Q := cutZ P u v w p b k
  let F := sub p b (L-b)
  let d' := L+1+w.length+2
  have bl : b<L := by dsimp [L,atZ]; omega
  have fu : F u=u := by simp [F,sub,show u<p by omega]
  have fv : F v=v := by simp [F,sub,show v<p by omega]
  have fv1 : F (v+1)=v+1 := by simp [F,sub,vp]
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
  have rib : (ribbonHead [u,v,v+1] w p c).map (mapRow F)=ribbonHead [u,v,v+1] w b (L+1) := by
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
        (ap r.1 (Z p b L).1 1).map (fun s=>(s,r.2))) (readZ u v w p b k) =
      some ([X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,v+1] w b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k))) := by
    have target : (readZ u v w p b k).map (mapRow F) =
        [X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,v+1] w b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k)) := by
      change ([X_head u v (w.getLastD 0) p b]++ribbonHead [u,v,v+1] w p c++
        tape_head u v p b c d k++pair_head u v p b c (d+3*k)).map (mapRow F)=_
      simp only [List.map_append,List.map_cons,List.map_nil,first,rib,tap,pair,List.append_assoc]
    rw [←target]
    apply optMap_eq_map
    intro r hr
    have bound : ∀ x∈r.1,x≤L ∧ (x≤p ∨ b≤x) := by
      intro x hx
      change r∈[X_head u v (w.getLastD 0) p b]++ribbonHead [u,v,v+1] w p c++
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
  have cp := copied_block (pre:=P) (blk:=readZ u v w p b k) (mid:=[])
    (by simp [Z] : 1+2≤(Z p b L).1.length) pre
    (by change (readZ u v w p b k).length=L-b; exact read_length _ _ _ _ _ _)
    (by rw [read_length]; dsimp [L,atZ]; omega) relabel
  simpa only [cutZ,List.append_nil,Z] using cp

theorem raw_head_Z (P : Pat) (u v : ℕ) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) (uv : u<v) (vp : v+1<p) (pb : p<b)
    (older : ∀ a∈w,a<p) (nonempty : w≠[]) (lowlt : w.getLastD 0<p)
    (stable : Stable (cutZ P u v w p b k))
    (ppred : completionPredecessor (cutZ P u v w p b k) p=w.getLastD 0)
    (bpred : completionPredecessor (cutZ P u v w p b k) b=p) :
    let L := atZ w b k
    let Q := cutZ P u v w p b k
    let d' := L+1+w.length+3
    M (Q++[Z p b L]) =
      some (Q++[X_head u v (w.getLastD 0) b L]++ribbonHead [u,v,v+1] (w++[p]) b (L+1)++
        (tape_head u v b L (L+1) d' k++pair_head u v b L (L+1) (d'+3*k))) := by
  let L := atZ w b k
  let Q := cutZ P u v w p b k
  let c := L+1
  let d := c+w.length+2
  let i := c+w.length+1
  let A := [X_head u v (w.getLastD 0) b L]
  let D := tape_head u v b L c d k++pair_head u v b L c (d+3*k)
  have bl : b<L := by dsimp [L,atZ]; omega
  have ll : Q.length+1=L := cut_length P u v w p b k pre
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
  have out := M_finish_head Q A D (Z p b L) [u,v,v+1] w p b c
    stable (copy_head_Z P u v w p b k pre uv vp pb older lowlt)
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

end LogicUnity.CrossRepo.WideHeadOdd

#print axioms LogicUnity.CrossRepo.WideHeadOdd.copy_head_Z
#print axioms LogicUnity.CrossRepo.WideHeadOdd.raw_head_Z
