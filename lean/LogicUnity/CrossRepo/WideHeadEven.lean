import LogicUnity.CrossRepo.WideWarmReady

/-! The first Y move above an arbitrary translated three-column
head. Its backward reads and nonempty completion are literal. -/
namespace LogicUnity.CrossRepo.WideHeadEven

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideAlternatingSeam WideWarmRibbon
open LogicUnity.CrossRepo.WideHeadCompletion WideNormalizationTrace

def readY (u v : ℕ) (w : List ℕ) (p b c k : ℕ) : Pat :=
  ribbonHead [u,v,v+1] w p c++tape_head u v p b c (c+w.length+2) k

def cutY (P : Pat) (u v : ℕ) (w : List ℕ) (p b c k : ℕ) : Pat :=
  P++readY u v w p b c k++[X_head u v p c (c+w.length+2+3*k)]

def endY (w : List ℕ) (c k : ℕ) : ℕ := c+w.length+2+3*k+1

theorem tape_head_length (u v p b c j k : ℕ) : (tape_head u v p b c j k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tape_head,word_head,ih]; omega

theorem tape_head_entries (u v p b c d k : ℕ) :
    ∀ r∈tape_head u v p b c d k, ∀ x∈r.1,
      x=u ∨ x=v ∨ x=p ∨ x=b ∨ x=c ∨ (d≤x ∧ x≤d+3*k) := by
  induction k with
  | zero => simp [tape_head]
  | succ k ih =>
    intro r hr x hx
    simp only [tape_head,word_head,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with old|rfl|rfl|rfl
    · have b := ih r old x hx
      omega
    all_goals (simp [X_head,Y,Z] at hx; omega)

theorem ribbon_head_entries (H w : List ℕ) (p c : ℕ) :
    ∀ r∈ribbonHead H w p c, ∀ x∈r.1,
      x∈H ∨ x∈w ∨ x=p ∨ (c≤x ∧ x≤c+w.length+2) := by
  intro r hr x hx
  rcases List.mem_append.mp hr with ev|odd
  · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp ev
    have up := List.mem_range.mp mi
    simp only [evenHead,List.mem_append,List.mem_singleton,List.mem_range',Nat.one_mul] at hx
    rcases hx with ((h|h)|rfl)|⟨j,hj,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_of_mem_take h))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
  · obtain rfl := List.mem_singleton.mp odd
    simp only [oddHead,List.mem_append,List.mem_singleton,List.mem_range',Nat.one_mul] at hx
    rcases hx with ((h|h)|rfl)|⟨j,hj,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

theorem cut_length (P : Pat) (u v : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) : (cutY P u v w p b c k).length+1=endY w c k := by
  simp [cutY,readY,ribbonHead_length,tape_head_length,endY]
  omega

theorem copy_head_Y (P : Pat) (u v : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (uv : u<v) (vp : v+1<p)
    (pb : p<b) (bc : b<c) (older : ∀ x∈w,x<p) :
    let L := endY w c k
    let Q := cutY P u v w p b c k
    copied (Q++[Y p b c L]) =
      some (Q++(ribbonHead [u,v,v+1] w c L++
        tape_head u v c (L-1) L (L+w.length+2) k)) := by
  let L := endY w c k
  let Q := cutY P u v w p b c k
  let f := liftY p b c L
  let d := c+w.length+2
  have cl : c<L-1 := by dsimp [L,endY]; omega
  have LL : L-1=d+3*k := by simp [L,endY,d]
  have fu : f u=u := by simp [f,liftY,show u<p by omega]
  have fv : f v=v := by simp [f,liftY,show v<p by omega]
  have fv1 : f (v+1)=v+1 := by simp [f,liftY,vp]
  have fw : w.map f=w :=
    (List.map_congr_left (fun x hx=>by simp [f,liftY,older x hx])).trans (List.map_id w)
  have fp : f p=c := by simp [f,liftY]
  have fb : f b=L-1 := by simp [f,liftY,show ¬b<p by omega,show b≠p by omega]
  have aff (i : ℕ) : f (c+i)=L+i := by
    simp [f,liftY,show ¬c+i<p by omega,show c+i≠p by omega,show c+i≠b by omega]
    omega
  have rib : (ribbonHead [u,v,v+1] w p c).map (mapRow f)=ribbonHead [u,v,v+1] w c L := by
    rw [ribbonHead_map (c':=L) (fun i _=>aff i),fw,fp]
    simp [fu,fv,fv1]
  have tap : (tape_head u v p b c d k).map (mapRow f)=tape_head u v c (L-1) L (L+w.length+2) k := by
    rw [tape_head_map (j':=L+w.length+2) (fun i _=>by
      simpa [d,Nat.add_assoc] using aff (w.length+2+i)),fu,fv,fp,fb]
    rw [show f c=L by simpa using aff 0]
  have map : optMap (fun r : Row×ℕ=>
      (ap r.1 (Y p b c L).1 2).map (fun s=>(s,r.2))) (readY u v w p b c k) =
      some (ribbonHead [u,v,v+1] w c L++tape_head u v c (L-1) L (L+w.length+2) k) := by
    rw [←rib,←tap,←List.map_append]
    apply optMap_eq_map
    intro r hr
    have ok : ∀ x∈r.1,x≤L-1 ∧ (x≤p ∨ x=b ∨ c≤x) := by
      intro x hx
      change r∈ribbonHead [u,v,v+1] w p c++tape_head u v p b c d k at hr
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
  exact copied_block (pre:=P) (blk:=readY u v w p b c k)
    (mid:=[X_head u v p c (c+w.length+2+3*k)]) (by simp) pre
    (by simp [readY,ribbonHead_length,tape_head_length,fromEnd,endY]; omega)
    (by simp [readY,ribbonHead_length,tape_head_length]) map

theorem tape_head_unsuitable (u v p b c a k : ℕ) :
    ∀ r∈tape_head u v p b c a k,suitable r.1=false :=
  WideWarmReady.tapeHead_unsuitable u v p b c a k

theorem raw_head_Y (P : Pat) (u v : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (uv : u<v) (vp : v+1<p)
    (pb : p<b) (bc : b<c) (older : ∀ x∈w,x<p) (nonempty : w≠[])
    (stable : Stable (cutY P u v w p b c k))
    (low : w.getLastD 0<p)
    (pred_p : completionPredecessor (cutY P u v w p b c k) p=w.getLastD 0)
    (pred_c : completionPredecessor (cutY P u v w p b c k) c=p) :
    let L := endY w c k
    let Q := cutY P u v w p b c k
    M (Q++[Y p b c L]) =
      some (Q++ribbonHead [u,v,v+1] (w++[p]) c L++
        tape_head u v c (L-1) L (L+w.length+3) k) := by
  let L := endY w c k
  let Q := cutY P u v w p b c k
  let a := L+w.length+2
  let i := L+w.length+1
  have cl : c<L := by dsimp [L,endY]; omega
  have ll := cut_length P u v w p b c k pre
  have cop := copy_head_Y P u v w p b c k pre uv vp pb bc older
  have mv := M_finish_head Q [] (tape_head u v c (L-1) L a k) (Y p b c L)
    [u,v,v+1] w p c L stable (by simpa only [List.nil_append] using cop) (by simp)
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

theorem first_head_predecessor (P D : Pat) (H w : List ℕ) (p c : ℕ)
    (addr : P.length+1=c) :
    completionPredecessor (P++ribbonHead H w p c++D) c=p := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega : P.length≤c-1),
    show c-1-P.length=0 by omega]
  simp [ribbonHead,evens,List.range_succ_eq_map,evenHead,fromEnd,List.range']

open LogicUnity.CrossRepo.WideSiblingDrain WideNextFrame WideWarmReady WideCallerRank

/-- The actual drained endpoint has a genuine Y move, and its
only newly required completion extends the translated spine. -/
theorem actual_first_Y (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    let k := 2^(m+1)-2
    ∃ u v : ℕ, let L := T.owner+3*k+5
      let Q := T.older++(warm u v T.owner k).dropLast
      Replay 1 T.pattern
        (Q++ribbonHead [u,v,v+1] [v+2,v+3] (T.owner+1) L++
          tape_head u v (T.owner+1) (L-1) L (L+4) k) := by
  let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
  let k := 2^(m+1)-2
  obtain ⟨u,v,ulo,uv,va,win,ready⟩ := actual_drained_ready m l x
  let a := T.owner
  let P := T.older++[retainedHead u v a]
  let p := v+3
  let c := a+1
  let w := [v+2]
  let L := a+3*k+5
  let Q := cutY P u v w p a c k
  have LL : endY w c k=L := by simp [endY,w,c,L]; omega
  have pre : P.length+1=c := by
    simp [P,c,a,T.owner_at]
  have W : T.window=warm u v a k := win
  have shape : T.pattern=Q++[Y p a c L] := by
    rw [Frame.pattern,WideLimitPair.children,List.append_nil,W]
    simp [warm,Q,cutY,P,c,p,a,w,readY,pair_head,L,List.append_assoc]
    rw [show T.owner+4+3*k+1=T.owner+3*k+5 by omega]
  have Qeq : Q=T.older++(warm u v a k).dropLast := by
    have D := congrArg List.dropLast shape
    simp only [Frame.pattern,WideLimitPair.children,List.append_nil,W,List.dropLast_concat] at D
    rw [List.dropLast_append_of_ne_nil (by simp [warm])] at D
    exact D.symm
  have hR : Ready v Q := by
    rw [Qeq]
    exact ready.appendWarmPart (fun _ hr=>List.mem_of_mem_dropLast hr)
  have pc : completionPredecessor Q c=p := by
    change completionPredecessor (P++(ribbonHead [u,v,v+1] w p c++
      tape_head u v p a c (c+w.length+2) k)++[X_head u v p c (c+w.length+2+3*k)]) c=p
    rw [←List.append_assoc P, List.append_assoc (P++ribbonHead [u,v,v+1] w p c)]
    exact first_head_predecessor _ _ _ _ _ _ pre
  have lb : p<a := va
  have mY := raw_head_Y P u v w p a c k pre uv (by dsimp [p]; omega) lb
    (by dsimp [c]; omega) (by simp [w,p]) (by simp [w]) hR.stable
    (by simp [w,p]) hR.pred pc
  dsimp only at mY
  rw [LL] at mY
  have one : case (Q++[Y p a c L])=.M := by
    apply Y_case
    · have h := cut_length P u v w p a c k pre
      rw [LL] at h
      simp only [List.length_append,List.length_singleton,Q,h,L]
      omega
    · intro no
      rw [M,no] at mY
      cases mY
    · dsimp [p]; omega
  refine ⟨u,v,?_⟩
  change Replay 1 T.pattern
    ((T.older++(warm u v a k).dropLast)++ribbonHead [u,v,v+1] [v+2,v+3] (a+1) L++
      tape_head u v (a+1) (L-1) L (L+4) k)
  rw [shape,←Qeq]
  exact .transient one mY (.done _)

end LogicUnity.CrossRepo.WideHeadEven

#print axioms LogicUnity.CrossRepo.WideHeadEven.actual_first_Y

#print axioms LogicUnity.CrossRepo.WideHeadEven.raw_head_Y
