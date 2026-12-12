import LogicUnity.CrossRepo.WideCompletionRibbon

/-! The two actual read windows of the growing completion ribbon.
There is no assumption that the copied word remains below its
old parent. Only addresses named by the request are in scope. -/
namespace LogicUnity.CrossRepo.WideAlternatingSeam

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon

def X (p c i : ℕ) : Row × ℕ := ([0,1,p,c,i,i+1],3)
def Y (p b c i : ℕ) : Row × ℕ := ([p,b,c,i-1,i,i+1],2)
def Z (p b i : ℕ) : Row × ℕ := ([p,b,i,i+1],1)

def word (p b c d : ℕ) : Pat := [X p c d,Y p b c (d+1),Z p b (d+2)]

def tape (p b c d : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => tape p b c d k ++ word p b c (d+3*k)

theorem tape_length (p b c d k : ℕ) : (tape p b c d k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tape,word,ih]; omega

theorem tape_unsuitable (p b c d k : ℕ) :
    ∀ r∈tape p b c d k,suitable r.1=false := by
  induction k with
  | zero => simp [tape]
  | succ k ih =>
    intro r hr
    simp only [tape,word,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with old|rfl|rfl|rfl
    · exact ih _ old
    all_goals simp [X,Y,Z,suitable]

theorem tape_entries (p b c d k : ℕ) :
    ∀ r∈tape p b c d k, ∀ x∈r.1,
      x=0 ∨ x=1 ∨ x=p ∨ x=b ∨ x=c ∨ (d≤x ∧ x≤d+3*k) := by
  induction k with
  | zero => simp [tape]
  | succ k ih =>
    intro r hr x hx
    simp only [tape,word,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with old|rfl|rfl|rfl
    · rcases ih _ old _ hx with h|h|h|h|h|⟨lo,hi⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lo,by omega⟩))))
    all_goals (simp [X,Y,Z] at hx; omega)

theorem tape_map {f : ℕ → ℕ} {p b c d p' b' c' d' k : ℕ}
    (zero : f 0=0) (one : f 1=1) (ep : f p=p') (eb : f b=b') (ec : f c=c')
    (affine : ∀ u≤3*k, f (d+u)=d'+u) :
    (tape p b c d k).map (mapRow f)=tape p' b' c' d' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tape,tape,List.map_append,ih (fun u hu=>affine u (by omega))]
    have a₀ := affine (3*k) (by omega)
    have a₁ := affine (3*k+1) (by omega)
    have a₂ := affine (3*k+2) (by omega)
    have a₃ := affine (3*k+3) (by omega)
    simp [word,X,Y,Z,mapRow,zero,one,ep,eb,ec,Nat.add_assoc,a₀,a₁,a₂,a₃]

def liftY (p b c L x : ℕ) : ℕ :=
  if x<p then x else if x=p then c else if x=b then L-1 else L+x-c

theorem liftY_entry {p b c L x : ℕ} (pb : p<b) (bc : b<c) (_cl : c<L-1)
    (bd : x≤L-1) (ok : x≤p ∨ x=b ∨ c≤x) :
    apEntry (Y p b c L).1 2 x=some (liftY p b c L x) := by
  unfold apEntry liftY Y
  change (if L-1 < x then none else if x < p then some x
    else if x < c then
      (if x∈([p,b,c,L-1,L,L+1] : Row) then
        some ([p,b,c,L-1,L,L+1].getD
          (([p,b,c,L-1,L,L+1] : Row).idxOf x+2) 0)
      else none)
    else some (L+x-c)) = _
  rw [if_neg (not_lt.mpr bd)]
  by_cases lo : x<p
  · simp [lo]
  rw [if_neg lo,if_neg lo]
  rcases ok with h|eq|hi
  · have xp : x=p := by omega
    subst x
    simp [show p<c by omega]
  · subst x
    simp [bc,show p≠b by omega,show b≠p by omega]
  · simp [not_lt.mpr hi,show x≠p by omega,show x≠b by omega]

theorem ribbon_entries (w : List ℕ) (p c : ℕ) :
    ∀ r∈ribbon w p c, ∀ x∈r.1,
      x=0 ∨ x=1 ∨ x=2 ∨ x∈w ∨ x=p ∨ (c≤x ∧ x≤c+w.length+2) := by
  intro r hr x hx
  simp only [ribbon,List.mem_append,List.mem_singleton] at hr
  rcases hr with hr|rfl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have up := List.mem_range.mp hi
    simp only [evenRow,head,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_range',Nat.one_mul] at hx
    rcases hx with (((rfl|rfl|rfl)|e)|rfl)|⟨d,hd,e⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · simp only [oddRow,head,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_range',Nat.one_mul] at hx
    rcases hx with (((rfl|rfl|rfl)|e)|rfl)|⟨d,hd,e⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

def readY (w : List ℕ) (p b c k : ℕ) : Pat :=
  ribbon w p c ++ tape p b c (c+w.length+2) k

def cutY (P : Pat) (w : List ℕ) (p b c k : ℕ) : Pat :=
  P++readY w p b c k++[X p c (c+w.length+2+3*k)]

def atY (w : List ℕ) (c k : ℕ) : ℕ := c+w.length+2+3*k+1

theorem cutY_length (P : Pat) (w : List ℕ) (p b c k : ℕ) (pre : P.length+1=c) :
    (cutY P w p b c k).length+1=atY w c k := by
  simp [cutY,readY,tape_length,ribbon_length,atY]
  omega

theorem even_window_copy (P : Pat) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (lp : 2<p) (pb : p<b) (bc : b<c)
    (older : ∀ a∈w,a<p) :
    let L := atY w c k
    let Q := cutY P w p b c k
    copied (Q++[Y p b c L]) =
      some (Q++(ribbon w c L++tape c (L-1) L (L+w.length+2) k)) := by
  let L := atY w c k
  let Q := cutY P w p b c k
  let F := liftY p b c L
  let d := c+w.length+2
  have cl : c<L-1 := by dsimp [L,atY]; omega
  have z : F 0=0 := by simp [F,liftY,show 0<p by omega]
  have o : F 1=1 := by simp [F,liftY,show 1<p by omega]
  have t : F 2=2 := by simp [F,liftY,lp]
  have fp : F p=c := by simp [F,liftY]
  have fb : F b=L-1 := by simp [F,liftY,show ¬b<p by omega,show b≠p by omega]
  have affine (i : ℕ) : F (c+i)=L+i := by
    simp [F,liftY,show ¬c+i<p by omega,show c+i≠p by omega,show c+i≠b by omega]
    omega
  have ribbonMap : (ribbon w p c).map (mapRow F)=ribbon w c L :=
    ribbon_copy z o t (fun a ha=> by simp [F,liftY,older a ha]) fp (fun i _=>affine i)
  have tapeMap : (tape p b c d k).map (mapRow F) =
      tape c (L-1) L (L+w.length+2) k :=
    tape_map z o fp fb (by simpa using affine 0)
      (fun u _=>by simpa [d,Nat.add_assoc] using affine (w.length+2+u))
  have relabel : optMap (fun r : Row × ℕ =>
        (ap r.1 (Y p b c L).1 2).map (fun s=>(s,r.2))) (readY w p b c k) =
      some (ribbon w c L++tape c (L-1) L (L+w.length+2) k) := by
    rw [←tapeMap,←ribbonMap,←List.map_append]
    apply optMap_eq_map
    intro r hr
    have bound : ∀ x∈r.1, x≤L-1 ∧ (x≤p ∨ x=b ∨ c≤x) := by
      intro x hx
      have LL : L-1=d+3*k := by simp [L,atY,d]
      change r∈ribbon w p c ++ tape p b c d k at hr
      rcases List.mem_append.mp hr with h|h
      · rcases ribbon_entries w p c r h x hx with rfl|rfl|rfl|hw|rfl|⟨lo,hi⟩
        · omega
        · omega
        · omega
        · have := older x hw
          omega
        · omega
        · dsimp [d] at LL
          omega
      · rcases tape_entries p b c d k r h x hx with rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩
        all_goals (dsimp [d] at *; omega)
    have map := ap_of_entries (s:=r.1) (t:=(Y p b c L).1) (l:=2) (g:=F)
      (by simp [Y,fromEnd]; omega)
      (fun x hx=>liftY_entry pb bc cl (bound x hx).1 (bound x hx).2)
    rw [map]
    rfl
  change copied (Q++[Y p b c L]) =
      some (Q++(ribbon w c L++tape c (L-1) L (L+w.length+2) k))
  exact copied_block (pre:=P) (blk:=readY w p b c k)
    (mid:=[X p c (c+w.length+2+3*k)]) (by simp) pre
    (by simp [readY,ribbon_length,tape_length,fromEnd,L,atY]; omega)
    (by simp [readY,ribbon_length,tape_length]) relabel

theorem even_window_M (P : Pat) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (lp : 2<p) (pb : p<b) (bc : b<c)
    (older : ∀ a∈w,a<p)
    (stable : Stable (cutY P w p b c k))
    (lowlt : low w<p)
    (ppred : completionPredecessor (cutY P w p b c k) p=low w)
    (cpred : completionPredecessor (cutY P w p b c k) c=p) :
    let L := atY w c k
    let Q := cutY P w p b c k
    M (Q++[Y p b c L]) =
      some (Q++ribbon (w++[p]) c L++tape c (L-1) L (L+w.length+3) k) := by
  let L := atY w c k
  let Q := cutY P w p b c k
  let d := L+w.length+2
  let i := L+w.length+1
  have cl : c<L := by dsimp [L,atY]; omega
  have ll : Q.length+1=L := cutY_length P w p b c k pre
  have cp := even_window_copy P w p b c k pre lp pb bc older
  have out := M_finish_ribbon Q [] (tape c (L-1) L d k) (Y p b c L) w p c L
    stable (by simpa only [List.nil_append] using cp) (by simp)
    (tape_unsuitable c (L-1) L d k) (by simpa only [List.append_nil] using ll) lowlt (by omega)
    (by simpa only [List.append_nil] using cpred)
    (by simpa only [List.append_nil] using ppred) cl
  have T : (tape c (L-1) L d k).map (mapRow (bump i)) =
      tape c (L-1) L (L+w.length+3) k := by
    refine tape_map ?_ ?_ ?_ ?_ ?_ ?_
    · simp [bump]
    · have : ¬i<1 := by dsimp [i]; omega
      simp [bump,this]
    · have : ¬i<c := by dsimp [i]; omega
      simp [bump,this]
    · have : ¬i<L-1 := by dsimp [i]; omega
      simp [bump,this]
    · have : ¬i<L := by dsimp [i]; omega
      simp [bump,this]
    · intro u hu
      have : i<d+u := by dsimp [i,d]; omega
      simp [bump,this,d]
      omega
  simp only [List.append_nil] at out
  rw [T] at out
  exact out

def lastPair (p b c d : ℕ) : Pat := [X p c d,Y p b c (d+1)]

theorem lastPair_map {f : ℕ → ℕ} {p b c d p' b' c' d' : ℕ}
    (zero : f 0=0) (one : f 1=1) (ep : f p=p') (eb : f b=b') (ec : f c=c')
    (affine : ∀ u≤2, f (d+u)=d'+u) :
    (lastPair p b c d).map (mapRow f)=lastPair p' b' c' d' := by
  have z := affine 0 (by decide)
  simp only [Nat.add_zero] at z
  simp [lastPair,X,Y,mapRow,zero,one,ep,eb,ec,z,affine 1 (by decide),affine 2 (by decide)]

theorem lastPair_unsuitable (p b c d : ℕ) :
    ∀ r∈lastPair p b c d,suitable r.1=false := by
  intro r hr
  simp only [lastPair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp [X,Y,suitable]

theorem lastPair_entries (p b c d : ℕ) :
    ∀ r∈lastPair p b c d, ∀ x∈r.1,
      x=0 ∨ x=1 ∨ x=p ∨ x=b ∨ x=c ∨ (d≤x ∧ x≤d+2) := by
  intro r hr x hx
  simp only [lastPair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> (simp [X,Y] at hx; omega)

def readZ (w : List ℕ) (p b k : ℕ) : Pat :=
  let c := b+1
  let d := c+w.length+2
  [X (low w) p b]++ribbon w p c++tape p b c d k++lastPair p b c (d+3*k)

def atZ (w : List ℕ) (b k : ℕ) : ℕ := b+1+w.length+2+3*k+2

def cutZ (P : Pat) (w : List ℕ) (p b k : ℕ) : Pat := P++readZ w p b k

theorem cutZ_length (P : Pat) (w : List ℕ) (p b k : ℕ) (pre : P.length+1=b) :
    (cutZ P w p b k).length+1=atZ w b k := by
  simp [cutZ,readZ,lastPair,tape_length,ribbon_length,atZ]
  omega

theorem odd_window_copy (P : Pat) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) (lp : 2<p) (pb : p<b)
    (older : ∀ a∈w,a<p) (lowlt : low w<p) :
    let L := atZ w b k
    let Q := cutZ P w p b k
    let d' := L+1+w.length+2
    copied (Q++[Z p b L]) =
      some (Q++([X (low w) b L]++ribbon w b (L+1)++
        (tape b L (L+1) d' k++lastPair b L (L+1) (d'+3*k)))) := by
  let L := atZ w b k
  let c := b+1
  let d := c+w.length+2
  let Q := cutZ P w p b k
  let F := sub p b (L-b)
  let d' := L+1+w.length+2
  have bl : b<L := by dsimp [L,atZ]; omega
  have hc : c≤L := by dsimp [c]; omega
  have z : F 0=0 := by simp [F,sub,show 0<p by omega]
  have o : F 1=1 := by simp [F,sub,show 1<p by omega]
  have t : F 2=2 := by simp [F,sub,lp]
  have fp : F p=b := by simp [F,sub]
  have affine (i : ℕ) : F (b+i)=L+i := by
    simp [F,sub,show ¬b+i<p by omega,show b+i≠p by omega]
    omega
  have fb : F b=L := by simpa using affine 0
  have fc : F c=L+1 := affine 1
  have hp : F (low w)=low w := by simp [F,sub,lowlt]
  have first : mapRow F (X (low w) p b)=X (low w) b L := by
    simp [mapRow,X,z,o,hp,fp,fb,affine 1]
  have ribbonMap : (ribbon w p c).map (mapRow F)=ribbon w b (L+1) :=
    ribbon_copy z o t (fun a ha=> by simp [F,sub,older a ha]) fp
      (fun i _=>by simpa [c,Nat.add_assoc] using affine (1+i))
  have tapeMap : (tape p b c d k).map (mapRow F)=tape b L (L+1) d' k :=
    tape_map z o fp fb fc (fun i _=>by simpa [d,d',c,Nat.add_assoc] using affine (1+w.length+2+i))
  have pairMap : (lastPair p b c (d+3*k)).map (mapRow F)=lastPair b L (L+1) (d'+3*k) :=
    lastPair_map z o fp fb fc (fun i _=>by simpa [d,d',c,Nat.add_assoc] using affine (1+w.length+2+3*k+i))
  have relabel : optMap (fun r : Row × ℕ =>
        (ap r.1 (Z p b L).1 1).map (fun s=>(s,r.2))) (readZ w p b k) =
      some ([X (low w) b L]++ribbon w b (L+1)++
        (tape b L (L+1) d' k++lastPair b L (L+1) (d'+3*k))) := by
    have target : (readZ w p b k).map (mapRow F) =
        [X (low w) b L]++ribbon w b (L+1)++
        (tape b L (L+1) d' k++lastPair b L (L+1) (d'+3*k)) := by
      change ([X (low w) p b]++ribbon w p c++tape p b c d k++
        lastPair p b c (d+3*k)).map (mapRow F)=_
      simp only [List.map_append,List.map_cons,List.map_nil,first,ribbonMap,tapeMap,pairMap,List.append_assoc]
    rw [←target]
    apply optMap_eq_map
    intro r hr
    have bound : ∀ x∈r.1,x≤L ∧ (x≤p ∨ b≤x) := by
      intro x hx
      change r∈[X (low w) p b]++ribbon w p c++tape p b c d k++lastPair p b c (d+3*k) at hr
      simp only [List.mem_append,List.mem_singleton] at hr
      have LL : L=d+3*k+2 := rfl
      rcases hr with ((rfl|hr)|hr)|hr
      · simp [X] at hx
        omega
      · rcases ribbon_entries w p c r hr x hx with rfl|rfl|rfl|hw|rfl|⟨lo,hi⟩
        · omega
        · omega
        · omega
        · have := older x hw
          omega
        · omega
        · dsimp [c,d] at *
          omega
      · rcases tape_entries p b c d k r hr x hx with rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩
        all_goals (dsimp [c,d] at *; omega)
      · rcases lastPair_entries p b c (d+3*k) r hr x hx with rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩
        all_goals (dsimp [c,d] at *; omega)
    have map := ap_of_entries (s:=r.1) (t:=(Z p b L).1) (l:=1) (g:=F)
      (by simp [Z,fromEnd]; omega)
      (fun x hx=>apEntry_C pb bl (bound x hx).1 (bound x hx).2)
    rw [map]
    rfl
  have copy := copied_block (pre:=P) (blk:=readZ w p b k) (mid:=[])
    (by simp [Z] : 1+2≤(Z p b L).1.length) pre
    (by change (readZ w p b k).length=L-b; simp [readZ,ribbon_length,tape_length,lastPair,L,atZ]; omega)
    (by simp [readZ,ribbon_length,tape_length,lastPair]; omega) relabel
  change copied (P++readZ w p b k++[Z p b L]) =
    some (P++readZ w p b k++([X (low w) b L]++ribbon w b (L+1)++
        (tape b L (L+1) d' k++lastPair b L (L+1) (d'+3*k))))
  simpa only [List.append_nil,Z] using copy

theorem predecessor_append (Q D : Pat) {x : ℕ} (lt : x-1<Q.length) :
    completionPredecessor (Q++D) x=completionPredecessor Q x := by
  unfold completionPredecessor
  rw [List.getD_append _ _ _ _ lt]

theorem odd_window_M (P : Pat) (w : List ℕ) (p b k : ℕ)
    (pre : P.length+1=b) (lp : 2<p) (pb : p<b)
    (older : ∀ a∈w,a<p) (lowlt : low w<p)
    (stable : Stable (cutZ P w p b k))
    (ppred : completionPredecessor (cutZ P w p b k) p=low w)
    (bpred : completionPredecessor (cutZ P w p b k) b=p) :
    let L := atZ w b k
    let Q := cutZ P w p b k
    let d' := L+1+w.length+3
    M (Q++[Z p b L]) =
      some (Q++[X (low w) b L]++ribbon (w++[p]) b (L+1)++
        (tape b L (L+1) d' k++lastPair b L (L+1) (d'+3*k))) := by
  let L := atZ w b k
  let Q := cutZ P w p b k
  let c := L+1
  let d := c+w.length+2
  let i := c+w.length+1
  let A := [X (low w) b L]
  let D := tape b L c d k++lastPair b L c (d+3*k)
  have bl : b<L := by dsimp [L,atZ]; omega
  have ll : Q.length+1=L := cutZ_length P w p b k pre
  have qc : (Q++A).length+1=c := by simp [A,c]; omega
  have bp : completionPredecessor (Q++A) b=p := by
    rw [predecessor_append _ _ (by omega)]
    exact bpred
  have pp : completionPredecessor (Q++A) p=low w := by
    rw [predecessor_append _ _ (by omega)]
    exact ppred
  have eA : ∀ r∈A,suitable r.1=false := by simp [A,X,suitable]
  have eD : ∀ r∈D,suitable r.1=false := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact tape_unsuitable _ _ _ _ _ _ h
    · exact lastPair_unsuitable _ _ _ _ _ h
  have out := M_finish_ribbon Q A D (Z p b L) w p b c
    stable (odd_window_copy P w p b k pre lp pb older lowlt)
    eA eD qc lowlt pb bp pp (by dsimp [c]; omega)
  have H (x : ℕ) (le : x≤c) : bump i x=x := by
    unfold bump
    exact if_neg (by dsimp [i]; omega)
  have ht (u : ℕ) : bump i (d+u)=d+1+u := by
    unfold bump
    rw [if_pos (by dsimp [i,d]; omega)]
    omega
  have tm : (tape b L c d k).map (mapRow (bump i))=tape b L c (d+1) k :=
    tape_map (H _ (by dsimp [c]; omega)) (H _ (by dsimp [c]; omega))
      (H _ (by dsimp [c]; omega)) (H _ (by dsimp [c]; omega)) (H _ le_rfl) (fun u _=>ht u)
  have pm : (lastPair b L c (d+3*k)).map (mapRow (bump i))=lastPair b L c (d+1+3*k) :=
    lastPair_map (H _ (by dsimp [c]; omega)) (H _ (by dsimp [c]; omega))
      (H _ (by dsimp [c]; omega)) (H _ (by dsimp [c]; omega)) (H _ le_rfl)
      (fun u _=>by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht (3*k+u))
  have T : D.map (mapRow (bump i)) =
      tape b L c (d+1) k++lastPair b L c (d+1+3*k) := by
    unfold D
    rw [List.map_append,tm,pm]
  rw [T] at out
  exact out

theorem Y_case {Q : Pat} {p b c L : ℕ} (sz : (Q++[Y p b c L]).length≠2)
    (defined : copied (Q++[Y p b c L])≠none) (pos : 0<p) :
    case (Q++[Y p b c L])=.M := by
  rw [case,if_neg sz,if_neg defined,kind,if_neg sz,List.getLast?_append,List.getLast?_singleton]
  simp [Y,show p≠0 by omega]

theorem Z_case {Q : Pat} {p b L : ℕ} (sz : (Q++[Z p b L]).length≠2)
    (defined : copied (Q++[Z p b L])≠none) :
    case (Q++[Z p b L])=.M := by
  rw [case,if_neg sz,if_neg defined,kind,if_neg sz,List.getLast?_append,List.getLast?_singleton]
  simp [Z]

end LogicUnity.CrossRepo.WideAlternatingSeam


#print axioms LogicUnity.CrossRepo.WideAlternatingSeam.even_window_copy
#print axioms LogicUnity.CrossRepo.WideAlternatingSeam.even_window_M

#print axioms LogicUnity.CrossRepo.WideAlternatingSeam.odd_window_copy
#print axioms LogicUnity.CrossRepo.WideAlternatingSeam.odd_window_M
