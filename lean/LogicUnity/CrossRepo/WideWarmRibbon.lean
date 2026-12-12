import LogicUnity.CrossRepo.WideNextFrame

/-! Exact translated head for the drained caller. It carries
three fixed old columns, not necessarily 0,1,2, and keeps all
the index geometry of the original ribbon. -/

namespace LogicUnity.CrossRepo.WideWarmRibbon

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideRetainedCaller WideCallerRank WideCleanupMiddle

def evenHead (H w : List ℕ) (p c i : ℕ) : Row×ℕ :=
  (H++w.take i++[p]++List.range' c (i+2),i+3)

def oddHead (H w : List ℕ) (p c : ℕ) : Row×ℕ :=
  (H++w++[p]++List.range' c (w.length+3),w.length+3)

def evens (H w : List ℕ) (p c : ℕ) : Pat :=
  (List.range (w.length+1)).map (evenHead H w p c)

def ribbonHead (H w : List ℕ) (p c : ℕ) : Pat :=
  evens H w p c++[oddHead H w p c]

theorem ribbonHead_length (H w : List ℕ) (p c : ℕ) :
    (ribbonHead H w p c).length=w.length+2 := by
  simp [ribbonHead,evens,Nat.add_assoc]

theorem standard_ribbon (w : List ℕ) (p c : ℕ) :
    ribbon w p c=ribbonHead [0,1,2] w p c := by
  simp [ribbon,ribbonHead,evens,evenRows,evenHead,oddHead,evenRow,oddRow,head]

theorem ribbonHead_map {f : ℕ → ℕ} {H w : List ℕ} {p c c' : ℕ}
    (affine : ∀ i<w.length+3, f (c+i)=c'+i) :
    (ribbonHead H w p c).map (mapRow f) =
      ribbonHead (H.map f) (w.map f) (f p) c' := by
  unfold ribbonHead evens
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,List.length_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have up := List.mem_range.mp hi
    simp only [Function.comp_apply,evenHead,mapRow,List.map_append,List.map_cons,
      List.map_nil,List.map_take]
    rw [ranges_map _ _ _ _ (fun d hd=>affine d (by omega))]
  · simp only [oddHead,mapRow,List.map_append,List.map_cons,List.map_nil,
      List.length_map,ranges_map _ _ _ _ affine]

def X_head (u v p c j : ℕ) : Row×ℕ := ([u,v,p,c,j,j+1],3)
def word_head (u v p b c j : ℕ) : Pat := [X_head u v p c j,Y p b c (j+1),Z p b (j+2)]

def tape_head (u v p b c j : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => tape_head u v p b c j k++word_head u v p b c (j+3*k)

def pair_head (u v p b c j : ℕ) : Pat := [X_head u v p c j,Y p b c (j+1)]

theorem tape_head_eq (p b c j k : ℕ) : tape_head 0 1 p b c j k=tape p b c j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tape_head,tape,ih]
    rfl

theorem tape_head_map {f : ℕ → ℕ} {u v p b c j j' k : ℕ}
    (affine : ∀ i≤3*k, f (j+i)=j'+i) :
    (tape_head u v p b c j k).map (mapRow f)=
      tape_head (f u) (f v) (f p) (f b) (f c) j' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tape_head,tape_head,List.map_append,ih (fun i hi=>affine i (by omega))]
    have a₀ := affine (3*k) (by omega)
    have a₁ := affine (3*k+1) (by omega)
    have a₂ := affine (3*k+2) (by omega)
    have a₃ := affine (3*k+3) (by omega)
    simp [word_head,X_head,Y,Z,mapRow,Nat.add_assoc,a₀,a₁,a₂,a₃]

theorem pair_head_map {f : ℕ → ℕ} {u v p b c j j' : ℕ}
    (affine : ∀ i≤2, f (j+i)=j'+i) :
    (pair_head u v p b c j).map (mapRow f)=
      pair_head (f u) (f v) (f p) (f b) (f c) j' := by
  have a₀ := affine 0 (by decide)
  simp only [Nat.add_zero] at a₀
  simp [pair_head,X_head,Y,mapRow,a₀,affine 1 (by decide),affine 2 (by decide)]

def warm (u v a k : ℕ) : Pat :=
  [retainedHead u v a]++ribbonHead [u,v,v+1] [v+2] (v+3) (a+1)++
    tape_head u v (v+3) a (a+1) (a+4) k++pair_head u v (v+3) a (a+1) (a+4+3*k)

theorem warm_eq_caller {p₀ p₁ p₂ : ℕ} (u v a k : ℕ)
    (lo : 2<p₀) (step₀ : p₀<p₁) (step₁ : p₁<p₂) :
    caller p₀ p₁ p₂ u v a k=warm u v a k := by
  let f := redirect p₀ p₁ p₂ u v a
  have aff (i : ℕ) : f (p₂+i)=a+i := by
    unfold f redirect
    split_ifs <;> omega
  have low0 : f 0=u := by simp [f,redirect]
  have low1 : f 1=v := by simp [f,redirect]
  have low2 : f 2=v+1 := by simp [f,redirect]
  have low3 : f p₀=v+2 := by
    simp [f,redirect,show p₀≠0 by omega,show p₀≠1 by omega,show p₀≠2 by omega]
  have low4 : f p₁=v+3 := by
    simp [f,redirect,show p₁≠0 by omega,show p₁≠1 by omega,show p₁≠2 by omega,show p₁≠p₀ by omega]
  have a0 : f p₂=a := by simpa using aff 0
  have a1 : f (p₂+1)=a+1 := aff 1
  have mh : mapRow f (X p₀ p₁ p₂)=retainedHead u v a := by
    simp [X,retainedHead,transferRequest,mapRow,low0,low1,low3,low4,a0,a1]
  have rib : (ribbon [p₀] p₁ (p₂+1)).map (mapRow f)=
      ribbonHead [u,v,v+1] [v+2] (v+3) (a+1) := by
    rw [standard_ribbon,ribbonHead_map (c':=a+1) (fun i _=>by
      simpa [Nat.add_assoc] using aff (1+i))]
    simp [low0,low1,low2,low3,low4]
  have tap : (tape p₁ p₂ (p₂+1) (p₂+4) k).map (mapRow f)=
      tape_head u v (v+3) a (a+1) (a+4) k := by
    rw [←tape_head_eq,tape_head_map (j':=a+4) (fun i _=>by
      simpa [Nat.add_assoc] using aff (4+i))]
    rw [low0,low1,low4,a0,a1]
  have pair : (lastPair p₁ p₂ (p₂+1) (p₂+4+3*k)).map (mapRow f)=
      pair_head u v (v+3) a (a+1) (a+4+3*k) := by
    change (pair_head 0 1 p₁ p₂ (p₂+1) (p₂+4+3*k)).map (mapRow f)=_
    rw [pair_head_map (j':=a+4+3*k) (fun i _=>by
      simpa [Nat.add_assoc] using aff (4+3*k+i))]
    rw [low0,low1,low4,a0,a1]
  change (archived p₀ p₁ p₂ k).map (mapRow f)=_
  simp only [archived,warm,List.map_append,List.map_cons,List.map_nil,mh,rib,tap,pair]

theorem warm_shift (u v a k d : ℕ) (uv : u<v) (va : v+3<a) :
    (warm u v a k).map (mapRow (sh a d))=warm u v (a+d) k := by
  let f := sh a d
  have su : f u=u := by simp [f,sh,show u<a by omega]
  have sv : f v=v := by simp [f,sh,show v<a by omega]
  have sv1 : f (v+1)=v+1 := by simp [f,sh,show v+1<a by omega]
  have sv2 : f (v+2)=v+2 := by simp [f,sh,show v+2<a by omega]
  have sv3 : f (v+3)=v+3 := by simp [f,sh,va]
  have aff (i : ℕ) : f (a+i)=a+d+i := by
    simp [f,sh,show ¬a+i<a by omega]
    omega
  have a0 : f a=a+d := by simpa using aff 0
  have a1 : f (a+1)=a+d+1 := aff 1
  have h : mapRow f (retainedHead u v a)=retainedHead u v (a+d) :=
    retainedHead_shift a d u v a va uv le_rfl
  have rib : (ribbonHead [u,v,v+1] [v+2] (v+3) (a+1)).map (mapRow f)=
      ribbonHead [u,v,v+1] [v+2] (v+3) (a+d+1) := by
    rw [ribbonHead_map (c':=a+d+1) (fun i _=>by simpa [Nat.add_assoc] using aff (1+i))]
    simp [su,sv,sv1,sv2,sv3]
  have tap : (tape_head u v (v+3) a (a+1) (a+4) k).map (mapRow f)=
      tape_head u v (v+3) (a+d) (a+d+1) (a+d+4) k := by
    rw [tape_head_map (j':=a+d+4) (fun i _=>by simpa [Nat.add_assoc] using aff (4+i)),
      su,sv,sv3,a0,a1]
  have pair : (pair_head u v (v+3) a (a+1) (a+4+3*k)).map (mapRow f)=
      pair_head u v (v+3) (a+d) (a+d+1) (a+d+4+3*k) := by
    rw [pair_head_map (j':=a+d+4+3*k) (fun i _=>by simpa [Nat.add_assoc] using aff (4+3*k+i)),
      su,sv,sv3,a0,a1]
  change (warm u v a k).map (mapRow f)=_
  simp only [warm,List.map_append,List.map_cons,List.map_nil,h,rib,tap,pair]

open LogicUnity.CrossRepo.WideSiblingDrain WideNextFrame

theorem drain_prefix : ∀ (k : ℕ) (F : WideSiblingDrain.Frame k) (x : Choices k),
    F.older<+:(drain k F x).older
  | 0,_,_ => List.prefix_rfl
  | k+1,F,x => (List.prefix_append ..).trans (drain_prefix k (F.next (x.1+1)) x.2)

/-- Every drained endpoint of every next limit is the explicit
translated Y ribbon, with the earlier two-row read window still
in its actual prefix. -/
theorem drained_seed_shape (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ (P D : Pat) (u v p₁ p₂ a : ℕ),
      T.pattern=(P++evenRows [3,p₁,p₂] u v++D)++warm u v a (2^(m+1)-2) ∧
      P.length+1=v ∧ 3<u ∧ u<v ∧ v+3<a ∧ Stable P := by
  let F := nextFrame m
  let G := F.withCount (2^(l+1))
  let T := drain (2^(l+1)) G x
  have data : CallerShape F (2^(m+1)-2) := (Classical.choose_spec (nextLimit_frame m)).2.2.2
  obtain ⟨P,u,v,p₁,p₂,ulo,uv,po,pp,_,pl,stable,rows,own,win,_⟩ := data.shape
  have pref : F.older<+:T.older := drain_prefix _ G x
  obtain ⟨D,e⟩ := pref
  have le : F.owner≤T.owner := drain_owner_le _ G x
  have va : v+3<F.owner := by omega
  have shape : T.window=warm u v T.owner (2^(m+1)-2) := by
    rw [drain_window _ G x]
    change F.window.map (mapRow (sh F.owner (T.owner-F.owner)))=_
    rw [win,warm_eq_caller _ _ _ _ (by decide : 2<(3:ℕ)) po pp,
      warm_shift _ _ _ _ _ uv va,show F.owner+(T.owner-F.owner)=T.owner by omega]
  refine ⟨P,D,u,v,p₁,p₂,T.owner,?_,pl,ulo,uv,by omega,stable⟩
  change T.pattern=_
  simp only [Frame.pattern,WideLimitPair.children,List.append_nil,shape,←e,rows]

end LogicUnity.CrossRepo.WideWarmRibbon

#print axioms LogicUnity.CrossRepo.WideWarmRibbon.drained_seed_shape

#print axioms LogicUnity.CrossRepo.WideWarmRibbon.warm_eq_caller
