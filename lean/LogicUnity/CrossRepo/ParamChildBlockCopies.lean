import LogicUnity.CrossRepo.ParamChildBlock

/-!
The third base name moves when a whole child body is copied at seam 5.
Its next header therefore copies the entire preceding window, starting at
row four, not just row four. This file records that source and its entry
map without discarding the sibling word or assuming completion is trivial.
-/
namespace LogicUnity.CrossRepo.ParamChildBlockCopies

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy
open RawStableFrontier RawReplicaSweep RawTransientClosure
open RawFrozenSuffixCopy BOGainLimit BOGainMultiplication

def rootHeader (a j : ℕ) : Row × ℕ := ([3,4,a,j,j+1],2)
def nodeHeader (a p j : ℕ) : Row × ℕ := ([3,4,a,p,j,j+1],3)

/-- Old row 3 becomes the new parent; the copied interval starts at row 4. -/
def redirect (p j : ℕ) : ℕ → ℕ := sub 3 p (j-4)

theorem root_entry {a j x : ℕ} (hj : 4 ≤ j) (hx : x ≤ a) :
    apEntry (rootHeader a j).1 2 x = some (redirect a j x) := by
  unfold apEntry rootHeader
  change (if a < x then none else if x < 3 then some x else
    if x < 4 then (if x ∈ [3,4,a,j,j+1] then
      some (([3,4,a,j,j+1] : Row).getD (([3,4,a,j,j+1] : Row).idxOf x+2) 0)
      else none) else some (j+x-4)) = _
  rw [if_neg (by omega)]
  rcases Nat.lt_trichotomy x 3 with h | rfl | h
  · simp [h,redirect,sub]
  · simp [redirect,sub]
  · simp [show ¬x<3 by omega,show ¬x<4 by omega,redirect,sub,
      show x≠3 by omega]
    omega

theorem node_entry {a p j x : ℕ} (hj : 4 ≤ j) (hx : x ≤ a) :
    apEntry (nodeHeader a p j).1 3 x = some (redirect p j x) := by
  unfold apEntry nodeHeader
  change (if a < x then none else if x < 3 then some x else
    if x < 4 then (if x ∈ [3,4,a,p,j,j+1] then
      some (([3,4,a,p,j,j+1] : Row).getD (([3,4,a,p,j,j+1] : Row).idxOf x+3) 0)
      else none) else some (j+x-4)) = _
  rw [if_neg (by omega)]
  rcases Nat.lt_trichotomy x 3 with h | rfl | h
  · simp [h,redirect,sub]
  · simp [redirect,sub]
  · simp [show ¬x<3 by omega,show ¬x<4 by omega,redirect,sub,
      show x≠3 by omega]
    omega

theorem root_row {a j : ℕ} (hj : 4 ≤ j) {r : Row × ℕ}
    (bound : ∀ x ∈ r.1, x ≤ a) :
    remap (rootHeader a j) r = some (mapRow (redirect a j) r) := by
  unfold remap
  change Option.map (fun t => (t,r.2)) (ap r.1 (rootHeader a j).1 2) = _
  rw [ap_of_entries (g:=redirect a j) (by change ¬(5<4 ∨ 4=0);decide :
    ¬ ((rootHeader a j).1.length < 2+2 ∨ fromEnd (rootHeader a j).1 (2+2)=0))
    (fun x hx => root_entry hj (bound x hx))]
  rfl

theorem node_row {a p j : ℕ} (hj : 4 ≤ j) {r : Row × ℕ}
    (bound : ∀ x ∈ r.1, x ≤ a) :
    remap (nodeHeader a p j) r = some (mapRow (redirect p j) r) := by
  unfold remap
  change Option.map (fun t => (t,r.2)) (ap r.1 (nodeHeader a p j).1 3) = _
  rw [ap_of_entries (g:=redirect p j) (by change ¬(6<5 ∨ 4=0);decide :
    ¬ ((nodeHeader a p j).1.length < 3+2 ∨ fromEnd (nodeHeader a p j).1 (3+2)=0))
    (fun x hx => node_entry hj (bound x hx))]
  rfl

def front : Pat := base ++ [nodeRow 0 3]
def window (T : Pat) : Pat := [nodeRow 3 4] ++ T

theorem window_split (T : Pat) : front ++ window T = stem4 ++ T := rfl

theorem window_bounds {T : Pat} (v : Valid (stem4++T)) :
    ∀ r ∈ window T, ∀ x ∈ r.1, x ≤ 5+T.length := by
  have v' : Valid (front++window T) := (window_split T).symm ▸ v
  have h := valid_suffix_bounds v' rfl (show front.length+1=4 from rfl)
  intro r hr x hx
  have q := h r hr x hx
  simp only [window,List.length_append,List.length_singleton] at q
  omega

theorem window_head {p j : ℕ} (hp : p≠0) (hj : 4≤j) (T : Pat) :
    (window T).map (mapRow (redirect p j)) =
      [nodeRow p j] ++ T.map (mapRow (redirect p j)) := by
  have a : 4+(j-4)=j := by omega
  have b : 5+(j-4)=j+1 := by omega
  simp [window,mapRow,redirect,sub,nodeRow,hp,a,b]

/-- The source is row four followed by the entire earlier tail. -/
theorem root_copied {T : Pat} (v : Valid (stem4++T)) (D : Pat) {j : ℕ}
    (hj : 4 ≤ j) :
    copied (stem4++T++D++[rootHeader (5+T.length) j]) =
      some (stem4++T++D++(window T).map (mapRow (redirect (5+T.length) j))) := by
  have cp : optMap (remap (rootHeader (5+T.length) j)) (window T) =
      some ((window T).map (mapRow (redirect (5+T.length) j))) :=
    optMap_eq_map (fun r hr => root_row hj (window_bounds v r hr))
  have out := copied_block (pre:=front) (blk:=window T) (mid:=D)
    (t:=(rootHeader (5+T.length) j).1) (l:=2)
    (by change 4≤5;decide) rfl
    (by simp only [window,List.length_append,List.length_singleton];
        change 1+T.length=5+T.length-4; omega)
    (by change 3+(window T).length+D.length≠1;omega) cp
  simpa only [window_split,rootHeader] using out

theorem node_copied {T : Pat} (v : Valid (stem4++T)) (D : Pat) (p : ℕ) {j : ℕ}
    (hj : 4 ≤ j) :
    copied (stem4++T++D++[nodeHeader (5+T.length) p j]) =
      some (stem4++T++D++(window T).map (mapRow (redirect p j))) := by
  have cp : optMap (remap (nodeHeader (5+T.length) p j)) (window T) =
      some ((window T).map (mapRow (redirect p j))) :=
    optMap_eq_map (fun r hr => node_row hj (window_bounds v r hr))
  have out := copied_block (pre:=front) (blk:=window T) (mid:=D)
    (t:=(nodeHeader (5+T.length) p j).1) (l:=3)
    (by change 5≤6;decide) rfl
    (by simp only [window,List.length_append,List.length_singleton];
        change 1+T.length=5+T.length-4; omega)
    (by change 3+(window T).length+D.length≠1;omega) cp
  simpa only [window_split,nodeHeader] using out

theorem root_case {T : Pat} (v : Valid (stem4++T)) (D : Pat) {j : ℕ}
    (hj : 4≤j) : Raw.case (stem4++T++D++[rootHeader (5+T.length) j])=.M := by
  have len : 2≤(stem4++T++D).length := by
    simp only [List.length_append]
    change 2≤4+T.length+D.length
    omega
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton] at len ⊢;omega),
    root_copied v D hj,if_neg (by simp),kind_concat (by omega)]
  simp [rootHeader]

theorem node_case {T : Pat} (v : Valid (stem4++T)) (D : Pat) (p : ℕ) {j : ℕ}
    (hj : 4≤j) : Raw.case (stem4++T++D++[nodeHeader (5+T.length) p j])=.M := by
  have len : 2≤(stem4++T++D).length := by
    simp only [List.length_append]
    change 2≤4+T.length+D.length
    omega
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton] at len ⊢;omega),
    node_copied v D p hj,if_neg (by simp),kind_concat (by omega)]
  simp [nodeHeader]

theorem root_shift {j : ℕ} (hj : 5≤j) (d : ℕ) :
    mapRow (sh 5 d) (ParamChildBlock.header 0 j) = rootHeader (5+d) (j+d) := by
  simp [mapRow,ParamChildBlock.header,rooted,rootHeader,sh,
    show ¬j<5 by omega,show ¬j+1<5 by omega]
  omega

theorem node_shift {p j : ℕ} (hp : 5≤p) (hj : 5≤j) (d : ℕ) :
    mapRow (sh 5 d) (ParamChildBlock.header p j) = nodeHeader (5+d) (p+d) (j+d) := by
  simp [mapRow,ParamChildBlock.header,nodeHeader,sh,show p≠0 by omega,
    show ¬p<5 by omega,show ¬j<5 by omega,show ¬j+1<5 by omega]
  omega

/-- The root in the next shifted copy replays all n preceding copies. -/
theorem root_copies {B : Pat} (v : Valid (stem4++B)) (st : Stable (stem4++B))
    (n : ℕ) (D : Pat) {j : ℕ} (hj : 5≤j) :
    let T := copies 5 B n
    let d := B.length*n
    copied (stem4++T++D++[mapRow (sh 5 d) (ParamChildBlock.header 0 j)]) =
      some (stem4++T++D++(window T).map (mapRow (redirect (5+d) (j+d)))) := by
  intro T d
  have vT : Valid (stem4++T) := by
    exact (RawReactivationGrowth.repeated_state (List.prefix_append base _)
      v st n).1
  rw [root_shift hj d]
  have len : T.length=d := copies_len 5 B n
  simpa only [len] using root_copied vT D (j:=j+d) (by omega)

theorem node_copies {B : Pat} (v : Valid (stem4++B)) (st : Stable (stem4++B))
    (n : ℕ) (D : Pat) {p j : ℕ} (hp : 5≤p) (hj : 5≤j) :
    let T := copies 5 B n
    let d := B.length*n
    copied (stem4++T++D++[mapRow (sh 5 d) (ParamChildBlock.header p j)]) =
      some (stem4++T++D++(window T).map (mapRow (redirect (p+d) (j+d)))) := by
  intro T d
  have vT : Valid (stem4++T) := by
    exact (RawReactivationGrowth.repeated_state (List.prefix_append base _)
      v st n).1
  rw [node_shift hp hj d]
  have len : T.length=d := copies_len 5 B n
  simpa only [len] using node_copied vT D (p+d) (j:=j+d) (by omega)

/-- Actual child bodies use only names at least 3. This excludes a copied
    suitable row whose completion would have to inspect the old row 3. -/
def HighTail (T : Pat) : Prop := ∀ r ∈ T, High r.1

theorem redirect_strict {p j : ℕ} (hp : 3≤p) (pj : p<j) :
    StrictMono (redirect p j) := by
  intro x y xy
  unfold redirect sub
  split_ifs <;> omega

theorem predecessor_redirect {T P D : Pat} (old : Valid (stem4++T))
    (large : 3≤P.length) (p : ℕ) {x : ℕ} (lo : 4≤x)
    (bound : x≤(stem4++T).length) :
    let f := redirect p (P.length+1)
    predecessor ((P++(window T).map (mapRow f))++D) (f x) =
      f (predecessor (stem4++T) x) := by
  intro f
  have source : Valid (front++window T) := (window_split T).symm ▸ old
  have oldIdx : x-1<(front++window T).length := by
    rw [window_split];omega
  have row := source.rows (x-1) oldIdx
  have eq : f x=x+(P.length+1-4) := by
    simp [f,redirect,sub,show ¬x<3 by omega,show x≠3 by omega]
  have src : front.length≤x-1 := by change 3≤x-1;omega
  have dst : P.length≤f x-1 := by omega
  have z : f x-1-P.length=x-1-front.length := by change _=x-1-3;omega
  have idx : f x-1<(P++(window T).map (mapRow f)).length := by
    rw [←window_split] at bound
    simp only [List.length_append,List.length_map] at bound ⊢
    change x≤3+(window T).length at bound
    omega
  have len := row.nontrivial
  rw [List.getElem_append_right src] at len
  rw [←window_split]
  unfold predecessor
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append] at idx ⊢;omega),
    List.getD_eq_getElem _ _ oldIdx,List.getElem_append_left idx,
    List.getElem_append_right dst,List.getElem_append_right src,List.getElem_map]
  have bs : x-1-front.length<(window T).length := by
    simp only [List.length_append] at oldIdx;omega
  have bd : f x-1-P.length<(window T).length := by omega
  have pick : (window T)[f x-1-P.length]=(window T)[x-1-front.length] := by congr 1
  change fromEnd (((window T)[f x-1-P.length]).1.map f) 3 =
    f (fromEnd ((window T)[x-1-front.length]).1 3)
  rw [pick,fromEnd_map f _ (by decide) len]

/-- Completion is transported on the whole copied source. The moving
    third name is safe because no suitable source row looks below row 4. -/
theorem redirected_stable {T P : Pat} (old : Valid (stem4++T))
    (st : Stable (stem4++T)) (high : HighTail T) (dest : Stable P)
    {p : ℕ} (hp : 3≤p) (pj : p<P.length+1) :
    Stable (P++(window T).map (mapRow (redirect p (P.length+1)))) := by
  let f := redirect p (P.length+1)
  have nf : StrictMono f := redirect_strict hp pj
  intro D r mem suit
  change Triv ((P++(window T).map (mapRow f))++D) r
  rcases List.mem_append.mp mem with past | fresh
  · simpa only [List.append_assoc] using dest ((window T).map (mapRow f)++D) r past suit
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp fresh
    have ss : suitable s.1=true := by simpa only [mapRow,suitable,List.length_map] using suit
    have inT : s∈T := by
      rcases List.mem_append.mp hs with h | h
      · obtain rfl := List.mem_singleton.mp h
        simp [nodeRow,suitable] at ss
      · exact h
    obtain ⟨k,kb,same⟩ := List.getElem_of_mem hs
    have source : Valid (front++window T) := (window_split T).symm ▸ old
    have idx : front.length+k<(front++window T).length := by simp only [List.length_append];omega
    have natRow := source.rows (front.length+k) idx
    rw [List.getElem_append_right (Nat.le_add_right ..)] at natRow
    have pick : (window T)[front.length+k-front.length]=(window T)[k] := by congr 1;omega
    rw [pick,same] at natRow
    obtain ⟨lt,hi,_,_⟩ := gap_bounds natRow ss
    obtain ⟨sz,l2⟩ := suitable_size natRow ss
    have bound : gapHi s≤(stem4++T).length := by
      rw [←window_split,List.length_append];omega
    have low : 3≤gapLo s := by
      unfold gapLo
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact high s inT _ (List.getElem_mem _)
    have stop := (triv_iff_predecessor old lt bound).mp (by
      simpa only [List.append_nil] using st [] s (List.mem_append_right _ inT) ss)
    have a : gapLo (mapRow f s)=f (gapLo s) := map_getD f s.1 (i:=s.2-1) (by omega)
    have b : gapHi (mapRow f s)=f (gapHi s) := map_getD f s.1 (i:=s.2) (by omega)
    apply triv_of_predecessor
    · rw [a,b];exact nf lt
    · rw [a,b,predecessor_redirect old (by omega) p (by omega) bound]
      exact nf.monotone stop

theorem body_high (i : Roots) : HighTail (ParamChildBlock.body i) := by
  intro r mem
  rw [ParamChildBlock.body,List.mem_append] at mem
  rcases mem with h | h
  · obtain rfl := List.mem_singleton.mp h
    simp [High,stub]
  · rcases List.mem_append.mp h with h | h
    · simp [pairs,BOGainLimit.pair] at h
      rcases h with rfl | rfl <;> simp [High,rooted]
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      unfold ParamChildBlock.renameBase
      split <;> omega

theorem copies_high {B : Pat} (high : HighTail B) (n : ℕ) : HighTail (copies 5 B n) := by
  induction n with
  | zero => intro r mem;contradiction
  | succ n ih =>
    intro r mem
    rcases List.mem_append.mp mem with h | h
    · exact ih r h
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have low := high s hs a ha
      unfold sh
      split <;> omega

/-- For actual high tails the complete M output equals the whole copied
    window. The current destination may include further siblings. -/
theorem root_M_exact {T D : Pat} (old : Valid (stem4++T))
    (st : Stable (stem4++T)) (high : HighTail T) (dest : Stable (stem4++T++D))
    (pos : 0<D.length) :
    let j := (stem4++T++D).length+1
    M (stem4++T++D++[rootHeader (5+T.length) j]) =
      some (stem4++T++D++(window T).map (mapRow (redirect (5+T.length) j))) := by
  intro j
  have len : (stem4++T++D).length=4+T.length+D.length := by
    simp only [List.length_append];rfl
  have cp := root_copied old D (j:=j) (by dsimp [j];omega)
  exact M_of_triv cp (by
    simpa only [List.append_nil] using
      redirected_stable old st high dest (by omega : 3≤5+T.length)
        (by omega : 5+T.length<(stem4++T++D).length+1) [])

theorem node_M_exact {T D : Pat} (old : Valid (stem4++T))
    (st : Stable (stem4++T)) (high : HighTail T) (dest : Stable (stem4++T++D))
    {p : ℕ} (hp : 3≤p) (pj : p<(stem4++T++D).length+1) :
    let j := (stem4++T++D).length+1
    M (stem4++T++D++[nodeHeader (5+T.length) p j]) =
      some (stem4++T++D++(window T).map (mapRow (redirect p j))) := by
  intro j
  have len : (stem4++T++D).length=4+T.length+D.length := by
    simp only [List.length_append];rfl
  have cp := node_copied old D p (j:=j) (by dsimp [j];omega)
  exact M_of_triv cp (by
    simpa only [List.append_nil] using redirected_stable old st high dest hp pj [])

/-- One whole next copy, followed by its relocated root header. Every
    preceding copy is replayed; none is erased by the completion pass. -/
theorem replay_root {B : Pat} (v : Valid (stem4++B)) (st : Stable (stem4++B))
    (high : HighTail B) (pos : 0<B.length) (n : ℕ) :
    let T := copies 5 B n
    let P := stem4++copies 5 B (n+1)
    let a := 5+B.length*n
    let j := P.length+1
    M (P++[rootHeader a j]) =
      some (P++[nodeRow a j]++T.map (mapRow (redirect a j))) := by
  intro T P a j
  let D := B.map (mapRow (sh 5 (B.length*n)))
  have split : P=stem4++T++D := by
    simp only [P,T,D,RawTransientClosure.copies,List.append_assoc]
  have old := RawReactivationGrowth.repeated_state (H:=stem4)
    (List.prefix_append base _) v st n
  have next := RawReactivationGrowth.repeated_state (H:=stem4)
    (List.prefix_append base _) v st (n+1)
  have oldV : Valid (stem4++T) := old.1
  have oldS : Stable (stem4++T) := old.2
  have dest : Stable (stem4++T++D) := split ▸ next.2
  have dpos : 0<D.length := by simpa only [D,List.length_map] using pos
  have out := root_M_exact oldV oldS (copies_high high n) dest dpos
  have len : T.length=B.length*n := copies_len 5 B n
  have ja : 4≤j := by
    simp only [j,P,List.length_append]
    change 4≤4+(copies 5 B (n+1)).length+1
    omega
  change M (P++[rootHeader a j])=some (P++[nodeRow a j]++T.map (mapRow (redirect a j)))
  change M (stem4++T++D++[rootHeader (5+T.length) ((stem4++T++D).length+1)])=_ at out
  rw [←split,len] at out
  change M (P++[rootHeader a j])=some (P++(window T).map (mapRow (redirect a j))) at out
  rw [window_head (by dsimp [a];omega : a≠0) ja T,←List.append_assoc] at out
  exact out

theorem body_replay_root (i : Roots) (v : Valid (ParamChildBlock.read i)) (n : ℕ) :
    let B := ParamChildBlock.body i
    let T := copies 5 B n
    let P := stem4++copies 5 B (n+1)
    let a := 5+B.length*n
    let j := P.length+1
    M (P++[rootHeader a j]) =
      some (P++[nodeRow a j]++T.map (mapRow (redirect a j))) := by
  have st := ParamChildBlock.read_stable i v
  rw [ParamChildBlock.body_eq] at v st
  exact replay_root v st (body_high i) (by simp [ParamChildBlock.body]) n

theorem body_length (i : Roots) : (ParamChildBlock.body i).length=3+i.word.size := by
  simp only [ParamChildBlock.body,List.length_append,List.length_singleton,
    ParamChildBlock.relabel,List.length_map,ParamChildBlock.suffix,Word.len]
  change 1+(2+i.word.size)=3+i.word.size
  omega

theorem body_node (i : Roots) :
    ParamChildBlock.body (.node i .nil) =
      ParamChildBlock.body i ++ [ParamChildBlock.header 0 (8+i.word.size)] := by
  have eq : ParamChildBlock.suffix (.node i .nil) =
      ParamChildBlock.suffix i ++ [nodeRow 0 (8+i.word.size)] := rfl
  simp only [ParamChildBlock.body,eq,ParamChildBlock.relabel,List.map_append,List.map_singleton,
    ParamChildBlock.relabel_node (.inl rfl) (by omega : 8≤8+i.word.size),List.append_assoc]

theorem node_body_split (i : Roots) (n : ℕ) :
    let B := ParamChildBlock.body (.node i .nil)
    let T := copies 5 B n
    let d := B.length*n
    let P := stem4++T++(ParamChildBlock.body i).map (mapRow (sh 5 d))
    let a := 5+d
    let j := P.length+1
    stem4++copies 5 B (n+1)=P++[rootHeader a j] := by
  intro B T d P a j
  have len : T.length=d := copies_len 5 B n
  have js : j=8+i.word.size+d := by
    simp only [j,P,List.length_append,List.length_map,body_length]
    change 4+T.length+(3+i.word.size)+1=8+i.word.size+d
    omega
  rw [RawTransientClosure.copies]
  change stem4++(T++B.map (mapRow (sh 5 d)))=_
  rw [show B=ParamChildBlock.body i++[ParamChildBlock.header 0 (8+i.word.size)] from body_node i,
    List.map_append,List.map_singleton,root_shift (by omega : 5≤8+i.word.size)]
  simp only [P,a,js,List.append_assoc]

theorem node_body_case (i : Roots) (v : Valid (ParamChildBlock.read (.node i .nil))) (n : ℕ) :
    Raw.case (stem4++copies 5 (ParamChildBlock.body (.node i .nil)) (n+1))=.M := by
  have st := ParamChildBlock.read_stable (.node i .nil) v
  rw [ParamChildBlock.body_eq] at v st
  let B := ParamChildBlock.body (.node i .nil)
  let T := copies 5 B n
  let d := B.length*n
  let D := (ParamChildBlock.body i).map (mapRow (sh 5 d))
  have oldV : Valid (stem4++T) :=
    (RawReactivationGrowth.repeated_state (H:=stem4) (List.prefix_append base _) v st n).1
  have len : T.length=d := copies_len 5 B n
  rw [node_body_split]
  change Raw.case (stem4++T++D++[rootHeader (5+d) ((stem4++T++D).length+1)])=.M
  rw [←len]
  apply root_case oldV D
  simp only [List.length_append]
  change 4≤4+T.length+D.length+1
  omega

/-- Here the shifted header is the actual last row of the last body,
    rather than a separately appended request. These are the bodies
    repeated by `ParamChildBlock.leaf_expansion` at a successor root. -/
theorem node_body_M (i : Roots) (v : Valid (ParamChildBlock.read (.node i .nil))) (n : ℕ) :
    let B := ParamChildBlock.body (.node i .nil)
    let T := copies 5 B n
    let d := B.length*n
    let P := stem4++T++(ParamChildBlock.body i).map (mapRow (sh 5 d))
    let a := 5+d
    let j := P.length+1
    M (stem4++copies 5 B (n+1)) =
      some (P++[nodeRow a j]++T.map (mapRow (redirect a j))) := by
  intro B T d P a j
  have st := ParamChildBlock.read_stable (.node i .nil) v
  rw [ParamChildBlock.body_eq] at v st
  have before := RawReactivationGrowth.repeated_state (H:=stem4)
    (List.prefix_append base _) v st n
  have whole := RawReactivationGrowth.repeated_state (H:=stem4)
    (List.prefix_append base _) v st (n+1)
  have oldV : Valid (stem4++T) := before.1
  have oldS : Stable (stem4++T) := before.2
  have len : T.length=d := copies_len 5 B n
  have js : j=8+i.word.size+d := by
    simp only [j,P,List.length_append,List.length_map,body_length]
    change 4+T.length+(3+i.word.size)+1=8+i.word.size+d
    omega
  have split : stem4++copies 5 B (n+1)=P++[rootHeader a j] := node_body_split i n
  have dest : Stable P := stable_prefix whole.1 whole.2 (by
    change P <+: stem4++copies 5 B (n+1)
    rw [split];exact List.prefix_append ..)
  have out := root_M_exact oldV oldS (copies_high (body_high (.node i .nil)) n) dest
    (D:=(ParamChildBlock.body i).map (mapRow (sh 5 d)))
    (by simp only [List.length_map,body_length];omega)
  rw [len] at out
  change M (P++[rootHeader a j])=some (P++(window T).map (mapRow (redirect a j))) at out
  rw [←split,window_head (by dsimp [a];omega : a≠0) (by rw [js];omega : 4≤j) T,
    ←List.append_assoc] at out
  exact out

/-- A genuine positive expansion, its transient classification, and the
    following complete M step, all retaining the full earlier sibling word. -/
theorem leaf_child_M (i : Roots) (v : Valid (ParamChildBlock.read (.node i .nil))) (m : ℕ) :
    let B := ParamChildBlock.body (.node i .nil)
    let n := 2^(m+1)-1
    let T := copies 5 B n
    let d := B.length*n
    let P := stem4++T++(ParamChildBlock.body i).map (mapRow (sh 5 d))
    let a := 5+d
    let j := P.length+1
    let C := stem4++copies 5 B (n+1)
    E (BOReactivatedBridge.p5 B) (m+1)=some C ∧ Raw.case C=.M ∧
      M C=some (P++[nodeRow a j]++T.map (mapRow (redirect a j))) := by
  intro B n T d P a j C
  have eq : n+1=2^(m+1) := by
    have pos := Nat.two_pow_pos (m+1)
    dsimp [n]
    omega
  refine ⟨?_,node_body_case i v n,node_body_M i v n⟩
  simpa only [C,eq] using ParamChildBlock.leaf_expansion (.node i .nil) v (m+1)

/-- The completion pass remains explicit for arbitrary tails. -/
def finish (Q : Pat) : Pat :=
  ((List.range Q.length).reverse.filter (fun k => suitable (Q.getD k ([],0)).1)).foldl
    (fun X k => fullcomp X (k+1)) Q

theorem M_of_copied {P Q : Pat} (copy : copied P=some Q) : M P=some (finish Q) := by
  simp only [M,copy,Option.map_some,finish]

theorem root_M {T : Pat} (v : Valid (stem4++T)) (D : Pat) {j : ℕ} (hj : 4≤j) :
    M (stem4++T++D++[rootHeader (5+T.length) j]) =
      some (finish (stem4++T++D++(window T).map (mapRow (redirect (5+T.length) j)))) :=
  M_of_copied (root_copied v D hj)

theorem node_M {T : Pat} (v : Valid (stem4++T)) (D : Pat) (p : ℕ) {j : ℕ} (hj : 4≤j) :
    M (stem4++T++D++[nodeHeader (5+T.length) p j]) =
      some (finish (stem4++T++D++(window T).map (mapRow (redirect p j)))) :=
  M_of_copied (node_copied v D p hj)

#print axioms root_copies
#print axioms node_copies
#print axioms predecessor_redirect
#print axioms redirected_stable
#print axioms root_M_exact
#print axioms node_M_exact
#print axioms body_replay_root
#print axioms node_body_M
#print axioms leaf_child_M
#print axioms root_M
#print axioms node_M
end LogicUnity.CrossRepo.ParamChildBlockCopies
