import LogicUnity.Lanes.AstraA7.Stages

namespace LogicUnity.Lanes.AstraA7.Return
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy Band Packets Stages
open LogicUnity.Lanes.AstraA6 (moves_rank_iff)


/- At k=j+2 the wide cap copies a j-packet followed by one pair.
The two lists below are the names before the cut and their images. -/
def image (y z j : ℕ) : Row := y :: List.range' z (j+1)
def bridge (L : Row) (p x y z j : ℕ) : R :=
  ((L++[p]) ++ [x] ++ (image y z j ++ [z+j+1]) ++ [z+(j+2),z+(j+2)+1],j+4)

private theorem action {L : Row} {p x y z j : ℕ} (ll : L.length=j+2)
    (h : Increasing (bridge L p x y z j).1)
    (head : (bridge L p x y z j).1.headD 0=0)
    (xy : x+(j+2)=y) :
    let t := bridge L p x y z j
    let n := z+(j+2)
    cutLo t=x ∧ cutHi t=y ∧
      optMap (remap t) (block L p x j 1)=some (block (image y z j) (z+j+1) n j 1) := by
  intro t n
  let U := L++[p]
  let V := image y z j ++ [z+j+1]
  have ul : U.length=j+3 := by simp [U,ll]
  have vl : V.length=j+3 := by simp [V,image]
  have te : t.1=U++[x]++V++[n,n+1] := rfl
  have tl : t.1.length=j+3+1+(j+3)+2 := by rw [te]; simp [ul,vl]; omega
  have lo : fromEnd t.1 (j+4+2)=x := by
    rw [fromEnd,tl,te,show j+3+1+(j+3)+2-(j+4+2)=U.length by omega]
    simp [List.getD_eq_getElem?_getD]
  have hi : fromEnd t.1 (j+4+1)=y := by
    rw [fromEnd,tl,te,show j+3+1+(j+3)+2-(j+4+1)=(U++[x]).length by simp [ul]]
    rw [List.append_assoc,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have own : fromEnd t.1 2=n := by
    rw [fromEnd,tl,te,show j+3+1+(j+3)+2-2=(U++[x]++V).length by simp [ul,vl]; omega]
    simp [List.getD_eq_getElem?_getD]
  refine ⟨lo,hi,?_⟩
  let f (v : ℕ) := if v<x then V.getD (U.idxOf v) 0 else n+(v-x)
  change Increasing t.1 at h
  change t.1.headD 0=0 at head
  rw [te,List.append_assoc,List.append_assoc] at h
  obtain ⟨inc,_,rel⟩ := List.pairwise_append.mp h
  have lt (u : ℕ) (hu : u∈U) : u<x := rel u hu x (by simp)
  have uv : U.map f=V := by
    apply List.ext_getElem (by simp [ul,vl])
    intro i hi hv
    rw [List.getElem_map]
    have fit : i<U.length := by simpa using hi
    simp only [f,if_pos (lt _ (List.getElem_mem fit)),inc.nodup.idxOf_getElem i fit,
      List.getD_eq_getElem _ _ hv]
  have il : (image y z j).length=j+2 := by simp [image]
  have both : L.map f ++ [f p]=image y z j ++ [z+j+1] := by simpa [U,V] using uv
  have fl := List.append_inj_left both (by simp [ll,il])
  have fp : f p=z+j+1 := List.singleton_inj.mp (List.append_inj_right both (by simp [ll,il]))
  have up (m : ℕ) : f (x+m)=n+m := by simp [f]
  have seg (m : ℕ) : (List.range' x m).map f=List.range' n m := by
    simp [List.range'_eq_map_range,List.map_map,Function.comp_def,up]
  have e : (block L p x j 1).map (mapRow f)=block (image y z j) (z+j+1) n j 1 := by
    have e₁ : (evens L p x j).map (mapRow f)=evens (image y z j) (z+j+1) n j := by
      unfold evens
      rw [List.map_map]
      apply List.map_congr_left
      intro m _
      simp only [Function.comp_apply,face,mapRow,List.map_append,List.map_take,fl,
        List.map_cons,List.map_nil,fp,seg]
    rw [block,block,List.map_append,e₁,List.map_cons]
    simp only [cap,mapRow,List.map_append,fl,List.map_cons,List.map_nil,fp,seg,show ∀ b c i, pairs b c i 1=[pair b c i] from fun _ _ _=>rfl,
      pair,Nat.add_assoc,up,show f x=n by simpa using up 0]
  rw [←e]
  apply optMap_eq_map
  intro r hr
  have bound (u : ℕ) (hu : u∈r.1) : u∈U ∨ x≤u ∧ u≤y := by
    simp only [block,evens,pairs,List.mem_append,List.mem_map,List.mem_cons,
      List.mem_range,List.mem_range'] at hr
    rcases hr with ⟨m,hm,rfl⟩|rfl|⟨v,hv,rfl⟩
    · simp only [face,List.mem_append,List.mem_singleton,List.mem_range'] at hu
      rcases hu with (hu|hu)|hu
      · exact .inl (List.mem_append_left _ (List.mem_of_mem_take hu))
      · simp [U,hu]
      · right; omega
    · simp only [cap,List.mem_append,List.mem_range'] at hu
      exact hu.imp (fun h=>List.mem_append.mpr h) (by rintro ⟨i,hi,e⟩; omega)
    · simp [pair] at hu
      rcases hu with rfl|h'
      · simp [U]
      right; omega
  have xp := lt p (by simp [U])
  change (ap r.1 t.1 (j+4)).map _=_
  rw [ap,if_neg (by rw [lo]; omega)]
  rw [optMap_eq_map (g:=f) (by
    intro u hu
    unfold apEntry
    rw [lo,hi,own,head,if_neg (by omega : ¬u<0)]
    rcases bound u hu with a|a
    · have ux := lt u a
      rw [if_neg (by omega),if_pos ux,if_pos (by rw [te]; simp [a]),show f u=V.getD (U.idxOf u) 0 from if_pos ux]
      rw [te,List.append_assoc,List.append_assoc,List.idxOf_append_of_mem a,
        ←List.append_assoc U [x],List.getD_append_right _ _ _ _ (by simp [ul])]
      rw [show U.idxOf u+(j+4)-(U++[x]).length=U.idxOf u by simp [ul]]
      rw [List.getD_append _ _ _ _ (by have := List.idxOf_lt_length_iff.mpr a; omega)]
    · simp only [if_neg (by omega : ¬y<u),if_neg (by omega : ¬u<x),f]
      congr 1; omega)]
  rfl

def landing (y z j : ℕ) := block (image y z j) (z+j+1) (z+(j+2)) j 1
def returnBlock (y z j : ℕ) :=
  block (image y z j ++ [z+j+1]) (z+(j+2)) (z+(j+2)+(j+1)) (j+1) 0

private theorem jump {L : Row} {p x y z j : ℕ} {H D : Pat}
    (ll : L.length=j+2) (hx : H.length+1=x)
    (head : (bridge L p x y z j).1.headD 0=0)
    (xy : x+(j+2)=y) (yz : y+(j+2)=z)
    (nZ : (H++block L p x j 1++D).length+1=z+(j+2))
    (v : Valid (H++block L p x j 1++D++[bridge L p x y z j]))
    (st : Stable (H++block L p x j 1++D)) :
    let Z := H++block L p x j 1++D
    let t := bridge L p x y z j
    case (Z++[t])=.M ∧ M (Z++[t])=some (Z++landing y z j) ∧
    case (Z++landing y z j)=.M ∧
    M (Z++landing y z j)=some (Z++block (image y z j) (z+j+1) (z+(j+2)) j 0 ++
      returnBlock y z j) := by
  intro Z t
  have zn : Z.length+1=z+(j+2) := nZ
  obtain ⟨a,b,m⟩ := action ll (rowAt_last v).increasing head xy
  change cutLo t=x at a
  change cutHi t=y at b
  have tl : t.1.length=2*(j+4)+1 := by simp [t,bridge,image,ll]; omega
  have cp : copied (Z++[t])=some (Z++landing y z j) :=
    copied_block (pre:=H) (blk:=block L p x j 1) (mid:=D) (t:=t.1) (l:=t.2)
      (by change j+4+2≤t.1.length; omega) (hx.trans a.symm)
      (by change _=cutHi t-cutLo t; rw [a,b,Stages.size]; omega)
      (by simp only [List.length_append] at nZ; omega) m
  have ca : case (Z++[t])=.M := by
    rw [case,if_neg (by simp only [List.length_append,List.length_singleton]; omega),
      cp,if_neg (by simp)]
    change kind (Z++[(t.1,t.2)])=_
    rw [kind_concat (by omega),if_neg (by omega),if_neg (by omega)]
  have il : (image y z j).length=j+2 := by simp [image]
  have ma : M (Z++[t])=some (Z++landing y z j) := by
    apply M_of_triv cp
    intro r hr su
    rcases List.mem_append.mp hr with old|new
    · exact st _ _ old su
    rcases List.mem_append.mp new with early|late
    · rw [inert_even il _ _ _ early] at su; contradiction
    rcases List.mem_cons.mp late with rfl|last
    · obtain ⟨gl,gh⟩ := gap il (z+j+1) (z+(j+2))
      have low : (image y z j).getD (j+1) 0=z+j := by
        rw [image,List.getD_cons_succ,List.getD_eq_getElem?_getD,
          List.getElem?_range' (by omega)]
        simp
      apply triv_of_predecessor
      · rw [gl,gh,low]; omega
      · rw [gl,gh,low]
        exact Nat.le_of_lt_succ (predecessor_lt (copied_valid v cp)
          (by omega) (by rw [List.length_append]; omega))
    · rw [inert_pair _ _ _ _ _ last] at su; contradiction
  have va := M_valid v ma
  have sa := RawStableSweep.M_stabilizes v ma
  have short := RawStableFrontier.stable_prefix va sa
    (P:=Z++block (image y z j) (z+j+1) (z+(j+2)) j 0)
    (by rw [landing,splitLast,←List.append_assoc]; exact List.prefix_append ..)
  have lower' : ∀ u∈image y z j,u<z+j+1 := by
    intro u hu
    simp only [image,List.mem_cons,List.mem_range'] at hu
    omega
  exact ⟨ca,ma,grow zn il lower' (by omega) (by omega) va short⟩

private theorem head_zero (k j : ℕ) : ∃ D, left k j=0::D := by
  induction j with
  | zero => exact ⟨[1],rfl⟩
  | succ j ih =>
    obtain ⟨D,e⟩ := ih
    exact ⟨D++[prev k j],by rw [left,e]; rfl⟩

private theorem wide_eq (j : ℕ) :
    let k := j+2
    wide k=bridge (left k j) (prev k j) (a k j) (a k (j+1)) (a k k) j := by
  intro k
  change cap (left k (j+2)) (prev k (j+2)) (a k k) (j+2)=_
  rw [left,left,prev,prev,cap,bridge,image]
  rw [List.range'_1_concat,List.range'_1_concat,List.range'_1_concat]
  simp [List.append_assoc,Nat.add_assoc]

def after (j : ℕ) :=
  let k := j+2
  let y := a k (j+1)
  let z := a k k
  below k ++ block (image y z j) (z+j+1) (z+(j+2)) j 0 ++ returnBlock y z j

theorem two_more (j : ℕ) :
    let k := j+2
    let y := a k (j+1)
    let z := a k k
    M (below k++[wide k])=some (below k++landing y z j) ∧
    moves (k+2) (startTape k)=some (after j) ∧
    ∀ α, HasRankRaw (startTape k) α ↔ HasRankRaw (after j) α := by
  intro k y z
  let x := a k j
  let H := history k j
  let L := left k j
  let p := prev k j
  let D := block (left k (j+1)) x y (j+1) 0 ++ evens (left k k) y z k
  have xy : x+(j+2)=y := (a_succ k j).symm
  have yz : y+(j+2)=z := (a_succ k (j+1)).symm
  have be : below k=H++block L p x j 1++D := by
    change history k (j+2) ++ _=_
    rw [history,history,show k-(j+1+1)=0 by omega,show k-(j+1)=1 by omega,
      List.append_assoc (history k j ++ _)]
    rfl
  have we : wide k=bridge L p x y z j := wide_eq j
  have hz : (below k).length+1=z+(j+2) := by
    have hl : (history k k).length+1=z := prior_len le_rfl
    simp only [below,List.length_append,evens,List.length_map,List.length_range]; omega
  have head : (bridge L p x y z j).1.headD 0=0 := by
    obtain ⟨D',e⟩ := head_zero k j
    unfold bridge L
    rw [e]
    rfl
  obtain ⟨_,v,s⟩ := stages k k le_rfl
  rw [show stage k k=below k++[wide k] by simp [stage,block,below,wide,pairs]] at v s
  have st := RawStableFrontier.stable_prefix v s (List.prefix_append ..)
  rw [be,we] at v
  rw [be] at st hz
  have hj := jump (left_len k j) (prior_len (by omega : j≤k)) head xy yz hz v st
  dsimp only at hj
  rw [←be,←we] at hj
  obtain ⟨c₁,m₁,c₂,m₂⟩ := hj
  have ms : moves 2 (below k++[wide k])=some (after j) := by
    rw [moves,if_pos c₁,m₁,Option.bind_some,moves,if_pos c₂,m₂]
    rfl
  have full := more_moves (terminal k).1 ms
  exact ⟨m₁,full,fun _=>moves_rank_iff full⟩
#print axioms two_more
end LogicUnity.Lanes.AstraA7.Return
