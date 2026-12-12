import LogicUnity.Lanes.AstraA7.Packets
import LogicUnity.Lanes.AstraA7.Moving
import LogicUnity.Lanes.AstraA6.OwnerWindowRank

namespace LogicUnity.Lanes.AstraA7.Stages
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets

def pair (b c n : ℕ) : R := ([b,c,n,n+1],1)
def pairs (b c i q : ℕ) : Pat := (List.range' i q).map (pair b c)
def face (L : Row) (b c m : ℕ) : R :=
  (L.take (m+3) ++ [b] ++ List.range' c (m+2),m+3)
def evens (L : Row) (b c j : ℕ) : Pat := (List.range j).map (face L b c)
def cap (L : Row) (b c j : ℕ) : R :=
  (L ++ [b] ++ List.range' c (j+2), j+2)
def block (L : Row) (b c j q : ℕ) : Pat :=
  evens L b c j ++ cap L b c j :: pairs b c (c+j+1) q

@[simp] theorem size (L : Row) (b c j q : ℕ) :
    (block L b c j q).length=j+1+q := by simp [block,evens,pairs]; omega

theorem splitLast (L : Row) (b c j q : ℕ) :
    block L b c j (q+1) = block L b c j q ++ [pair b c (c+(j+1+q))] := by
  simp [block,pairs,List.range'_1_concat,Nat.add_assoc]

private theorem copyMap {L : Row} {b c j q n : ℕ} (bc : b<c) (n' : c+(j+1+q)=n)
    (lo : ∀ x∈L,x<b) :
    (block L b c j q).map (mapRow (att b c (n-c)))=block L c n j q := by
  let f := att b c (n-c)
  have fb : f b=c := by simp [f,att,bc]
  have up (x : ℕ) (h : c≤x) : f x=x+(n-c) := by
    simp [f,att,show ¬ x<b by omega,show ¬ x<c by omega]
  have seg (m : ℕ) : (List.range' c m).map f=List.range' n m := by
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,up _ (by omega : c≤c+x)]
    omega
  have same (A : Row) (h : ∀ x∈A,x∈L) : A.map f=A := by
    conv_rhs => rw [←List.map_id (l:=A)]
    apply List.map_congr_left
    intro x hx
    exact if_pos (lo x (h x hx))
  have even : (evens L b c j).map (mapRow f)=evens L c n j := by
    unfold evens
    rw [List.map_map]
    apply List.map_congr_left
    intro m _
    simp [mapRow,face,same _ (fun _ h=>List.mem_of_mem_take h),fb,seg]
  have odd : mapRow f (cap L b c j)=cap L c n j := by
    simp [mapRow,cap,same L (fun _ h=>h),fb,seg]
  have more : (pairs b c (c+j+1) q).map (mapRow f)=pairs c n (n+j+1) q := by
    unfold pairs
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro m _
    simp only [Function.comp_apply,mapRow,pair,List.map_cons,List.map_nil,fb,
      up c le_rfl,up _ (by omega : c≤c+j+1+m), up _ (by omega : c≤c+j+1+m+1)]
    simp only [Prod.mk.injEq,List.cons.injEq]
    exact ⟨⟨trivial,by omega,by omega,by omega,trivial⟩,trivial⟩
  change (block L b c j q).map (mapRow f)=_
  simp only [block,List.map_append,List.map_cons,even,odd,more]

private theorem ordinary {H : Pat} {L : Row} {b c j q n : ℕ} (hc : H.length+1=c)
    (bc : b<c) (n' : c+(j+1+q)=n) (lo : ∀ x∈L,x<b) (c3 : 3≤c) :
    copied (H++block L b c j q++[pair b c n]) =
      some (H++block L b c j q++block L c n j q) := by
  let B := block L b c j q
  have ok : ∀ r∈B, ∀ x∈r.1,x≤n ∧ (x≤b ∨ c≤x) := by
    intro r hr x hx
    simp only [B,block,evens,pairs,List.mem_append,List.mem_map,List.mem_cons,
      List.mem_range,List.mem_range'] at hr
    rcases hr with ⟨m,hm,rfl⟩|rfl|⟨u,hu,rfl⟩
    · simp only [face,List.mem_append,List.mem_singleton,List.mem_range'] at hx
      rcases hx with (hx|hx)|hx
      · have := lo x (List.mem_of_mem_take hx); omega
      all_goals omega
    · simp only [cap,List.mem_append,List.mem_singleton,List.mem_range'] at hx
      rcases hx with (hx|hx)|hx
      · have := lo x hx; omega
      all_goals omega
    · simp [pair] at hx
      omega
  have mapok : optMap (fun r : R=>(ap r.1 [b,c,n,n+1] 1).map (fun s=>(s,r.2))) B=
      some (block L c n j q) := by
    rw [←copyMap bc n' lo]
    apply optMap_eq_map
    intro r hr
    rw [ap_pair (by omega),optMap_eq_map (g:=att b c (n-c))
      (fun x hx=>apEntry_pair_keep bc (by omega) (ok r hr x hx).1 (ok r hr x hx).2)]
    rfl
  simpa only [List.append_nil,pair] using copied_block (pre:=H) (blk:=B) (mid:=[])
    (t:=[b,c,n,n+1]) (l:=1) (by simp) hc
    (by change B.length=n-c; rw [show B.length=j+1+q from size ..]; omega)
    (by omega) mapok

theorem inert_even {L : Row} {j : ℕ} (len : L.length=j+2) (b c : ℕ) :
    inert (evens L b c j) := by
  intro r hr
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hm
  simp [face,suitable,len,Nat.min_eq_left (by omega : m+3≤j+2)]
  omega

theorem inert_pair (b c i q : ℕ) : inert (pairs b c i q) := by
  intro r hr
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hr
  simp [pair,suitable]

theorem awake {L : Row} {j : ℕ} (len : L.length=j+2) (b c : ℕ) :
    suitable (cap L b c j).1=true := by
  simp [cap,suitable,len]
  omega

theorem gap {L : Row} {j : ℕ} (len : L.length=j+2) (b c : ℕ) :
    gapLo (cap L b c j)=L.getD (j+1) 0 ∧ gapHi (cap L b c j)=b := by
  simp only [cap,gapLo,gapHi,List.append_assoc]
  rw [List.getD_append _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),len]
  simp

private theorem first {H : Pat} {L : Row} {b c j q : ℕ} (hc : H.length+1=c) :
    predecessor (H++block L b c j q) c=b := by
  unfold predecessor
  rw [show c-1=H.length by omega,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  cases j with
  | zero =>
    change fromEnd (L ++ [b] ++ [c,c+1]) 3 = b
    simp [fromEnd,List.append_assoc,List.getD_eq_getElem?_getD]
  | succ j =>
    simp only [block,evens,List.range_succ_eq_map,List.map_cons,List.cons_append]
    change fromEnd (L.take 3 ++ [b] ++ [c,c+1]) 3 = b
    simp [fromEnd,List.append_assoc,List.getD_eq_getElem?_getD]

private theorem work {H : Pat} {L : Row} {b c j q : ℕ} (hc : H.length+1=c)
    (len : L.length=j+2) (bc : b<c) (c3 : 3≤c)
    (v : Valid (H++block L b c j q)) (st : Stable (H++block L b c j q)) (n : ℕ) :
    let Z := H++block L b c j q
    plan Z (pair b c n) (Z.length+(evens L c n j).length) (cap L c n j)=[b] := by
  intro Z
  let u := cap L b c j
  let l := L.getD (j+1) 0
  have mem : u∈Z := by simp [Z,u,block]
  have fit : b≤Z.length := by simp only [Z,List.length_append,size]; omega
  have su := awake len b c
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
  have atU := v.rows i hi
  rw [eq] at atU
  have lt := (gap_bounds atU su).1
  have tr : Triv Z u := by simpa using st [] u mem su
  have stop := (triv_iff_predecessor v lt (by rw [(gap len b c).2]; exact fit)).mp tr
  change gapLo (cap L b c j)<gapHi (cap L b c j) at lt
  rw [(gap len b c).1,(gap len b c).2] at lt stop
  change l<b at lt
  change predecessor Z b≤l at stop
  have atJ : Z.getD (c-1+j) ([],0)=cap L b c j := by
    have sz : (evens L b c j).length=j := by simp [evens]
    unfold Z block
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      show c-1+j-H.length-(evens L b c j).length=0 by omega]
    rfl
  have mv : moved (pair b c n) b := ⟨le_rfl,bc⟩
  have hiT : cutLo (pair b c n)=c := rfl
  simp only [plan,hiT,Nat.add_sub_cancel_left,show (evens L c n j).length=j by simp [evens],
    atJ,(gap len b c).2,if_pos mv,(gap len c n).1,(gap len c n).2]
  change inserted Z l c=[b]
  have pc : predecessor Z c=b := first hc
  rw [inserted,chain_head Z (by omega : l<c),pc,show c-1=c-3+1+1 by omega,chainXs,if_pos lt]
  change (b::chainXs Z l (c-3+1) (predecessor Z b)).dropLast=[b]
  rw [chainXs,if_neg (not_lt.mpr stop)]
  rfl

private theorem bump_pairs {c n : ℕ} (cn : c<n) (j q : ℕ) :
    (pairs c n (n+j+1) q).map (laterRow (n+j) 1) = pairs c n (n+(j+1)+1) q := by
  unfold pairs
  rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,laterRow,pair,List.map_cons,List.map_nil,bump,
    Prod.mk.injEq,List.cons.injEq]
  split_ifs <;> simp only [true_and,and_true] <;> omega

private theorem extend {L : Row} {j : ℕ} (len : L.length=j+2) (b c n : ℕ) :
    evens L c n j ++ faces (cap L c n j) (n+j) [b] =
      evens (L++[b]) c n (j+1) ++ [cap (L++[b]) c n (j+1)] := by
  have old : evens (L++[b]) c n j=evens L c n j := by
    unfold evens
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    unfold face
    rw [List.take_append_of_le_length (by omega)]
  have stepE : evens (L++[b]) c n (j+1)=evens L c n j ++ [face (L++[b]) c n j] := by
    rw [←old]
    simp [evens,List.range_succ]
  have core : completedCore (cap L c n j) [b]=L++[b]++[c]++List.range' n (j+1) := by
    simp only [completedCore,cap,List.append_assoc,←len,List.take_left,List.drop_left]
    rw [len,List.range'_1_concat,←List.append_assoc [c],List.dropLast_concat]
  have e : face (L++[b]) c n j =
      (completedCore (cap L c n j) [b]++[n+j+1], j+2+0+1) := by
    rw [core,face,List.take_of_length_le (by simp [len]),List.range'_1_concat]
    simp [List.append_assoc,Nat.add_assoc]
  have o : cap (L++[b]) c n (j+1) =
      (completedCore (cap L c n j) [b]++[n+j+1,n+j+1+1], j+2+1) := by
    rw [core,cap,List.range'_1_concat,List.range'_1_concat (n:=j+1)]
    simp [List.append_assoc,Nat.add_assoc]
  rw [stepE,e,o,List.append_assoc]
  rfl

/-- Redirect the upper anchor of an entire family of faces to its first
owner. Stability supplies the stopping test one predecessor further down. -/
theorem grow {H : Pat} {L : Row} {b c j q : ℕ} (hc : H.length+1=c)
    (len : L.length=j+2) (lo : ∀ x∈L,x<b) (bc : b<c) (c3 : 3≤c)
    (v : Valid (H++block L b c j (q+1))) (st : Stable (H++block L b c j q)) :
    let P := H++block L b c j (q+1)
    let Z := H++block L b c j q
    case P=.M ∧ M P=some (Z++block (L++[b]) c (c+(j+1+q)) (j+1) q) := by
  intro P Z
  let n := c+(j+1+q)
  have cn : c<n := by unfold n; omega
  have zn : Z.length+1=n := by simp only [Z,n,List.length_append,size]; omega
  have eq : P=Z++[pair b c n] := by rw [show P=H++_ from rfl,splitLast,←List.append_assoc]
  have v' : Valid (Z++[pair b c n]) := eq ▸ v
  have vz := v'.dropLast (by simp only [List.length_append,List.length_singleton]; omega)
  rw [List.dropLast_concat] at vz
  have cp : copied (Z++[pair b c n])=some (Z++block L c n j q) := ordinary hc bc rfl lo c3
  rw [eq]
  constructor
  · unfold case
    rw [if_neg (by simp only [List.length_append,List.length_singleton]; omega),cp,if_neg (by simp)]
    rw [pair,kind_concat (by omega)]
    simp
  have s := Packets.single v' st cp (inert_even len c n) (inert_pair _ _ _ _) (awake len c n)
  have p := work hc len bc c3 vz st n
  change plan Z _ _ _=[b] at p
  dsimp only at s
  rw [p,show Z.length+(evens L c n j).length+1=n+j by simp [evens]; omega,
    List.length_singleton,bump_pairs cn,List.append_assoc Z,extend len] at s
  simpa only [block,List.append_assoc,List.singleton_append,n] using s

#print axioms grow

open LogicUnity.Lanes.AstraA6 (moves_rank_iff)

theorem more_moves {m n : ℕ} {p q r : Pat}
    (h : moves m p=some q) (k : moves n q=some r) : moves (m+n) p=some r := by
  induction m generalizing p with
  | zero =>
    obtain rfl := Option.some.inj h
    simpa using k
  | succ m ih =>
    simp only [moves] at h
    split at h
    · next hc =>
      obtain ⟨x,E,T⟩ := Option.bind_eq_some_iff.mp h
      rw [Nat.succ_add,moves,if_pos hc,E,Option.bind_some]
      exact ih T
    · contradiction

def a (k j : ℕ) := 3+j*k
def prev (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => a k j
def left (k : ℕ) : ℕ → Row
  | 0 => [0,1]
  | j+1 => left k j ++ [prev k j]
def history (k : ℕ) : ℕ → Pat
  | 0 => base
  | j+1 => history k j ++ block (left k j) (prev k j) (a k j) j (k-(j+1))
def stage (k j : ℕ) :=
  history k j ++ block (left k j) (prev k j) (a k j) j (k-j)
def startTape (k : ℕ) : Pat := base ++ nodeRow 0 3 :: pairs 2 3 4 k

theorem a_succ (k j : ℕ) : a k (j+1)=a k j+k := by simp [a,Nat.add_mul,Nat.add_assoc]

@[simp] theorem left_len (k j : ℕ) : (left k j).length=j+2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [left,ih]

theorem prior_len {k j : ℕ} (h : j≤k) : (history k j).length+1=a k j := by
  induction j with
  | zero => simp [history,a,base]
  | succ j ih =>
    specialize ih (by omega)
    rw [history,List.length_append,size,a_succ]
    omega

theorem before {k j : ℕ} (h : j≤k) : prev k j<a k j := by
  cases j with
  | zero => simp [prev,a]
  | succ j => rw [prev,a_succ]; omega

theorem lower {k j : ℕ} (h : j≤k) : ∀ x∈left k j, x<prev k j := by
  induction j with
  | zero => simp [left,prev]
  | succ j ih =>
    have lt := before (k:=k) (j:=j) (by omega)
    simp only [left,prev,List.mem_append,List.mem_singleton]
    rintro x (hx|rfl)
    · exact (ih (by omega) _ hx).trans lt
    · exact lt

private theorem initial (k : ℕ) : Valid (startTape k) ∧ Stable (startTape k) := by
  induction k with
  | zero =>
    refine ⟨encode_valid (w:=[.root]) ?_,stable_of_local (by decide)⟩
    intro j h
    simp at h
    subst j
    trivial
  | succ k ih =>
    have e : startTape (k+1)=startTape k ++ [pair 2 3 (4+k)] := by
      simp [startTape,pairs,List.range'_1_concat]
    rw [e]
    constructor
    · apply valid_snoc ih.1
      rw [show (startTape k).length+1=4+k by simp [startTape,pairs,base]; omega]
      constructor <;> simp [pair,Increasing,List.pairwise_cons,fromEnd,StepAllowed]
      omega
    · intro D r hr su
      rcases List.mem_append.mp hr with hr|hr
      · rw [List.append_assoc]; exact ih.2 _ _ hr su
      simp only [List.mem_singleton] at hr
      simp [hr,pair,suitable] at su

theorem stage_step {k j : ℕ} (h : j<k) (v : Valid (stage k j)) (st : Stable (stage k j)) :
    case (stage k j)=.M ∧ M (stage k j)=some (stage k (j+1)) := by
  have d : k-j=k-(j+1)+1 := by omega
  unfold stage at *
  rw [d] at v st ⊢
  have short := RawStableFrontier.stable_prefix v st (P:=history k j ++
      block (left k j) (prev k j) (a k j) j (k-(j+1))) (by
        rw [splitLast,←List.append_assoc]; exact List.prefix_append ..)
  have e := grow (prior_len h.le) (left_len k j) (lower h.le) (before h.le)
    (by simp [a]) v short
  dsimp only at e
  rw [show j+1+(k-(j+1))=k by omega,←a_succ] at e
  exact e

theorem stages (k j : ℕ) (h : j≤k) :
    moves j (startTape k)=some (stage k j) ∧ Valid (stage k j) ∧ Stable (stage k j) := by
  induction j with
  | zero =>
    rw [show stage k 0=startTape k by simp [stage,history,block,evens,prev,left,cap,a,
      startTape,nodeRow,List.range'_succ]]
    exact ⟨rfl,initial k⟩
  | succ j ih =>
    obtain ⟨ms,v,st⟩ := ih (by omega)
    obtain ⟨ca,m⟩ := stage_step h v st
    exact ⟨more_moves (n:=1) ms (by simp [moves,ca,m]),M_valid v m,
      RawStableSweep.M_stabilizes v m⟩

def wide (k : ℕ) := cap (left k k) (prev k k) (a k k) k
def below (k : ℕ) := history k k ++ evens (left k k) (prev k k) (a k k) k

theorem terminal (k : ℕ) :
    moves k (startTape k)=some (below k++[wide k]) ∧
    (wide k).1.length=2*k+5 ∧ (wide k).2=k+2 ∧
    ∀ α, HasRankRaw (startTape k) α ↔ HasRankRaw (below k++[wide k]) α := by
  have m := (stages k k le_rfl).1
  rw [show stage k k=below k++[wide k] by simp [stage,block,below,wide,pairs]] at m
  exact ⟨m,by simp [wide,cap]; omega,rfl,fun _=>moves_rank_iff m⟩

#print axioms stage_step
#print axioms stages
#print axioms terminal
end LogicUnity.Lanes.AstraA7.Stages
