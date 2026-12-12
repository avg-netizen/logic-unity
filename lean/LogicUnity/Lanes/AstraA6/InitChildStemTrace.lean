import LogicUnity.Lanes.AstraA6.InitFirstChildren

/-! Seven uniform transient copies in each first fundamental child of
p_init, before the first nontrivial completion fold. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def initStemState (k : ℕ) (s : Row) (j : ℕ) : Pat :=
  firstInitPrefix++fixedStemRows [64,65,66,67,68,69] 4 70 k++[(s++[j,j+1],4)]

private theorem initPrefix_stable : Stable firstInitPrefix := stable_of_local (by decide)

private theorem initStem_even (k : ℕ) {r : Row × ℕ}
    (hr : r ∈ fixedStemRows [64,65,66,67,68,69] 4 70 k) : suitable r.1=false := by
  induction k with
  | zero=>simp [fixedStemRows] at hr
  | succ k ih=>
    rw [fixedStemRows] at hr
    rcases List.mem_append.mp hr with h|h
    · exact ih h
    · obtain rfl := List.mem_singleton.mp h
      simp [suitable]

theorem init_stem_prefix_stable (k : ℕ) :
    Stable (firstInitPrefix++fixedStemRows [64,65,66,67,68,69] 4 70 k) := by
  intro tail r hr hs
  rcases List.mem_append.mp hr with hr|hr
  · simpa only [List.append_assoc] using
      initPrefix_stable (fixedStemRows [64,65,66,67,68,69] 4 70 k++tail) r hr hs
  · rw [initStem_even k hr] at hs
    contradiction

private theorem init_hop (k : ℕ) {s t row : Row} {idx j : ℕ}
    (sl : s.length=6) (tl : t.length=6) (index : 0 < idx) (upper : idx≤69)
    (rs : firstInitPrefix=(firstInitPrefix.take (idx-1))++[(row,4)]++firstInitPrefix.drop idx)
    (lo : fromEnd (s++[j,j+1]) (4+2)=idx)
    (hi : fromEnd (s++[j,j+1]) (4+1)=idx+1)
    (app : ap row (s++[j,j+1]) 4=some (t++[j,j+1])) :
    Raw.case (initStemState k s j)=.M ∧ M (initStemState k s j)=some (initStemState k t j) := by
  let pre := firstInitPrefix.take (idx-1)
  let mid := firstInitPrefix.drop idx++fixedStemRows [64,65,66,67,68,69] 4 70 k
  have apB : pre.length+1=idx := by
    simp only [pre,List.length_take,firstInitPrefix_length, min_eq_left (show idx-1≤69 by omega)]
    omega
  have lenM : pre.length+([(row,4)]:Pat).length+mid.length≠1 := by
    simp only [pre,mid,List.length_append,List.length_take,List.length_drop,List.length_singleton,
      firstInitPrefix_length,fixedStemRows_length,min_eq_left (show idx-1≤69 by omega)]
    omega
  have cp : copied (initStemState k s j)=some (initStemState k t j) := by
    unfold initStemState
    rw [rs]
    have H := copied_block (pre:=pre) (blk:=[(row,4)]) (mid:=mid) (blk':=[(t++[j,j+1],4)])
      (t:=s++[j,j+1]) (l:=4)
      (by simp [sl]) (apB.trans lo.symm) (by rw [lo,hi]; simp) lenM (by simp [optMap,app])
    simpa only [pre,mid,List.append_assoc] using H
  have kind : Raw.case (initStemState k s j)=.M := by
    rw [Raw.case,if_neg (by simp [initStemState,firstInitPrefix_length,fixedStemRows_length]; omega),cp,if_neg (by simp)]
    unfold initStemState
    rw [kind_concat (by simp [firstInitPrefix_length,fixedStemRows_length]; omega)]
    simp [sl]
  refine ⟨kind,M_of_triv cp ?_⟩
  intro r hr hs
  unfold initStemState at hr
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · simpa [initStemState,List.append_assoc] using
        initPrefix_stable (fixedStemRows [64,65,66,67,68,69] 4 70 k++[(t++[j,j+1],4)]) r hr hs
    · rw [initStem_even k hr] at hs
      contradiction
  · obtain rfl := List.mem_singleton.mp hr
    simp [suitable,tl] at hs

private theorem hop0 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [64,65,66,67,68,69] j)=.M ∧
      M (initStemState k [64,65,66,67,68,69] j)=some (initStemState k [58,59,60,61,68,69] j) := by
  apply init_hop k (j:=j) (row:=[58,59,60,61,64,65,66,67]) (idx:=66) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem hop1 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [58,59,60,61,68,69] j)=.M ∧
      M (initStemState k [58,59,60,61,68,69] j)=some (initStemState k [52,53,54,55,68,69] j) := by
  apply init_hop k (j:=j) (row:=[52,53,54,55,58,59,60,61]) (idx:=60) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem hop2 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [52,53,54,55,68,69] j)=.M ∧
      M (initStemState k [52,53,54,55,68,69] j)=some (initStemState k [44,45,46,47,68,69] j) := by
  apply init_hop k (j:=j) (row:=[44,45,46,47,52,53,54,55]) (idx:=54) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem hop3 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [44,45,46,47,68,69] j)=.M ∧
      M (initStemState k [44,45,46,47,68,69] j)=some (initStemState k [34,35,36,37,68,69] j) := by
  apply init_hop k (j:=j) (row:=[34,35,36,37,44,45,46,47]) (idx:=46) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem hop4 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [34,35,36,37,68,69] j)=.M ∧
      M (initStemState k [34,35,36,37,68,69] j)=some (initStemState k [22,23,24,25,68,69] j) := by
  apply init_hop k (j:=j) (row:=[22,23,24,25,34,35,36,37]) (idx:=36) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem hop5 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [22,23,24,25,68,69] j)=.M ∧
      M (initStemState k [22,23,24,25,68,69] j)=some (initStemState k [9,10,11,12,68,69] j) := by
  apply init_hop k (j:=j) (row:=[9,10,11,12,22,23,24,25]) (idx:=24) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem hop6 (k j : ℕ) (hj : 70≤j) :
    Raw.case (initStemState k [9,10,11,12,68,69] j)=.M ∧
      M (initStemState k [9,10,11,12,68,69] j)=some (initStemState k [3,5,6,7,68,69] j) := by
  apply init_hop k (j:=j) (row:=[3,5,6,7,9,10,11,12]) (idx:=11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [fromEnd]) (by simp [fromEnd])
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega

theorem init_first_seven_moves (m : ℕ) :
    let k := 2^m-1
    let j := 70+k
    moves 7 (firstInitPrefix++initChildRows m)=
      some (initStemState k [3,5,6,7,68,69] j) := by
  dsimp only
  let k := 2^m-1
  let j := 70+k
  have hp : (0:ℕ)<2^m := by positivity
  have E : 2^m=k+1 := by dsimp [k]; omega
  have start : firstInitPrefix++initChildRows m=initStemState k [64,65,66,67,68,69] j := by
    rw [initChildRows,E,fixedStemRows]
    simp only [initStemState,List.append_assoc,j]
  rw [start]
  have j0 : 70≤j := by dsimp [j]; omega
  have H0 := hop0 k j j0
  have H1 := hop1 k j j0
  have H2 := hop2 k j j0
  have H3 := hop3 k j j0
  have H4 := hop4 k j j0
  have H5 := hop5 k j j0
  have H6 := hop6 k j j0
  simp only [moves,if_true,H0.1,H0.2,Option.bind_some,H1.1,if_pos rfl,H1.2,Option.bind_some,H2.1,if_pos rfl,H2.2,Option.bind_some,H3.1,if_pos rfl,H3.2,Option.bind_some,H4.1,if_pos rfl,H4.2,Option.bind_some,H5.1,if_pos rfl,H5.2,Option.bind_some,H6.1,if_pos rfl,H6.2,Option.bind_some] <;> rfl

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_first_seven_moves
