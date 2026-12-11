import LogicUnity.Lanes.AstraA6.InitGapCross

/-! Positive stems return through the seven step-four terminal headers
again, but now the interior anchors are the far end of the first completion. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def initCrossReturnPrefix (n : ℕ) : Pat :=
  let k := n+1
  (initCrossBody k++[([64,65,66,132+k,133+k,134+k],3)])++
    fixedStemRows [64,65,66,67,132+k,133+k] 4 (134+k) n

def initCrossReturnState (n : ℕ) (s : Row) : Pat :=
  let k := n+1
  initCrossReturnPrefix n++[(s++[132+k,133+k,133+2*k,134+2*k],4)]

theorem init_cross_prefix_stable (n : ℕ) : Stable (initCrossReturnPrefix n) := by
  intro tail r hr hs
  rcases List.mem_append.mp hr with h|h
  · rcases List.mem_append.mp h with h|h
    · simpa only [initCrossReturnPrefix,initCrossBody,List.append_assoc] using init_gap_body_stable (n+1) _ r h hs
    · obtain rfl := List.mem_singleton.mp h
      simp [suitable] at hs
  · rw [init_even_band _ _ _ rfl r h] at hs
    contradiction

theorem init_cross_return_prefix_length (n : ℕ) :
    (initCrossReturnPrefix n).length=132+2*(n+1) := by
  simp only [initCrossReturnPrefix,initCrossBody,List.length_append,init_gap_body_length,
    List.length_singleton,fixedStemRows_length]
  omega

theorem init_cross_positive (n : ℕ) :
    initCrossState (n+1)=initCrossReturnState n [64,65,66,67] := by
  simp only [initCrossState,initCrossEven,initCrossReturnState,initCrossReturnPrefix,
    fixedStemRows,List.append_assoc,List.cons_append,List.nil_append]
  have A : 134+(n+1)+n=133+2*(n+1) := by omega
  have B : 133+2*(n+1)+1=134+2*(n+1) := by omega
  simp only [A,B]

private theorem true_prefix (n : ℕ) : firstInitPrefix <+: initCrossReturnPrefix n := by
  unfold initCrossReturnPrefix initCrossBody GapCopy.frame
  exact (List.prefix_append ..).trans ((List.prefix_append ..).trans
    ((List.prefix_append ..).trans (List.prefix_append ..)))

private theorem return_hop (n : ℕ) {s out r : Row} {i : ℕ}
    (slen : s.length=4) (olen : out.length=4)
    (ipos : 0 < i) (iup : i ≤ 69)
    (lower : s.getD 2 0=i) (upper : s.getD 3 0=i+1)
    (src : firstInitPrefix.getD (i-1) ([],0)=(r,4))
    (app : ap r (s++[132+(n+1),133+(n+1),133+2*(n+1),134+2*(n+1)]) 4
       =some (out++[132+(n+1),133+(n+1),133+2*(n+1),134+2*(n+1)])) :
    Raw.case (initCrossReturnState n s)=.M ∧
      M (initCrossReturnState n s)=some (initCrossReturnState n out) := by
  let P := initCrossReturnPrefix n
  let t := s++[132+(n+1),133+(n+1),133+2*(n+1),134+2*(n+1)]
  let w := out++[132+(n+1),133+(n+1),133+2*(n+1),134+2*(n+1)]
  have row : P.getD (i-1) ([],0)=(r,4) := by
    obtain ⟨Q,hQ⟩ := true_prefix n
    change firstInitPrefix++Q=P at hQ
    rw [←hQ,List.getD_append _ _ _ _ (by rw [firstInitPrefix_length]; omega),src]
  have L : P.length=132+2*(n+1) := init_cross_return_prefix_length n
  have shift_lo : fromEnd t (4+2)=i := by
    have ix : 2<s.length := by omega
    simp only [fromEnd,t,List.length_append,List.length_cons,List.length_nil,slen]
    change (s++_).getD 2 0=i
    rw [List.getD_append _ _ _ _ ix,lower]
  have shift_hi : fromEnd t (4+1)=i+1 := by
    have ix : 3<s.length := by omega
    simp only [fromEnd,t,List.length_append,List.length_cons,List.length_nil,slen]
    change (s++_).getD 3 0=i+1
    rw [List.getD_append _ _ _ _ ix,upper]
  have cp := GapCopy.copied_one (P:=P) (t:=t) (s:=w) (l:=4) (a:=i)
    (by simp [t,slen]) (by omega) ipos (by omega) shift_lo shift_hi (by rw [row]; exact app)
  rw [row] at cp
  change copied (P++[(t,4)])=some (P++[(w,4)]) at cp
  change Raw.case (P++[(t,4)])=.M ∧ M (P++[(t,4)])=some (P++[(w,4)])
  refine ⟨?_,M_of_triv cp ?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,slen]
  · intro z hz hs
    rcases List.mem_append.mp hz with h|h
    · exact init_cross_prefix_stable n _ z h hs
    · obtain rfl := List.mem_singleton.mp h
      simp [w,olen,suitable] at hs

private theorem returnHop0 (n : ℕ) :
    Raw.case (initCrossReturnState n [64, 65, 66, 67])=.M ∧
      M (initCrossReturnState n [64, 65, 66, 67])=some (initCrossReturnState n [58, 59, 60, 61]) := by
  apply return_hop n (s:=[64, 65, 66, 67]) (out:=[58, 59, 60, 61]) (r:=[58, 59, 60, 61, 64, 65, 66, 67]) (i:=66) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem returnHop1 (n : ℕ) :
    Raw.case (initCrossReturnState n [58, 59, 60, 61])=.M ∧
      M (initCrossReturnState n [58, 59, 60, 61])=some (initCrossReturnState n [52, 53, 54, 55]) := by
  apply return_hop n (s:=[58, 59, 60, 61]) (out:=[52, 53, 54, 55]) (r:=[52, 53, 54, 55, 58, 59, 60, 61]) (i:=60) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem returnHop2 (n : ℕ) :
    Raw.case (initCrossReturnState n [52, 53, 54, 55])=.M ∧
      M (initCrossReturnState n [52, 53, 54, 55])=some (initCrossReturnState n [44, 45, 46, 47]) := by
  apply return_hop n (s:=[52, 53, 54, 55]) (out:=[44, 45, 46, 47]) (r:=[44, 45, 46, 47, 52, 53, 54, 55]) (i:=54) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem returnHop3 (n : ℕ) :
    Raw.case (initCrossReturnState n [44, 45, 46, 47])=.M ∧
      M (initCrossReturnState n [44, 45, 46, 47])=some (initCrossReturnState n [34, 35, 36, 37]) := by
  apply return_hop n (s:=[44, 45, 46, 47]) (out:=[34, 35, 36, 37]) (r:=[34, 35, 36, 37, 44, 45, 46, 47]) (i:=46) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem returnHop4 (n : ℕ) :
    Raw.case (initCrossReturnState n [34, 35, 36, 37])=.M ∧
      M (initCrossReturnState n [34, 35, 36, 37])=some (initCrossReturnState n [22, 23, 24, 25]) := by
  apply return_hop n (s:=[34, 35, 36, 37]) (out:=[22, 23, 24, 25]) (r:=[22, 23, 24, 25, 34, 35, 36, 37]) (i:=36) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem returnHop5 (n : ℕ) :
    Raw.case (initCrossReturnState n [22, 23, 24, 25])=.M ∧
      M (initCrossReturnState n [22, 23, 24, 25])=some (initCrossReturnState n [9, 10, 11, 12]) := by
  apply return_hop n (s:=[22, 23, 24, 25]) (out:=[9, 10, 11, 12]) (r:=[9, 10, 11, 12, 22, 23, 24, 25]) (i:=24) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

private theorem returnHop6 (n : ℕ) :
    Raw.case (initCrossReturnState n [9, 10, 11, 12])=.M ∧
      M (initCrossReturnState n [9, 10, 11, 12])=some (initCrossReturnState n [3, 5, 6, 7]) := by
  apply return_hop n (s:=[9, 10, 11, 12]) (out:=[3, 5, 6, 7]) (r:=[3, 5, 6, 7, 9, 10, 11, 12]) (i:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
    List.getElem?_cons_zero,Option.getD_some] <;> omega

theorem init_cross_return_seven (n : ℕ) :
    moves 7 (initCrossState (n+1))=some (initCrossReturnState n [3,5,6,7]) := by
  rw [init_cross_positive]
  have H0 := returnHop0 n
  have H1 := returnHop1 n
  have H2 := returnHop2 n
  have H3 := returnHop3 n
  have H4 := returnHop4 n
  have H5 := returnHop5 n
  have H6 := returnHop6 n
  simp only [moves,H0.1,H0.2,H1.1,H1.2,H2.1,H2.2,H3.1,H3.2,H4.1,H4.2,H5.1,H5.2,H6.1,H6.2,if_true,Option.bind_some]

/-- The stable seven-hop phase applies to each positive child, after
the first cross-band copy. -/
theorem init_positive_child_moves_fortyseven (m : ℕ) :
    moves 47 (firstInitPrefix++initChildRows (m+1))=
      some (initCrossReturnState (2^(m+1)-2) [3,5,6,7]) := by
  have pow : 2≤(2:ℕ)^(m+1) := by
    have P : 0<(2:ℕ)^m := by positivity
    rw [pow_succ]; omega
  have E : 2^(m+1)-2+1=2^(m+1)-1 := by omega
  have B := init_cross_return_seven (2^(m+1)-2)
  rw [E] at B
  exact moves_append_checked (init_child_moves_forty (m+1)) B

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_cross_return_seven


#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_fortyseven