import LogicUnity.Lanes.AstraA6.InitThirteenthTransport

/-! Exact four-entry completion above the ninth filled archive.
Its descent crosses two new rows and three old fill positions. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def initTenthCompletionPrefix (n : ℕ) : Pat :=
  initNinthCompletionPrefix n++[ninthFilledEven n]

private theorem tenth_prefix_length (n : ℕ) :
    (initTenthCompletionPrefix n).length=883+7*n := by
  simp only [initTenthCompletionPrefix,initNinthCompletionPrefix,List.length_append,
    List.length_singleton,init_ninth_body_length]
  omega

private theorem tenth_ninth_prefix_length (n : ℕ) : (initNinthCompletionPrefix n).length=882+7*n := by
  simp only [initNinthCompletionPrefix,List.length_append,List.length_singleton,init_ninth_body_length]
  omega

private theorem tenth_ninth_prefix_local (n : ℕ) : LocallyStable (initNinthCompletionPrefix n) := by
  intro z hz hs
  rcases List.mem_append.mp hz with old|last
  · have st : LocallyStable (initNinthBody n) := by
      rw [initNinthBody,seventhGapFrame_rows,shifted_eighth_fill]
      exact locals_append_even (eighth_completion_prefix_local n) (eighth_fill_even n)
    exact local_append (st z old hs) _
  · obtain rfl := List.mem_singleton.mp last
    have H := ninth_last_fill n [initNinthFive n]
    change fromEnd ((initNinthCompletionPrefix n).getD (880+7*n) ([],0)).1 3=880+7*n at H
    unfold Local
    simp only [initNinthFive,List.range',List.getD_cons_succ,List.getD_cons_zero,
      Nat.reduceSub,Nat.zero_add,Nat.one_mul]
    have pos : 881+7*n-1=880+7*n := by omega
    simp only [show 880+7*n+1-1=880+7*n by omega,H,tenth_ninth_prefix_length,
      show 879+7*n+1+1=881+7*n by omega,show 879+7*n+1=880+7*n by omega]
    omega

private theorem tenth_prefix_local (n : ℕ) : LocallyStable (initTenthCompletionPrefix n) := by
  apply locals_append_even (tenth_ninth_prefix_local n)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  simp [ninthFilledEven,suitable]

private theorem map_low (n x : ℕ) (hx : x<71) : seventhGapMap n x=x := by
  simp [seventhGapMap,sixthGapMap,fifthGapMap,fourthGapMap,thirdGapMap,sh,hx,
    show x<135 by omega,show x<263 by omega,show x<391 by omega,show x<517 by omega,
    show x<641 by omega,show x<763 by omega]

private def tenthInput (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,8,827+7*n,828+7*n,829+7*n,877+7*n,878+7*n,883+7*n,884+7*n,885+7*n]

private theorem tenth_input (n : ℕ) :
    thirteenthRunState n 154=initTenthCompletionPrefix n++[(tenthInput n,8)] := by
  have T : thirteenthRunTerm 154=(tenthInput 0,8) := by decide
  rw [thirteenthRunState,T,seventhGapFrame_rows n (eighthFill 0++[initNinthFive 0,ninthFilledEven 0])]
  simp only [initTenthCompletionPrefix,initNinthCompletionPrefix,initNinthBody,
    seventhGapFrame_rows n (eighthFill 0),List.map_append,List.map_cons,List.map_nil,mapRow,
    initNinthFive,ninthFilledEven,Nat.mul_zero,Nat.add_zero,map_ninth_range,tenthInput,
    List.append_assoc,List.singleton_append,
    map_low n 0 (by decide),map_low n 1 (by decide),map_low n 2 (by decide),map_low n 3 (by decide),
    map_low n 5 (by decide),map_low n 6 (by decide),map_low n 7 (by decide),map_low n 8 (by decide),
    map_seven_full n 827 (by decide),map_seven_full n 828 (by decide),map_seven_full n 829 (by decide),
    map_seven_full n 877 (by decide),map_seven_full n 878 (by decide),map_seven_full n 883 (by decide),
    map_seven_full n 884 (by decide),map_seven_full n 885 (by decide)]

private theorem tenth_old_fill_fromEnd (n j : ℕ) (hj : j<119) (hi : 763≤762+j)
    (hx : fromEnd ((eighthFill 0).getD j ([],0)).1 3=762+j) :
    fromEnd ((initNinthBody n).getD (762+j+7*n) ([],0)).1 3=762+j+7*n := by
  let z := (eighthFill 0).getD j ([],0)
  rw [initNinthBody,seventhGapFrame_rows,List.getD_append_right _ _ _ _ (by
      change (eighthCompletionPrefix n).length≤_; rw [eighth_completion_prefix_length]; omega),
    show (seventhGapFrame n []).length=762+7*n from eighth_completion_prefix_length n,
    show 762+j+7*n-(762+7*n)=j by omega,
    ←(show mapRow (seventhGapMap n) ([],0)=([],0) from rfl),List.getD_map]
  change fromEnd (z.1.map (seventhGapMap n)) 3=_
  unfold seventhGapMap sixthGapMap fifthGapMap fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,←List.map_map,←List.map_map,←List.map_map,
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<517),GapCopy.fromEnd_sh (by decide : (0:ℕ)<641),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<763),show fromEnd z.1 3=762+j from hx]
  change seventhGapMap n (762+j)=_
  exact map_seven_full n _ hi

def initTenthCompletionCopy (n : ℕ) : Row × ℕ :=
  ([877+7*n,878+7*n,883+7*n,884+7*n,885+7*n],2)

def initTenthCompleted (n : ℕ) : Pat :=
  let P := initTenthCompletionPrefix n
  comp (P++[initTenthCompletionCopy n]) (P.length+1) [882+7*n,881+7*n,880+7*n,879+7*n]

theorem init_tenth_completion (n : ℕ) :
    Raw.case (thirteenthRunState n 154)=.M ∧ M (thirteenthRunState n 154)=some (initTenthCompleted n) := by
  rw [tenth_input]
  let P := initTenthCompletionPrefix n
  let t := tenthInput n
  let r := initTenthCompletionCopy n
  have L : P.length=883+7*n := tenth_prefix_length n
  have get : P.getD 6 ([],0)=([3,5,6,7,8],2) := by
    change ((initNinthBody n++[initNinthFive n])++[ninthFilledEven n]).getD 6 ([],0)=_
    rw [List.getD_append _ _ _ _ (by simp [init_ninth_body_length]; omega),
      List.getD_append _ _ _ _ (by simp [init_ninth_body_length]; omega)]
    unfold initNinthBody seventhGapFrame sixthGapFrame fifthGapFrame fourthGapFrame
    rw [thirdGapFrame_rows,List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
    unfold thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap [3,5,6,7,8] t 8=some r.1 := by
    simp (disch := omega) [t,r,tenthInput,initTenthCompletionCopy,ap,apEntry,fromEnd,optMap,
      List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=8) (a:=7)
    (by simp [t,tenthInput]) (by omega) (by decide) (by omega)
    (by simp [t,tenthInput,fromEnd]) (by simp [t,tenthInput,fromEnd])
    (by rw [show 7-1=6 by decide,get]; exact app)
  rw [show 7-1=6 by decide,get] at cp
  change copied (P++[(t,8)])=some (P++[r]) at cp
  refine ⟨?_,?_⟩
  · have size : (P++[(t,8)]).length≠2 := by simp only [List.length_append,List.length_singleton,L]; omega
    rw [Raw.case,if_neg size,cp,if_neg (by simp),kind_concat (by change P.length≠1; omega)]
    simp [t,tenthInput]
  · rw [complete_only_last cp (stable_of_local (tenth_prefix_local n)) (by simp [r,initTenthCompletionCopy,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (878+7*n) (883+7*n) (883+7*n)).drop 1).dropLast))=_
    have take_old (j : ℕ) (jlo : 116≤j) (jhi : j≤118) :
        completionPredecessor (P++[r]) (763+j+7*n)=762+j+7*n := by
      unfold completionPredecessor
      have data : fromEnd ((eighthFill 0).getD j ([],0)).1 3=762+j := by
        interval_cases j <;> decide +kernel
      have H : fromEnd ((initNinthBody n).getD (762+j+7*n) ([],0)).1 3=762+j+7*n := by
        exact tenth_old_fill_fromEnd n j (by omega) (by omega) data
      rw [show 763+j+7*n-1=762+j+7*n by omega]
      change fromEnd ((((initNinthBody n++[initNinthFive n])++[ninthFilledEven n])++[r]).getD (762+j+7*n) ([],0)).1 3=_
      rw [List.getD_append _ _ _ _ (by simp [init_ninth_body_length]; omega),
        List.getD_append _ _ _ _ (by simp [init_ninth_body_length]; omega),
        List.getD_append _ _ _ _ (by rw [init_ninth_body_length]; omega)]
      exact H
    have a0 : completionPredecessor (P++[r]) (883+7*n)=882+7*n := by
      unfold completionPredecessor
      rw [show 883+7*n-1=882+7*n by omega,List.getD_append _ _ _ _ (by rw [L]; omega)]
      change fromEnd (((initNinthCompletionPrefix n)++[ninthFilledEven n]).getD (882+7*n) ([],0)).1 3=_
      have len : (initNinthCompletionPrefix n).length=882+7*n := by
        simp [initNinthCompletionPrefix,init_ninth_body_length]; omega
      rw [List.getD_append_right _ _ _ _ (by rw [len]),len,Nat.sub_self]
      simp [ninthFilledEven,fromEnd,List.range'] <;> omega
    have a1 : completionPredecessor (P++[r]) (882+7*n)=881+7*n := by
      unfold completionPredecessor
      rw [show 882+7*n-1=881+7*n by omega,List.getD_append _ _ _ _ (by rw [L]; omega)]
      change fromEnd (((initNinthBody n++[initNinthFive n])++[ninthFilledEven n]).getD (881+7*n) ([],0)).1 3=_
      rw [List.getD_append _ _ _ _ (by simp [init_ninth_body_length]),
        List.getD_append_right _ _ _ _ (by rw [init_ninth_body_length]),init_ninth_body_length,Nat.sub_self]
      simp [initNinthFive,fromEnd,List.range'] <;> omega
    let z := 878+7*n
    have E : 883+7*n=z+1+1+1+1+1 := by dsimp [z]; omega
    have x1 : completionPredecessor (P++[r]) (z+1+1+1+1+1)=z+1+1+1+1 := by
      have inE : z+1+1+1+1+1=883+7*n := by dsimp [z]; omega
      have outE : z+1+1+1+1=882+7*n := by dsimp [z]; omega
      exact (congrArg (completionPredecessor (P++[r])) inE).trans ((a0).trans outE.symm)
    have x2 : completionPredecessor (P++[r]) (z+1+1+1+1)=z+1+1+1 := by
      have inE : z+1+1+1+1=882+7*n := by dsimp [z]; omega
      have outE : z+1+1+1=881+7*n := by dsimp [z]; omega
      exact (congrArg (completionPredecessor (P++[r])) inE).trans ((a1).trans outE.symm)
    have x3 : completionPredecessor (P++[r]) (z+1+1+1)=z+1+1 := by
      have inE : z+1+1+1=763+118+7*n := by dsimp [z]; omega
      have outE : z+1+1=762+118+7*n := by dsimp [z]; omega
      exact (congrArg (completionPredecessor (P++[r])) inE).trans ((take_old 118 (by decide) (by decide)).trans outE.symm)
    have x4 : completionPredecessor (P++[r]) (z+1+1)=z+1 := by
      have inE : z+1+1=763+117+7*n := by dsimp [z]; omega
      have outE : z+1=762+117+7*n := by dsimp [z]; omega
      exact (congrArg (completionPredecessor (P++[r])) inE).trans ((take_old 117 (by decide) (by decide)).trans outE.symm)
    have x5 : completionPredecessor (P++[r]) (z+1)=z := by
      have inE : z+1=763+116+7*n := by dsimp [z]; omega
      have outE : z=762+116+7*n := rfl
      exact (congrArg (completionPredecessor (P++[r])) inE).trans ((take_old 116 (by decide) (by decide)).trans outE.symm)
    conv_lhs => rw [E]
    rw [chainXs_follow_gap _ (by omega) x1,chainXs_follow_gap _ (by omega) x2,
      chainXs_follow_gap _ (by omega) x3,chainXs_follow_gap _ (by omega) x4,
      chainXs_follow_gap _ (by omega) x5,chainXs_stop _ (lt_irrefl _) _]
    change some (comp (P++[r]) (P.length+1) [z+1+1+1+1,z+1+1+1,z+1+1,z+1])=
      some (comp (P++[r]) (P.length+1) [882+7*n,881+7*n,880+7*n,879+7*n])
    have v4 : z+1+1+1+1=882+7*n := by dsimp [z]; omega
    have v3 : z+1+1+1=881+7*n := by dsimp [z]; omega
    have v2 : z+1+1=880+7*n := by dsimp [z]; omega
    have v1 : z+1=879+7*n := by dsimp [z]; omega
    rw [v4,v3,v2,v1]

def initTenthFilledRows (n : ℕ) : Pat :=
  let z := 7*n
  [([877+z,878+z,879+z,883+z,884+z,885+z],3),
   ([877+z,878+z,879+z,880+z,883+z,884+z,885+z,886+z],4),
   ([877+z,878+z,879+z,880+z,881+z,883+z,884+z,885+z,886+z,887+z],5),
   ([877+z,878+z,879+z,880+z,881+z,882+z,883+z,884+z,885+z,886+z,887+z,888+z],6),
   ([877+z,878+z,879+z,880+z,881+z,882+z,883+z,884+z,885+z,886+z,887+z,888+z,889+z],6)]

theorem init_tenth_completed_literal (n : ℕ) :
    initTenthCompleted n=initTenthCompletionPrefix n++initTenthFilledRows n := by
  let P := initTenthCompletionPrefix n
  let r := initTenthCompletionCopy n
  let Z : List ℕ := [882+7*n,881+7*n,880+7*n,879+7*n]
  change comp (P++[r]) (P.length+1) Z=P++initTenthFilledRows n
  have order : Z.insertionSort (·≤·)=[879+7*n,880+7*n,881+7*n,882+7*n] := by
    simp (disch := omega) [Z,List.insertionSort,List.orderedInsert]
  have tp : (P++[r]).take P.length=P := by simp
  have dr : (P++[r]).drop (P.length+1)=[] := List.drop_eq_nil_of_le (by simp)
  unfold comp
  rw [order]
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceEqDiff,if_false,
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,tp,dr,
    List.map_nil,List.append_nil,tenth_prefix_length n]
  rw [show List.range 4=[0,1,2,3] by decide]
  simp (disch := omega) [P,r,tenth_prefix_length,initTenthCompletionCopy,initTenthFilledRows,List.range',
    show 883+7*n+1+1=885+7*n by omega,show 885+7*n+1=886+7*n by omega,
    show 886+7*n+1=887+7*n by omega,show 887+7*n+1=888+7*n by omega,
    show 888+7*n+1=889+7*n by omega]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_tenth_completion

#print axioms LogicUnity.Lanes.AstraA6.init_tenth_completed_literal
