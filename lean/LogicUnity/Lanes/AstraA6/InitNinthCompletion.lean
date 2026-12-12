import LogicUnity.Lanes.AstraA6.InitTwelfthEndpoint

/-! The first one-entry completion following the ninth copy. The
completion chain traverses the new five and the last old fill. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def initNinthCompletionPrefix (n : ℕ) : Pat := initNinthBody n++[initNinthFive n]

private theorem ninth_completion_prefix_length (n : ℕ) :
    (initNinthCompletionPrefix n).length=882+7*n := by
  simp only [initNinthCompletionPrefix,List.length_append,List.length_singleton,init_ninth_body_length]
  omega

private theorem ninth_completion_prefix_local (n : ℕ) : LocallyStable (initNinthCompletionPrefix n) := by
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
    simp only [show 880+7*n+1-1=880+7*n by omega,H,ninth_completion_prefix_length,
      show 879+7*n+1+1=881+7*n by omega,show 879+7*n+1=880+7*n by omega]
    omega

private def ninthCompletionInput (n : ℕ) : Row := [881+7*n,882+7*n,883+7*n,884+7*n]

private theorem before_ninth_completion (n : ℕ) :
    twelfthRunState n 70=initNinthCompletionPrefix n++[(ninthCompletionInput n,1)] := by
  have prev : twelfthRunTerm 70=([881,882,883,884],1) := by decide
  rw [twelfthRunState,prev,seventhGapFrame_rows n (eighthFill 0++[initNinthFive 0])]
  simp only [initNinthCompletionPrefix,initNinthBody,seventhGapFrame_rows n (eighthFill 0),mapRow,
    List.map_append,List.map_singleton,initNinthFive,ninthCompletionInput,List.map_cons,List.map_nil,
    Nat.mul_zero,Nat.add_zero,map_ninth_range,List.append_assoc,
    map_seven_full n 881 (by decide),map_seven_full n 882 (by decide),
    map_seven_full n 883 (by decide),map_seven_full n 884 (by decide)]

def initNinthCompletionCopy (n : ℕ) : Row × ℕ :=
  ([879+7*n,880+7*n,882+7*n,883+7*n,884+7*n],2)

def initNinthCompleted (n : ℕ) : Pat :=
  let P := initNinthCompletionPrefix n
  comp (P++[initNinthCompletionCopy n]) (P.length+1) [881+7*n]

theorem init_ninth_completion (n : ℕ) :
    Raw.case (twelfthRunState n 70)=.M ∧ M (twelfthRunState n 70)=some (initNinthCompleted n) := by
  rw [before_ninth_completion]
  let P := initNinthCompletionPrefix n
  let t := ninthCompletionInput n
  let r := initNinthCompletionCopy n
  have L : P.length=882+7*n := ninth_completion_prefix_length n
  have get : P.getD (881+7*n) ([],0)=initNinthFive n := by
    change (initNinthBody n++[initNinthFive n]).getD (881+7*n) ([],0)=_
    rw [List.getD_append_right _ _ _ _ (by rw [init_ninth_body_length]),
      init_ninth_body_length,Nat.sub_self]
    rfl
  have app : ap (initNinthFive n).1 t 1=some r.1 := by
    have H := GapCopy.ap_gap (h:=1) (d:=7*n) (t:=[881,882,883,884]) (l:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      [879,880,881,882,883]
    have a0 : ap [879,880,881,882,883] [881,882,883,884] 1=some [879,880,882,883,884] := by decide
    rw [a0] at H
    simp only [Option.map_some,List.map_cons,List.map_nil] at H
    have donor : (initNinthFive n).1=[879+7*n,880+7*n,881+7*n,882+7*n,883+7*n] := by
      simp only [initNinthFive,List.range',
        show 879+7*n+1=880+7*n by omega,
        show 880+7*n+1=881+7*n by omega,
        show 881+7*n+1=882+7*n by omega,
        show 882+7*n+1=883+7*n by omega]
    rw [donor]
    simpa [sh,t,r,ninthCompletionInput,initNinthCompletionCopy] using H
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=1) (a:=882+7*n)
    (by simp [t,ninthCompletionInput]) (by omega) (by omega) L.ge
    (by simp [t,ninthCompletionInput,fromEnd])
    (by simp [t,ninthCompletionInput,fromEnd]; omega)
    (by rw [show 882+7*n-1=881+7*n by omega,get]; exact app)
  rw [show 882+7*n-1=881+7*n by omega,get] at cp
  change copied (P++[(t,1)])=some (P++[r]) at cp
  change Raw.case (P++[(t,1)])=.M ∧ M (P++[(t,1)])=some (initNinthCompleted n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,ninthCompletionInput]
  · rw [complete_only_last cp (stable_of_local (ninth_completion_prefix_local n)) (by simp [r,initNinthCompletionCopy,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (880+7*n) (882+7*n) (882+7*n)).drop 1).dropLast))=_
    have first : completionPredecessor (P++[r]) (882+7*n)=881+7*n := by
      rw [completionPredecessor,show 882+7*n-1=881+7*n by omega,
        List.getD_append _ _ _ _ (by rw [L]; omega),get]
      simp [initNinthFive,List.range',fromEnd]
      <;> omega
    have second : completionPredecessor (P++[r]) (881+7*n)=880+7*n := by
      unfold completionPredecessor
      rw [show 881+7*n-1=880+7*n by omega]
      simpa only [P,initNinthCompletionPrefix,List.append_assoc,List.singleton_append] using
        ninth_last_fill n [initNinthFive n,r]
    let q := 880+7*n
    have eq : 882+7*n=q+1+1 := by dsimp [q]; omega
    conv_lhs => rw [eq]
    rw [chainXs_follow_gap _ (by omega) (eq ▸ first),
      chainXs_follow_gap _ (by omega) second]
    have stop : chainXs (P++[r]) (880+7*n) (880+7*n) (880+7*n)=[880+7*n] := by
      exact chainXs_stop _ (lt_irrefl _) _
    rw [show q=880+7*n from rfl,stop]
    rfl

theorem init_positive_child_moves_eight_one_zero (m : ℕ) :
    moves 810 (firstInitPrefix++initChildRows (m+1))=some (initNinthCompleted (2^(m+1)-2)) := by
  have E := init_ninth_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_eight_zero_nine m) (n:=1) ?_
  simp only [moves,E.1,if_true,E.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_eight_one_zero
