import LogicUnity.Lanes.AstraA6.InitEleventhEndpoint

/-! The two-row copy ending the eighth-filled band. Unlike the
preceding 68 moves, it copies two low donors and increases width. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def lowRow : Row := List.range' 0 4++(List.range' 5 10++[16])
private def newRow (n : ℕ) : Row := List.range' (827+7*n) 8++List.range' (877+7*n) 7
private def ninthTerminal (n : ℕ) : Row := lowRow++newRow n

def initNinthBody (n : ℕ) : Pat := seventhGapFrame n (eighthFill 0)
def initNinthFive (n : ℕ) : Row × ℕ := (List.range' (879+7*n) 5,2)
def initNinthSix (n : ℕ) : Row × ℕ := (List.range' (879+7*n) 6,2)
def initNinthState (n : ℕ) : Pat := initNinthBody n++[initNinthFive n,initNinthSix n]

theorem init_ninth_body_length (n : ℕ) : (initNinthBody n).length=881+7*n := by
  have H := init_eighth_completed_size n
  rw [init_eighth_completed_frame,List.length_append,List.length_singleton] at H
  change (initNinthBody n).length+1=882+7*n at H
  omega

private theorem map_seven_low (n x : ℕ) (hx : x < 71) : seventhGapMap n x=x := by
  simp [seventhGapMap,sixthGapMap,fifthGapMap,fourthGapMap,thirdGapMap,sh,hx,
    show x<135 by omega,show x<263 by omega,show x<391 by omega,show x<517 by omega,
    show x<641 by omega,show x<763 by omega]

private theorem map_seven_range (n b k : ℕ) (hb : 763≤b) :
    (List.range' b k).map (seventhGapMap n)=List.range' (b+7*n) k := by
  rw [List.map_congr_left (g:=fun x=>7*n+x) (fun x hx=>by
    obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
    simp only [Nat.one_mul] at e
    rw [map_seven_full n x (by omega)]
    omega)]
  simpa only [Nat.add_comm] using (List.map_add_range' (a:=7*n) b k 1)

private theorem terminal_exact (n : ℕ) :
    eleventhRunState n 68=initNinthBody n++[(ninthTerminal n,15)] := by
  have E : eleventhRunTerm 68=(lowRow++newRow 0,15) := by decide
  have L : lowRow.map (seventhGapMap n)=lowRow := by
    rw [List.map_congr_left (g:=id) (fun x hx=>map_seven_low n x ((by decide :
      ∀ x∈lowRow,x<71) x hx)),List.map_id]
  simp only [eleventhRunState,initNinthBody,E,ninthTerminal,mapRow,List.map_append,L,
    newRow,Nat.mul_zero,Nat.add_zero,map_seven_range n 827 8 (by decide),
    map_seven_range n 877 7 (by decide)]

private def ninthPre : Pat := firstInitPrefix.take 13
private def ninthDonors : Pat := [([11,12,13,14,15],2),([11,12,13,14,15,16],2)]

private theorem body_take (n : ℕ) : (initNinthBody n).take 15=firstInitPrefix.take 15 := by
  unfold initNinthBody seventhGapFrame sixthGapFrame fifthGapFrame fourthGapFrame
  rw [thirdGapFrame_rows,List.take_append_of_le_length (by rw [third_gap_body_length]; omega)]
  unfold thirdGapBody twoGapFrame frame
  rw [List.take_append_of_le_length (by simp [twoGapLow_length]; omega),
    List.take_append_of_le_length (by rw [twoGapLow_length]; decide)]
  decide

private theorem ninth_body_split (n : ℕ) :
    initNinthBody n=ninthPre++ninthDonors++(initNinthBody n).drop 15 := by
  have e : firstInitPrefix.take 15=ninthPre++ninthDonors := by decide
  rw [←e,←body_take]
  exact (List.take_append_drop _ _).symm

private theorem terminal_pivots (n : ℕ) :
    fromEnd (ninthTerminal n) 17=14 ∧ fromEnd (ninthTerminal n) 16=16 ∧
      fromEnd (ninthTerminal n) 2=882+7*n := by
  simp [ninthTerminal,lowRow,newRow,List.range',fromEnd] <;> omega

private theorem ninth_ap (n : ℕ) :
    ap ([11,12,13,14,15] : Row) (ninthTerminal n) 15=some (initNinthFive n).1 ∧
    ap ([11,12,13,14,15,16] : Row) (ninthTerminal n) 15=some (initNinthSix n).1 := by
  have h := terminal_pivots n
  have L : (ninthTerminal n).length=30 := by simp [ninthTerminal,lowRow,newRow]
  have E : optMap (apEntry (ninthTerminal n) 15) [11,12,13]=
      some (List.range' (879+7*n) 3) := by
    have H := apEntry_lookup_run (ninthTerminal n) 15 11 (879+7*n) 3
      ([0,1,2,3,5,6,7,8,9,10]) ([14,16]++newRow n)
      (lowRow++List.range' (827+7*n) 8++[877+7*n,878+7*n])
      ([882+7*n,883+7*n])
      (by simp [ninthTerminal,lowRow,List.range'])
      (by simp [ninthTerminal,lowRow,newRow,List.range']; congr 5 <;> omega)
      (by decide) (by simp [lowRow]) (by simp [ninthTerminal,lowRow,List.range'])
      (by rw [h.1]) (by rw [h.2.1]; decide)
    exact H
  have new2 := apEntry_new_run (ninthTerminal n) 15 14 2
    (by simp [ninthTerminal,lowRow,List.range']) (by rw [h.1]) (by rw [h.2.1]; decide)
  have new3 := apEntry_new_run (ninthTerminal n) 15 14 3
    (by simp [ninthTerminal,lowRow,List.range']) (by rw [h.1]) (by rw [h.2.1])
  rw [h.2.2,h.1,show 882+7*n+14-14=882+7*n by omega] at new2 new3
  have app2 := optMap_append_some (apEntry (ninthTerminal n) 15) E new2
  have app3 := optMap_append_some (apEntry (ninthTerminal n) 15) E new3
  have R (u : ℕ) : List.range' (879+7*n) 3++List.range' (882+7*n) u=List.range' (879+7*n) (3+u) := by
    rw [show 882+7*n=(879+7*n)+1*3 by omega,List.range'_append]
  rw [R] at app2 app3
  unfold ap
  rw [if_neg (by rw [L,h.1]; decide)]
  exact ⟨app2,app3⟩

private theorem ninth_copied (n : ℕ) : copied (eleventhRunState n 68)=some (initNinthState n) := by
  have L : (ninthTerminal n).length=30 := by simp [ninthTerminal,lowRow,newRow]
  have A := terminal_pivots n
  have AP := ninth_ap n
  have e := ninth_body_split n
  have B := init_ninth_body_length n
  have NE : ninthPre.length+ninthDonors.length+((initNinthBody n).drop 15).length≠1 := by
    rw [←List.length_append,←List.length_append,←e,B]
    omega
  have H := copied_block (pre:=ninthPre) (blk:=ninthDonors) (mid:=(initNinthBody n).drop 15)
    (blk':=[initNinthFive n,initNinthSix n]) (t:=ninthTerminal n) (l:=15)
    (by rw [L]; decide) (by rw [A.1]; decide) (by rw [A.1,A.2.1]; decide) NE
    (by simp only [ninthDonors,optMap,AP.1,AP.2,Option.map_some,initNinthFive,initNinthSix])
  rw [←e] at H
  rw [terminal_exact]
  exact H

theorem ninth_last_fill (n : ℕ) (T : Pat) :
    fromEnd (((initNinthBody n)++T).getD (880+7*n) ([],0)).1 3=880+7*n := by
  let z := (eighthFill 0).getD 118 ([],0)
  have bz : fromEnd z.1 3=880 := by decide +kernel
  rw [List.getD_append _ _ _ _ (by rw [init_ninth_body_length]; omega),
    initNinthBody,seventhGapFrame_rows,List.getD_append_right _ _ _ _ (by
      change (eighthCompletionPrefix n).length≤_; rw [eighth_completion_prefix_length]; omega),
    show (seventhGapFrame n []).length=762+7*n from eighth_completion_prefix_length n,
    show 880+7*n-(762+7*n)=118 by omega,
    ←(show mapRow (seventhGapMap n) ([],0)=([],0) from rfl),List.getD_map]
  change fromEnd (z.1.map (seventhGapMap n)) 3=_
  unfold seventhGapMap sixthGapMap fifthGapMap fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,←List.map_map,←List.map_map,←List.map_map,
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<517),GapCopy.fromEnd_sh (by decide : (0:ℕ)<641),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<763),bz]
  change seventhGapMap n 880=_
  exact map_seven_full n 880 (by decide)

theorem init_ninth_two_copy (n : ℕ) :
    Raw.case (eleventhRunState n 68)=.M ∧ M (eleventhRunState n 68)=some (initNinthState n) := by
  have C := ninth_copied n
  have L : (ninthTerminal n).length=30 := by simp [ninthTerminal,lowRow,newRow]
  have B := init_ninth_body_length n
  constructor
  · rw [Raw.case,if_neg (by rw [terminal_exact,List.length_append,List.length_singleton,B]; omega),
      C,if_neg (by simp [initNinthState,B]),terminal_exact,kind_concat (by omega)]
    simp [L]
  · apply M_of_triv C
    have stable : LocallyStable (initNinthState n) := by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · have st : LocallyStable (initNinthBody n) := by
          rw [initNinthBody,seventhGapFrame_rows,shifted_eighth_fill]
          exact locals_append_even (eighth_completion_prefix_local n) (eighth_fill_even n)
        exact local_append (st z old hs) _
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
        rcases last with rfl|rfl
        · have H := ninth_last_fill n [initNinthFive n,initNinthSix n]
          unfold Local
          simp only [initNinthFive,List.range',List.getD_cons_succ,List.getD_cons_zero,
            Nat.reduceSub,Nat.zero_add,Nat.one_mul]
          have pos : 881+7*n-1=880+7*n := by omega
          simp only [pos,initNinthState,List.length_append,List.length_cons,List.length_nil,B,
            show 879+7*n+1+1=881+7*n by omega,show 879+7*n+1=880+7*n by omega,
            show 880+7*n+1-1=880+7*n by omega,H]
          omega
        · simp [initNinthSix,suitable] at hs
    intro z hz hs
    simpa only [List.append_nil] using stable_of_local stable [] z hz hs

theorem init_positive_child_moves_seven_three_nine (m : ℕ) :
    moves 739 (firstInitPrefix++initChildRows (m+1))=some (initNinthState (2^(m+1)-2)) := by
  have H := init_ninth_two_copy (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_seven_three_eight m) (n:=1) ?_
  simp only [moves,H.1,if_true,H.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_seven_three_nine
