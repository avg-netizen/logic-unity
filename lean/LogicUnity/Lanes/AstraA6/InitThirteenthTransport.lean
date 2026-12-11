import LogicUnity.Lanes.AstraA6.InitThirteenthRunCertificate

/-! Frame transport separate from the arithmetic certificate batches. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def thirteenthRunState (n i : ℕ) : Pat :=
  seventhGapFrame n (eighthFill 0++[initNinthFive 0,ninthFilledEven 0])++
    [mapRow (seventhGapMap n) (thirteenthRunTerm i)]

private theorem thirteenth_old_local :
    LocallyStable (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0])) := by
  have W : LocallyStable (seventhGapRef++(eighthFill 0++[initNinthFive 0])) := by
    intro r hr h
    rw [←List.append_assoc] at hr ⊢
    rcases List.mem_append.mp hr with left|right
    · exact local_append ((locals_append_even seventh_gap_reference_local (eighth_fill_even 0)) _ left h) _
    · obtain rfl := List.mem_singleton.mp right
      decide +kernel
  rw [show [initNinthFive 0,ninthFilledEven 0]=[initNinthFive 0]++[ninthFilledEven 0] from rfl,
    ←List.append_assoc,←List.append_assoc]
  apply locals_append_even W
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  decide

theorem init_thirteenth_run_step_of_cert (n i : ℕ) (C : thirteenthRunCert i) :
    Raw.case (thirteenthRunState n i)=.M ∧ M (thirteenthRunState n i)=some (thirteenthRunState n (i+1)) := by
  unfold thirteenthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
      (thirteenthRunTerm i) (thirteenthRunTerm (i+1)) :=
    ⟨fromEnd (thirteenthRunTerm i).1 ((thirteenthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (thirteenth_old_local _ old hs) _
      · obtain rfl := List.mem_singleton.mp last
        exact loc hs⟩
  exact init_seven_frame_move n Q (fun j hj=>
    ⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)

theorem init_thirteenth_run_moves_of_certs (n i r : ℕ)
    (certs : ∀ k, i ≤ k → k < i + r → thirteenthRunCert k) :
    moves r (thirteenthRunState n i)=some (thirteenthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_thirteenth_run_step_of_cert n i (certs i le_rfl (by omega))
    have X := ih (i+1) (fun k kl kr=>certs k (by omega) (by omega))
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_ninth_completion_frame (n : ℕ) : initNinthCompleted n=thirteenthRunState n 0 := by
  let P := initNinthCompletionPrefix n
  let r := initNinthCompletionCopy n
  have L : P.length=882+7*n := by
    simp only [P,initNinthCompletionPrefix,List.length_append,List.length_singleton,init_ninth_body_length]
    omega
  have tp : (P++[r]).take P.length=P := by simp
  have dr : (P++[r]).drop (P.length+1)=[] := List.drop_eq_nil_of_le (by simp)
  have term : thirteenthRunTerm 0=(List.range' 879 7,3) := by decide
  rw [thirteenthRunState,term,seventhGapFrame_rows n (eighthFill 0++[initNinthFive 0,ninthFilledEven 0])]
  change comp (P++[r]) (P.length+1) [881+7*n]=_
  unfold comp
  simp only [List.insertionSort_cons,List.insertionSort_nil,List.orderedInsert_nil,List.length_singleton,
    Nat.one_ne_zero,if_false,Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,
    List.getElem?_cons_zero,tp,dr,List.map_nil,List.append_nil]
  rw [L]
  simp only [P,r,initNinthCompletionPrefix,initNinthCompletionCopy,initNinthBody,
    seventhGapFrame_rows n (eighthFill 0),List.map_append,List.map_cons,List.map_nil,mapRow,
    initNinthFive,ninthFilledEven,Nat.mul_zero,Nat.add_zero,map_ninth_range,List.append_assoc]
  simp [List.range'] <;> (congr 5 <;> omega)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_thirteenth_run_moves_of_certs
#print axioms LogicUnity.Lanes.AstraA6.init_ninth_completion_frame
