import LogicUnity.Lanes.AstraA6.InitSixthRunPart7

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem sixth_run_cert : ∀ i : Fin 31, sixthRunCert i.val := by
  intro i
  fin_cases i
  · exact sixth_run_cert_0
  · exact sixth_run_cert_1
  · exact sixth_run_cert_2
  · exact sixth_run_cert_3
  · exact sixth_run_cert_4
  · exact sixth_run_cert_5
  · exact sixth_run_cert_6
  · exact sixth_run_cert_7
  · exact sixth_run_cert_8
  · exact sixth_run_cert_9
  · exact sixth_run_cert_10
  · exact sixth_run_cert_11
  · exact sixth_run_cert_12
  · exact sixth_run_cert_13
  · exact sixth_run_cert_14
  · exact sixth_run_cert_15
  · exact sixth_run_cert_16
  · exact sixth_run_cert_17
  · exact sixth_run_cert_18
  · exact sixth_run_cert_19
  · exact sixth_run_cert_20
  · exact sixth_run_cert_21
  · exact sixth_run_cert_22
  · exact sixth_run_cert_23
  · exact sixth_run_cert_24
  · exact sixth_run_cert_25
  · exact sixth_run_cert_26
  · exact sixth_run_cert_27
  · exact sixth_run_cert_28
  · exact sixth_run_cert_29
  · exact sixth_run_cert_30
theorem init_sixth_run_step (n i : ℕ) (hi : i<31) :
    Raw.case (sixthRunState n i)=.M ∧
      M (sixthRunState n i)=some (sixthRunState n (i+1)) := by
  have C := sixth_run_cert ⟨i,hi⟩
  unfold sixthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (fifthGapRef) (sixthRunTerm i) (sixthRunTerm (i+1)) :=
    ⟨fromEnd (sixthRunTerm i).1 ((sixthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (fifth_gap_reference_local _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_five_frame_move n (X:=[]) (by simpa only [List.append_nil] using Q) (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [sixthRunState] using W

theorem init_sixth_run_moves (n i r : ℕ) (b : i+r≤31) :
    moves r (sixthRunState n i)=some (sixthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_sixth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_three_four_eight (m : ℕ) :
    moves 348 (firstInitPrefix++initChildRows (m+1))=
      some (sixthRunState (2^(m+1)-2) 31) := by
  have first := init_positive_child_moves_three_one_seven m
  rw [init_sixth_frame,←sixth_run_start] at first
  exact moves_append_checked first (init_sixth_run_moves _ 0 31 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_three_four_eight
