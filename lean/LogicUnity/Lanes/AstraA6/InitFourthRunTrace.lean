import LogicUnity.Lanes.AstraA6.InitFourthRunPart10

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem fourth_run_cert : ∀ i : Fin 87, fourthRunCert i.val := by
  intro i
  fin_cases i
  · exact fourth_run_cert_0
  · exact fourth_run_cert_1
  · exact fourth_run_cert_2
  · exact fourth_run_cert_3
  · exact fourth_run_cert_4
  · exact fourth_run_cert_5
  · exact fourth_run_cert_6
  · exact fourth_run_cert_7
  · exact fourth_run_cert_8
  · exact fourth_run_cert_9
  · exact fourth_run_cert_10
  · exact fourth_run_cert_11
  · exact fourth_run_cert_12
  · exact fourth_run_cert_13
  · exact fourth_run_cert_14
  · exact fourth_run_cert_15
  · exact fourth_run_cert_16
  · exact fourth_run_cert_17
  · exact fourth_run_cert_18
  · exact fourth_run_cert_19
  · exact fourth_run_cert_20
  · exact fourth_run_cert_21
  · exact fourth_run_cert_22
  · exact fourth_run_cert_23
  · exact fourth_run_cert_24
  · exact fourth_run_cert_25
  · exact fourth_run_cert_26
  · exact fourth_run_cert_27
  · exact fourth_run_cert_28
  · exact fourth_run_cert_29
  · exact fourth_run_cert_30
  · exact fourth_run_cert_31
  · exact fourth_run_cert_32
  · exact fourth_run_cert_33
  · exact fourth_run_cert_34
  · exact fourth_run_cert_35
  · exact fourth_run_cert_36
  · exact fourth_run_cert_37
  · exact fourth_run_cert_38
  · exact fourth_run_cert_39
  · exact fourth_run_cert_40
  · exact fourth_run_cert_41
  · exact fourth_run_cert_42
  · exact fourth_run_cert_43
  · exact fourth_run_cert_44
  · exact fourth_run_cert_45
  · exact fourth_run_cert_46
  · exact fourth_run_cert_47
  · exact fourth_run_cert_48
  · exact fourth_run_cert_49
  · exact fourth_run_cert_50
  · exact fourth_run_cert_51
  · exact fourth_run_cert_52
  · exact fourth_run_cert_53
  · exact fourth_run_cert_54
  · exact fourth_run_cert_55
  · exact fourth_run_cert_56
  · exact fourth_run_cert_57
  · exact fourth_run_cert_58
  · exact fourth_run_cert_59
  · exact fourth_run_cert_60
  · exact fourth_run_cert_61
  · exact fourth_run_cert_62
  · exact fourth_run_cert_63
  · exact fourth_run_cert_64
  · exact fourth_run_cert_65
  · exact fourth_run_cert_66
  · exact fourth_run_cert_67
  · exact fourth_run_cert_68
  · exact fourth_run_cert_69
  · exact fourth_run_cert_70
  · exact fourth_run_cert_71
  · exact fourth_run_cert_72
  · exact fourth_run_cert_73
  · exact fourth_run_cert_74
  · exact fourth_run_cert_75
  · exact fourth_run_cert_76
  · exact fourth_run_cert_77
  · exact fourth_run_cert_78
  · exact fourth_run_cert_79
  · exact fourth_run_cert_80
  · exact fourth_run_cert_81
  · exact fourth_run_cert_82
  · exact fourth_run_cert_83
  · exact fourth_run_cert_84
  · exact fourth_run_cert_85
  · exact fourth_run_cert_86

private theorem fourth_reference_local : LocallyStable (thirdGapRef++fourthRefTail) := by
  rw [fourthRefTail,←List.append_assoc]
  exact locals_append_even
    (locals_append_even
      (by decide : ∀ z∈thirdGapRef, suitable z.1=true → Local thirdGapRef z)
      (third_fill_even 0))
    (by decide)

theorem init_fourth_run_step (n i : ℕ) (hi : i<87) :
    Raw.case (fourthRunState n i)=.M ∧
      M (fourthRunState n i)=some (fourthRunState n (i+1)) := by
  have C := fourth_run_cert ⟨i,hi⟩
  unfold fourthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (thirdGapRef++fourthRefTail) (fourthRunTerm i) (fourthRunTerm (i+1)) :=
    ⟨fromEnd (fourthRunTerm i).1 ((fourthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (fourth_reference_local _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_three_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [fourthRunState] using W

theorem init_fourth_run_moves (n i r : ℕ) (b : i+r≤87) :
    moves r (fourthRunState n i)=some (fourthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_fourth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_two_three_one (m : ℕ) :
    moves 231 (firstInitPrefix++initChildRows (m+1))=
      some (fourthRunState (2^(m+1)-2) 87) := by
  have first := init_positive_child_moves_onefourfour m
  rw [init_fourth_completed_frame,←fourth_run_start] at first
  exact moves_append_checked first (init_fourth_run_moves _ 0 87 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_two_three_one
