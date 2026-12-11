import LogicUnity.Lanes.AstraA6.InitFifthFillPart14

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem fifth_fill_cert : ∀ i : Fin 60, fifthFillCert i.val := by
  intro i
  fin_cases i
  · exact fifth_fill_cert_0
  · exact fifth_fill_cert_1
  · exact fifth_fill_cert_2
  · exact fifth_fill_cert_3
  · exact fifth_fill_cert_4
  · exact fifth_fill_cert_5
  · exact fifth_fill_cert_6
  · exact fifth_fill_cert_7
  · exact fifth_fill_cert_8
  · exact fifth_fill_cert_9
  · exact fifth_fill_cert_10
  · exact fifth_fill_cert_11
  · exact fifth_fill_cert_12
  · exact fifth_fill_cert_13
  · exact fifth_fill_cert_14
  · exact fifth_fill_cert_15
  · exact fifth_fill_cert_16
  · exact fifth_fill_cert_17
  · exact fifth_fill_cert_18
  · exact fifth_fill_cert_19
  · exact fifth_fill_cert_20
  · exact fifth_fill_cert_21
  · exact fifth_fill_cert_22
  · exact fifth_fill_cert_23
  · exact fifth_fill_cert_24
  · exact fifth_fill_cert_25
  · exact fifth_fill_cert_26
  · exact fifth_fill_cert_27
  · exact fifth_fill_cert_28
  · exact fifth_fill_cert_29
  · exact fifth_fill_cert_30
  · exact fifth_fill_cert_31
  · exact fifth_fill_cert_32
  · exact fifth_fill_cert_33
  · exact fifth_fill_cert_34
  · exact fifth_fill_cert_35
  · exact fifth_fill_cert_36
  · exact fifth_fill_cert_37
  · exact fifth_fill_cert_38
  · exact fifth_fill_cert_39
  · exact fifth_fill_cert_40
  · exact fifth_fill_cert_41
  · exact fifth_fill_cert_42
  · exact fifth_fill_cert_43
  · exact fifth_fill_cert_44
  · exact fifth_fill_cert_45
  · exact fifth_fill_cert_46
  · exact fifth_fill_cert_47
  · exact fifth_fill_cert_48
  · exact fifth_fill_cert_49
  · exact fifth_fill_cert_50
  · exact fifth_fill_cert_51
  · exact fifth_fill_cert_52
  · exact fifth_fill_cert_53
  · exact fifth_fill_cert_54
  · exact fifth_fill_cert_55
  · exact fifth_fill_cert_56
  · exact fifth_fill_cert_57
  · exact fifth_fill_cert_58
  · exact fifth_fill_cert_59

theorem init_fifth_fill_step (n i : ℕ) (hi : i<60) :
    Raw.case (fifthFillState n i)=.M ∧
      M (fifthFillState n i)=some (fifthFillState n (i+1)) := by
  have C := fifth_fill_cert ⟨i,hi⟩
  unfold fifthFillCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (fourthGapRef++fifthFill 0) (fifthFillTerm i) (fifthFillTerm (i+1)) :=
    ⟨fromEnd (fifthFillTerm i).1 ((fifthFillTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (locals_append_even fourth_gap_reference_local (fifth_fill_even 0) _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_four_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [fifthFillState] using W

theorem init_fifth_fill_moves (n i r : ℕ) (b : i+r≤60) :
    moves r (fifthFillState n i)=some (fifthFillState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_fifth_fill_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_three_one_six (m : ℕ) :
    moves 316 (firstInitPrefix++initChildRows (m+1))=
      some (fifthFillState (2^(m+1)-2) 60) := by
  have first := init_positive_child_moves_two_five_six m
  rw [init_fifth_completed_frame,←fifth_fill_start] at first
  exact moves_append_checked first (init_fifth_fill_moves _ 0 60 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_three_one_six
