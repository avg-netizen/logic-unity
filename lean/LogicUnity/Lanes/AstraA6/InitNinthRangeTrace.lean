import LogicUnity.Lanes.AstraA6.InitNinthRangePart21

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem ninth_run_cert_all : ∀ i : Fin 88, ninthRunCert i.val := by
  intro i
  fin_cases i
  · exact ninth_run_cert_0
  · exact ninth_run_cert_1
  · exact ninth_run_cert_2
  · exact ninth_run_cert_3
  · exact ninth_run_cert_4
  · exact ninth_run_cert_5
  · exact ninth_run_cert_6
  · exact ninth_run_cert_7
  · exact ninth_run_cert_8
  · exact ninth_run_cert_9
  · exact ninth_run_cert_10
  · exact ninth_run_cert_11
  · exact ninth_run_cert_12
  · exact ninth_run_cert_13
  · exact ninth_run_cert_14
  · exact ninth_run_cert_15
  · exact ninth_run_cert_16
  · exact ninth_run_cert_17
  · exact ninth_run_cert_18
  · exact ninth_run_cert_19
  · exact ninth_run_cert_20
  · exact ninth_run_cert_21
  · exact ninth_run_cert_22
  · exact ninth_run_cert_23
  · exact ninth_run_cert_24
  · exact ninth_run_cert_25
  · exact ninth_run_cert_26
  · exact ninth_run_cert_27
  · exact ninth_run_cert_28
  · exact ninth_run_cert_29
  · exact ninth_run_cert_30
  · exact ninth_run_cert_31
  · exact ninth_run_cert_32
  · exact ninth_run_cert_33
  · exact ninth_run_cert_34
  · exact ninth_run_cert_35
  · exact ninth_run_cert_36
  · exact ninth_run_cert_37
  · exact ninth_run_cert_38
  · exact ninth_run_cert_39
  · exact ninth_run_cert_40
  · exact ninth_run_cert_41
  · exact ninth_run_cert_42
  · exact ninth_run_cert_43
  · exact ninth_run_cert_44
  · exact ninth_run_cert_45
  · exact ninth_run_cert_46
  · exact ninth_run_cert_47
  · exact ninth_run_cert_48
  · exact ninth_run_cert_49
  · exact ninth_run_cert_50
  · exact ninth_run_cert_51
  · exact ninth_run_cert_52
  · exact ninth_run_cert_53
  · exact ninth_run_cert_54
  · exact ninth_run_cert_55
  · exact ninth_run_cert_56
  · exact ninth_run_cert_57
  · exact ninth_run_cert_58
  · exact ninth_run_cert_59
  · exact ninth_run_cert_60
  · exact ninth_run_cert_61
  · exact ninth_run_cert_62
  · exact ninth_run_cert_63
  · exact ninth_run_cert_64
  · exact ninth_run_cert_65
  · exact ninth_run_cert_66
  · exact ninth_run_cert_67
  · exact ninth_run_cert_68
  · exact ninth_run_cert_69
  · exact ninth_run_cert_70
  · exact ninth_run_cert_71
  · exact ninth_run_cert_72
  · exact ninth_run_cert_73
  · exact ninth_run_cert_74
  · exact ninth_run_cert_75
  · exact ninth_run_cert_76
  · exact ninth_run_cert_77
  · exact ninth_run_cert_78
  · exact ninth_run_cert_79
  · exact ninth_run_cert_80
  · exact ninth_run_cert_81
  · exact ninth_run_cert_82
  · exact ninth_run_cert_83
  · exact ninth_run_cert_84
  · exact ninth_run_cert_85
  · exact ninth_run_cert_86
  · exact ninth_run_cert_87

def ninthRunState (n i : ℕ) : Pat :=
  sixthGapFrame n (seventhFill 0)++[mapRow (sixthGapMap n) (ninthRunTerm i)]

theorem ninth_run_start : ninthRunTerm 0=seventhFillTerminal 0 := by decide

theorem init_ninth_run_step (n i : ℕ) (hi : i<88) :
    Raw.case (ninthRunState n i)=.M ∧
      M (ninthRunState n i)=some (ninthRunState n (i+1)) := by
  have C := ninth_run_cert_all ⟨i,hi⟩
  unfold ninthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (sixthGapRef++seventhFill 0) (ninthRunTerm i) (ninthRunTerm (i+1)) :=
    ⟨fromEnd (ninthRunTerm i).1 ((ninthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append ((locals_append_even sixth_gap_reference_local (seventh_fill_even 0)) _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_six_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [ninthRunState] using W

theorem init_ninth_run_moves (n i r : ℕ) (b : i+r≤88) :
    moves r (ninthRunState n i)=some (ninthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_ninth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_ninth_run_moves
