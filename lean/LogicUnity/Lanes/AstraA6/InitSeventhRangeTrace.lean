import LogicUnity.Lanes.AstraA6.InitSeventhRangePart34

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem seventh_run_cert : ∀ i : Fin 143, seventhRunCert i.val := by
  intro i
  fin_cases i
  · exact seventh_run_fast_cert_0
  · exact seventh_run_fast_cert_1
  · exact seventh_run_fast_cert_2
  · exact seventh_run_range_cert_3
  · exact seventh_run_range_cert_4
  · exact seventh_run_range_cert_5
  · exact seventh_run_range_cert_6
  · exact seventh_run_range_cert_7
  · exact seventh_run_range_cert_8
  · exact seventh_run_range_cert_9
  · exact seventh_run_range_cert_10
  · exact seventh_run_range_cert_11
  · exact seventh_run_range_cert_12
  · exact seventh_run_range_cert_13
  · exact seventh_run_range_cert_14
  · exact seventh_run_range_cert_15
  · exact seventh_run_range_cert_16
  · exact seventh_run_range_cert_17
  · exact seventh_run_range_cert_18
  · exact seventh_run_range_cert_19
  · exact seventh_run_range_cert_20
  · exact seventh_run_range_cert_21
  · exact seventh_run_range_cert_22
  · exact seventh_run_range_cert_23
  · exact seventh_run_range_cert_24
  · exact seventh_run_range_cert_25
  · exact seventh_run_range_cert_26
  · exact seventh_run_range_cert_27
  · exact seventh_run_range_cert_28
  · exact seventh_run_range_cert_29
  · exact seventh_run_range_cert_30
  · exact seventh_run_range_cert_31
  · exact seventh_run_range_cert_32
  · exact seventh_run_range_cert_33
  · exact seventh_run_range_cert_34
  · exact seventh_run_range_cert_35
  · exact seventh_run_range_cert_36
  · exact seventh_run_range_cert_37
  · exact seventh_run_range_cert_38
  · exact seventh_run_range_cert_39
  · exact seventh_run_range_cert_40
  · exact seventh_run_range_cert_41
  · exact seventh_run_range_cert_42
  · exact seventh_run_range_cert_43
  · exact seventh_run_range_cert_44
  · exact seventh_run_range_cert_45
  · exact seventh_run_range_cert_46
  · exact seventh_run_range_cert_47
  · exact seventh_run_range_cert_48
  · exact seventh_run_range_cert_49
  · exact seventh_run_range_cert_50
  · exact seventh_run_range_cert_51
  · exact seventh_run_range_cert_52
  · exact seventh_run_range_cert_53
  · exact seventh_run_range_cert_54
  · exact seventh_run_range_cert_55
  · exact seventh_run_range_cert_56
  · exact seventh_run_range_cert_57
  · exact seventh_run_range_cert_58
  · exact seventh_run_range_cert_59
  · exact seventh_run_range_cert_60
  · exact seventh_run_range_cert_61
  · exact seventh_run_range_cert_62
  · exact seventh_run_range_cert_63
  · exact seventh_run_range_cert_64
  · exact seventh_run_range_cert_65
  · exact seventh_run_range_cert_66
  · exact seventh_run_range_cert_67
  · exact seventh_run_range_cert_68
  · exact seventh_run_range_cert_69
  · exact seventh_run_range_cert_70
  · exact seventh_run_range_cert_71
  · exact seventh_run_range_cert_72
  · exact seventh_run_range_cert_73
  · exact seventh_run_range_cert_74
  · exact seventh_run_range_cert_75
  · exact seventh_run_range_cert_76
  · exact seventh_run_range_cert_77
  · exact seventh_run_range_cert_78
  · exact seventh_run_range_cert_79
  · exact seventh_run_range_cert_80
  · exact seventh_run_range_cert_81
  · exact seventh_run_range_cert_82
  · exact seventh_run_range_cert_83
  · exact seventh_run_range_cert_84
  · exact seventh_run_range_cert_85
  · exact seventh_run_range_cert_86
  · exact seventh_run_range_cert_87
  · exact seventh_run_range_cert_88
  · exact seventh_run_range_cert_89
  · exact seventh_run_range_cert_90
  · exact seventh_run_range_cert_91
  · exact seventh_run_range_cert_92
  · exact seventh_run_range_cert_93
  · exact seventh_run_range_cert_94
  · exact seventh_run_range_cert_95
  · exact seventh_run_range_cert_96
  · exact seventh_run_range_cert_97
  · exact seventh_run_range_cert_98
  · exact seventh_run_range_cert_99
  · exact seventh_run_range_cert_100
  · exact seventh_run_range_cert_101
  · exact seventh_run_range_cert_102
  · exact seventh_run_range_cert_103
  · exact seventh_run_range_cert_104
  · exact seventh_run_range_cert_105
  · exact seventh_run_range_cert_106
  · exact seventh_run_range_cert_107
  · exact seventh_run_range_cert_108
  · exact seventh_run_range_cert_109
  · exact seventh_run_range_cert_110
  · exact seventh_run_range_cert_111
  · exact seventh_run_range_cert_112
  · exact seventh_run_range_cert_113
  · exact seventh_run_range_cert_114
  · exact seventh_run_range_cert_115
  · exact seventh_run_range_cert_116
  · exact seventh_run_range_cert_117
  · exact seventh_run_range_cert_118
  · exact seventh_run_range_cert_119
  · exact seventh_run_range_cert_120
  · exact seventh_run_range_cert_121
  · exact seventh_run_range_cert_122
  · exact seventh_run_range_cert_123
  · exact seventh_run_range_cert_124
  · exact seventh_run_range_cert_125
  · exact seventh_run_range_cert_126
  · exact seventh_run_range_cert_127
  · exact seventh_run_range_cert_128
  · exact seventh_run_range_cert_129
  · exact seventh_run_range_cert_130
  · exact seventh_run_range_cert_131
  · exact seventh_run_range_cert_132
  · exact seventh_run_range_cert_133
  · exact seventh_run_range_cert_134
  · exact seventh_run_range_cert_135
  · exact seventh_run_range_cert_136
  · exact seventh_run_range_cert_137
  · exact seventh_run_range_cert_138
  · exact seventh_run_range_cert_139
  · exact seventh_run_range_cert_140
  · exact seventh_run_range_cert_141
  · exact seventh_run_range_cert_142

theorem init_seventh_run_step (n i : ℕ) (hi : i<143) :
    Raw.case (seventhRunState n i)=.M ∧
      M (seventhRunState n i)=some (seventhRunState n (i+1)) := by
  have C := seventh_run_cert ⟨i,hi⟩
  unfold seventhRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (fifthGapRef++sixthFill 0) (seventhRunTerm i) (seventhRunTerm (i+1)) :=
    ⟨fromEnd (seventhRunTerm i).1 ((seventhRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append ((locals_append_even fifth_gap_reference_local (sixth_fill_even 0)) _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_five_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [seventhRunState] using W

theorem init_seventh_run_moves (n i r : ℕ) (b : i+r≤143) :
    moves r (seventhRunState n i)=some (seventhRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_seventh_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_four_nine_two (m : ℕ) :
    moves 492 (firstInitPrefix++initChildRows (m+1))=
      some (seventhRunState (2^(m+1)-2) 143) := by
  have first := init_positive_child_moves_three_four_nine m
  rw [init_sixth_completed_frame,←seventh_run_start] at first
  exact moves_append_checked first (init_seventh_run_moves _ 0 143 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_four_nine_two
