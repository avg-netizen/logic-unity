import LogicUnity.Lanes.AstraA6.InitThirteenthTransport
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart23

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem thirteenth_run_certs_96 : ∀ i : Fin 96, thirteenthRunCert i.val := by
  intro i
  fin_cases i
  · exact thirteenth_run_cert_0
  · exact thirteenth_run_cert_1
  · exact thirteenth_run_cert_2
  · exact thirteenth_run_cert_3
  · exact thirteenth_run_cert_4
  · exact thirteenth_run_cert_5
  · exact thirteenth_run_cert_6
  · exact thirteenth_run_cert_7
  · exact thirteenth_run_cert_8
  · exact thirteenth_run_cert_9
  · exact thirteenth_run_cert_10
  · exact thirteenth_run_cert_11
  · exact thirteenth_run_cert_12
  · exact thirteenth_run_cert_13
  · exact thirteenth_run_cert_14
  · exact thirteenth_run_cert_15
  · exact thirteenth_run_cert_16
  · exact thirteenth_run_cert_17
  · exact thirteenth_run_cert_18
  · exact thirteenth_run_cert_19
  · exact thirteenth_run_cert_20
  · exact thirteenth_run_cert_21
  · exact thirteenth_run_cert_22
  · exact thirteenth_run_cert_23
  · exact thirteenth_run_cert_24
  · exact thirteenth_run_cert_25
  · exact thirteenth_run_cert_26
  · exact thirteenth_run_cert_27
  · exact thirteenth_run_cert_28
  · exact thirteenth_run_cert_29
  · exact thirteenth_run_cert_30
  · exact thirteenth_run_cert_31
  · exact thirteenth_run_cert_32
  · exact thirteenth_run_cert_33
  · exact thirteenth_run_cert_34
  · exact thirteenth_run_cert_35
  · exact thirteenth_run_cert_36
  · exact thirteenth_run_cert_37
  · exact thirteenth_run_cert_38
  · exact thirteenth_run_cert_39
  · exact thirteenth_run_cert_40
  · exact thirteenth_run_cert_41
  · exact thirteenth_run_cert_42
  · exact thirteenth_run_cert_43
  · exact thirteenth_run_cert_44
  · exact thirteenth_run_cert_45
  · exact thirteenth_run_cert_46
  · exact thirteenth_run_cert_47
  · exact thirteenth_run_cert_48
  · exact thirteenth_run_cert_49
  · exact thirteenth_run_cert_50
  · exact thirteenth_run_cert_51
  · exact thirteenth_run_cert_52
  · exact thirteenth_run_cert_53
  · exact thirteenth_run_cert_54
  · exact thirteenth_run_cert_55
  · exact thirteenth_run_cert_56
  · exact thirteenth_run_cert_57
  · exact thirteenth_run_cert_58
  · exact thirteenth_run_cert_59
  · exact thirteenth_run_cert_60
  · exact thirteenth_run_cert_61
  · exact thirteenth_run_cert_62
  · exact thirteenth_run_cert_63
  · exact thirteenth_run_cert_64
  · exact thirteenth_run_cert_65
  · exact thirteenth_run_cert_66
  · exact thirteenth_run_cert_67
  · exact thirteenth_run_cert_68
  · exact thirteenth_run_cert_69
  · exact thirteenth_run_cert_70
  · exact thirteenth_run_cert_71
  · exact thirteenth_run_cert_72
  · exact thirteenth_run_cert_73
  · exact thirteenth_run_cert_74
  · exact thirteenth_run_cert_75
  · exact thirteenth_run_cert_76
  · exact thirteenth_run_cert_77
  · exact thirteenth_run_cert_78
  · exact thirteenth_run_cert_79
  · exact thirteenth_run_cert_80
  · exact thirteenth_run_cert_81
  · exact thirteenth_run_cert_82
  · exact thirteenth_run_cert_83
  · exact thirteenth_run_cert_84
  · exact thirteenth_run_cert_85
  · exact thirteenth_run_cert_86
  · exact thirteenth_run_cert_87
  · exact thirteenth_run_cert_88
  · exact thirteenth_run_cert_89
  · exact thirteenth_run_cert_90
  · exact thirteenth_run_cert_91
  · exact thirteenth_run_cert_92
  · exact thirteenth_run_cert_93
  · exact thirteenth_run_cert_94
  · exact thirteenth_run_cert_95

theorem init_positive_child_moves_906 (m : ℕ) :
    moves 906 (firstInitPrefix++initChildRows (m+1))=some (thirteenthRunState (2^(m+1)-2) 96) := by
  have H := init_positive_child_moves_eight_one_zero m
  rw [init_ninth_completion_frame] at H
  exact moves_append_checked H (init_thirteenth_run_moves_of_certs _ 0 96
    (fun k _ hk=>thirteenth_run_certs_96 ⟨k,hk⟩))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_906
