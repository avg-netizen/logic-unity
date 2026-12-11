import LogicUnity.Lanes.AstraA6.InitThirteenthTransport
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart9

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem thirteenth_run_certs_40 : ∀ i : Fin 40, thirteenthRunCert i.val := by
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

theorem init_positive_child_moves_850 (m : ℕ) :
    moves 850 (firstInitPrefix++initChildRows (m+1))=some (thirteenthRunState (2^(m+1)-2) 40) := by
  have H := init_positive_child_moves_eight_one_zero m
  rw [init_ninth_completion_frame] at H
  exact moves_append_checked H (init_thirteenth_run_moves_of_certs _ 0 40
    (fun k _ hk=>thirteenth_run_certs_40 ⟨k,hk⟩))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_850
