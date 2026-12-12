import LogicUnity.Lanes.AstraA6.InitThirteenthTransport
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart1

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem thirteenth_run_certs_8 : ∀ i : Fin 8, thirteenthRunCert i.val := by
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

theorem init_positive_child_moves_818 (m : ℕ) :
    moves 818 (firstInitPrefix++initChildRows (m+1))=some (thirteenthRunState (2^(m+1)-2) 8) := by
  have H := init_positive_child_moves_eight_one_zero m
  rw [init_ninth_completion_frame] at H
  exact moves_append_checked H (init_thirteenth_run_moves_of_certs _ 0 8
    (fun k _ hk=>thirteenth_run_certs_8 ⟨k,hk⟩))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_818
