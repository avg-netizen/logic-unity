import LogicUnity.Lanes.AstraA6.InitThirteenthLateCheckpoint
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart34

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem suffix_certificates : ∀ i : Fin 16, thirteenthRunCert (124+i.val) := by
  intro i
  fin_cases i
  · exact thirteenth_run_cert_124
  · exact thirteenth_run_cert_125
  · exact thirteenth_run_cert_126
  · exact thirteenth_run_cert_127
  · exact thirteenth_run_cert_128
  · exact thirteenth_run_cert_129
  · exact thirteenth_run_cert_130
  · exact thirteenth_run_cert_131
  · exact thirteenth_run_cert_132
  · exact thirteenth_run_cert_133
  · exact thirteenth_run_cert_134
  · exact thirteenth_run_cert_135
  · exact thirteenth_run_cert_136
  · exact thirteenth_run_cert_137
  · exact thirteenth_run_cert_138
  · exact thirteenth_run_cert_139

theorem init_positive_child_moves_950 (m : ℕ) :
    moves 950 (firstInitPrefix++initChildRows (m+1))=
      some (thirteenthRunState (2^(m+1)-2) 140) := by
  have Base := init_positive_child_moves_934 m
  have tail : ∀ k, 124≤k → k<124+16 → thirteenthRunCert k := by
    intro k kl kr
    exact (show 124+(k-124)=k by omega) ▸ suffix_certificates ⟨k-124,by omega⟩
  exact moves_append_checked Base (init_thirteenth_run_moves_of_certs _ 124 16 tail)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_950
