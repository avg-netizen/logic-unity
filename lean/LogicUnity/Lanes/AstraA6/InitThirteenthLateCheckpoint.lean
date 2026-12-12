import LogicUnity.Lanes.AstraA6.InitThirteenthCheckpoint
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart30

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem late_certificates : ∀ i : Fin 28, thirteenthRunCert (96+i.val) := by
  intro i
  fin_cases i
  · exact thirteenth_run_cert_96
  · exact thirteenth_run_cert_97
  · exact thirteenth_run_cert_98
  · exact thirteenth_run_cert_99
  · exact thirteenth_run_cert_100
  · exact thirteenth_run_cert_101
  · exact thirteenth_run_cert_102
  · exact thirteenth_run_cert_103
  · exact thirteenth_run_cert_104
  · exact thirteenth_run_cert_105
  · exact thirteenth_run_cert_106
  · exact thirteenth_run_cert_107
  · exact thirteenth_run_cert_108
  · exact thirteenth_run_cert_109
  · exact thirteenth_run_cert_110
  · exact thirteenth_run_cert_111
  · exact thirteenth_run_cert_112
  · exact thirteenth_run_cert_113
  · exact thirteenth_run_cert_114
  · exact thirteenth_run_cert_115
  · exact thirteenth_run_cert_116
  · exact thirteenth_run_cert_117
  · exact thirteenth_run_cert_118
  · exact thirteenth_run_cert_119
  · exact thirteenth_run_cert_120
  · exact thirteenth_run_cert_121
  · exact thirteenth_run_cert_122
  · exact thirteenth_run_cert_123

theorem init_positive_child_moves_934 (m : ℕ) :
    moves 934 (firstInitPrefix++initChildRows (m+1))=
      some (thirteenthRunState (2^(m+1)-2) 124) := by
  have Base := init_positive_child_moves_906 m
  have tail : ∀ k, 96≤k → k<96+28 → thirteenthRunCert k := by
    intro k kl kr
    exact (show 96+(k-96)=k by omega) ▸ late_certificates ⟨k-96,by omega⟩
  exact moves_append_checked Base (init_thirteenth_run_moves_of_certs _ 96 28 tail)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_934
