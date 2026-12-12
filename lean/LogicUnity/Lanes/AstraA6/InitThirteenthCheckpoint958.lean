import LogicUnity.Lanes.AstraA6.InitThirteenthCheckpoint950
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart36

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem suffix_certificates : ∀ i : Fin 8, thirteenthRunCert (140+i.val) := by
  intro i
  fin_cases i
  · exact thirteenth_run_cert_140
  · exact thirteenth_run_cert_141
  · exact thirteenth_run_cert_142
  · exact thirteenth_run_cert_143
  · exact thirteenth_run_cert_144
  · exact thirteenth_run_cert_145
  · exact thirteenth_run_cert_146
  · exact thirteenth_run_cert_147

theorem init_positive_child_moves_958 (m : ℕ) :
    moves 958 (firstInitPrefix++initChildRows (m+1))=
      some (thirteenthRunState (2^(m+1)-2) 148) := by
  have Base := init_positive_child_moves_950 m
  have tail : ∀ k, 140≤k → k<140+8 → thirteenthRunCert k := by
    intro k kl kr
    exact (show 140+(k-140)=k by omega) ▸ suffix_certificates ⟨k-140,by omega⟩
  exact moves_append_checked Base (init_thirteenth_run_moves_of_certs _ 140 8 tail)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_958
