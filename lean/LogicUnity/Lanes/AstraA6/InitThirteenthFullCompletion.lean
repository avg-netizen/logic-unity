import LogicUnity.Lanes.AstraA6.InitThirteenthCheckpoint958
import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart38
import LogicUnity.Lanes.AstraA6.InitTenthPostMoves

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
set_option maxHeartbeats 15000000

private theorem suffix_certificates : ∀ i : Fin 6, thirteenthRunCert (148+i.val) := by
  intro i
  fin_cases i
  · exact thirteenth_run_cert_148
  · exact thirteenth_run_cert_149
  · exact thirteenth_run_cert_150
  · exact thirteenth_run_cert_151
  · exact thirteenth_run_cert_152
  · exact thirteenth_run_cert_153

theorem init_positive_child_moves_964 (m : ℕ) :
    moves 964 (firstInitPrefix++initChildRows (m+1))=
      some (thirteenthRunState (2^(m+1)-2) 154) := by
  have Base := init_positive_child_moves_958 m
  have tail : ∀ k, 148≤k → k<148+6 → thirteenthRunCert k := by
    intro k kl kr
    exact (show 148+(k-148)=k by omega) ▸ suffix_certificates ⟨k-148,by omega⟩
  exact moves_append_checked Base (init_thirteenth_run_moves_of_certs _ 148 6 tail)

theorem init_positive_child_moves_965 (m : ℕ) :
    moves 965 (firstInitPrefix++initChildRows (m+1))=
      some (initTenthCompletionPrefix (2^(m+1)-2)++initTenthFilledRows (2^(m+1)-2)) := by
  have E := init_tenth_completion (2^(m+1)-2)
  rw [init_tenth_completed_literal] at E
  refine moves_append_checked (init_positive_child_moves_964 m) (n:=1) ?_
  simp only [moves,E.1,if_true,E.2,Option.bind_some]

theorem init_positive_child_moves_967 (m : ℕ) :
    moves 967 (firstInitPrefix++initChildRows (m+1))=
      some (tenthPostState (2^(m+1)-2) tenthPostTail) := by
  have H := init_positive_child_moves_965 m
  rw [←init_tenth_completed_literal] at H
  exact moves_append_checked H (init_tenth_post_moves (2^(m+1)-2))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_964

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_965
#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_967
