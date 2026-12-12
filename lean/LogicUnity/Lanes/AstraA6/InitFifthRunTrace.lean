import LogicUnity.Lanes.AstraA6.InitFifthRunPart5

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem fifth_run_cert : ∀ i : Fin 23, fifthRunCert i.val := by
  intro i
  fin_cases i
  · exact fifth_run_cert_0
  · exact fifth_run_cert_1
  · exact fifth_run_cert_2
  · exact fifth_run_cert_3
  · exact fifth_run_cert_4
  · exact fifth_run_cert_5
  · exact fifth_run_cert_6
  · exact fifth_run_cert_7
  · exact fifth_run_cert_8
  · exact fifth_run_cert_9
  · exact fifth_run_cert_10
  · exact fifth_run_cert_11
  · exact fifth_run_cert_12
  · exact fifth_run_cert_13
  · exact fifth_run_cert_14
  · exact fifth_run_cert_15
  · exact fifth_run_cert_16
  · exact fifth_run_cert_17
  · exact fifth_run_cert_18
  · exact fifth_run_cert_19
  · exact fifth_run_cert_20
  · exact fifth_run_cert_21
  · exact fifth_run_cert_22

theorem init_fifth_run_step (n i : ℕ) (hi : i<23) :
    Raw.case (fifthRunState n i)=.M ∧
      M (fifthRunState n i)=some (fifthRunState n (i+1)) := by
  have C := fifth_run_cert ⟨i,hi⟩
  unfold fifthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (fourthGapRef++[]) (fifthRunTerm i) (fifthRunTerm (i+1)) :=
    ⟨fromEnd (fifthRunTerm i).1 ((fifthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (fourth_gap_reference_local _ (by simpa using old) hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_four_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [fifthRunState] using W

theorem init_fifth_run_moves (n i r : ℕ) (b : i+r≤23) :
    moves r (fifthRunState n i)=some (fifthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_fifth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_two_five_five (m : ℕ) :
    moves 255 (firstInitPrefix++initChildRows (m+1))=
      some (fifthRunState (2^(m+1)-2) 23) := by
  have first := init_positive_child_moves_two_three_two m
  rw [init_fifth_frame,←fifth_run_start] at first
  exact moves_append_checked first (init_fifth_run_moves _ 0 23 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_two_five_five
