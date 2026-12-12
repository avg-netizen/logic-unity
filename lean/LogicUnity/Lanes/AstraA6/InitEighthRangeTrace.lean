import LogicUnity.Lanes.AstraA6.InitEighthRangePart9

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem eighth_run_cert_all : ∀ i : Fin 39, eighthRunCert i.val := by
  intro i
  fin_cases i
  · exact eighth_run_cert_0
  · exact eighth_run_cert_1
  · exact eighth_run_cert_2
  · exact eighth_run_cert_3
  · exact eighth_run_cert_4
  · exact eighth_run_cert_5
  · exact eighth_run_cert_6
  · exact eighth_run_cert_7
  · exact eighth_run_cert_8
  · exact eighth_run_cert_9
  · exact eighth_run_cert_10
  · exact eighth_run_cert_11
  · exact eighth_run_cert_12
  · exact eighth_run_cert_13
  · exact eighth_run_cert_14
  · exact eighth_run_cert_15
  · exact eighth_run_cert_16
  · exact eighth_run_cert_17
  · exact eighth_run_cert_18
  · exact eighth_run_cert_19
  · exact eighth_run_cert_20
  · exact eighth_run_cert_21
  · exact eighth_run_cert_22
  · exact eighth_run_cert_23
  · exact eighth_run_cert_24
  · exact eighth_run_cert_25
  · exact eighth_run_cert_26
  · exact eighth_run_cert_27
  · exact eighth_run_cert_28
  · exact eighth_run_cert_29
  · exact eighth_run_cert_30
  · exact eighth_run_cert_31
  · exact eighth_run_cert_32
  · exact eighth_run_cert_33
  · exact eighth_run_cert_34
  · exact eighth_run_cert_35
  · exact eighth_run_cert_36
  · exact eighth_run_cert_37
  · exact eighth_run_cert_38

def eighthRunState (n i : ℕ) : Pat :=
  sixthGapFrame n []++[mapRow (sixthGapMap n) (eighthRunTerm i)]

theorem eighth_run_start : eighthRunTerm 0=seventhSeed := by decide

theorem init_eighth_run_step (n i : ℕ) (hi : i<39) :
    Raw.case (eighthRunState n i)=.M ∧
      M (eighthRunState n i)=some (eighthRunState n (i+1)) := by
  have C := eighth_run_cert_all ⟨i,hi⟩
  unfold eighthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (sixthGapRef++[]) (eighthRunTerm i) (eighthRunTerm (i+1)) :=
    ⟨fromEnd (eighthRunTerm i).1 ((eighthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append ((sixth_gap_reference_local) _ (by simpa only [List.append_nil] using old) hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_six_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [eighthRunState] using W

theorem init_eighth_run_moves (n i r : ℕ) (b : i+r≤39) :
    moves r (eighthRunState n i)=some (eighthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_eighth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_eighth_run_moves
