import LogicUnity.Lanes.AstraA6.InitEleventhRangePart16

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem eleventh_run_cert_all : ∀ i : Fin 68, eleventhRunCert i.val := by
  intro i
  fin_cases i
  · exact eleventh_run_cert_0
  · exact eleventh_run_cert_1
  · exact eleventh_run_cert_2
  · exact eleventh_run_cert_3
  · exact eleventh_run_cert_4
  · exact eleventh_run_cert_5
  · exact eleventh_run_cert_6
  · exact eleventh_run_cert_7
  · exact eleventh_run_cert_8
  · exact eleventh_run_cert_9
  · exact eleventh_run_cert_10
  · exact eleventh_run_cert_11
  · exact eleventh_run_cert_12
  · exact eleventh_run_cert_13
  · exact eleventh_run_cert_14
  · exact eleventh_run_cert_15
  · exact eleventh_run_cert_16
  · exact eleventh_run_cert_17
  · exact eleventh_run_cert_18
  · exact eleventh_run_cert_19
  · exact eleventh_run_cert_20
  · exact eleventh_run_cert_21
  · exact eleventh_run_cert_22
  · exact eleventh_run_cert_23
  · exact eleventh_run_cert_24
  · exact eleventh_run_cert_25
  · exact eleventh_run_cert_26
  · exact eleventh_run_cert_27
  · exact eleventh_run_cert_28
  · exact eleventh_run_cert_29
  · exact eleventh_run_cert_30
  · exact eleventh_run_cert_31
  · exact eleventh_run_cert_32
  · exact eleventh_run_cert_33
  · exact eleventh_run_cert_34
  · exact eleventh_run_cert_35
  · exact eleventh_run_cert_36
  · exact eleventh_run_cert_37
  · exact eleventh_run_cert_38
  · exact eleventh_run_cert_39
  · exact eleventh_run_cert_40
  · exact eleventh_run_cert_41
  · exact eleventh_run_cert_42
  · exact eleventh_run_cert_43
  · exact eleventh_run_cert_44
  · exact eleventh_run_cert_45
  · exact eleventh_run_cert_46

  · exact eleventh_run_cert_47
  · exact eleventh_run_cert_48
  · exact eleventh_run_cert_49
  · exact eleventh_run_cert_50
  · exact eleventh_run_cert_51
  · exact eleventh_run_cert_52
  · exact eleventh_run_cert_53
  · exact eleventh_run_cert_54
  · exact eleventh_run_cert_55
  · exact eleventh_run_cert_56
  · exact eleventh_run_cert_57
  · exact eleventh_run_cert_58
  · exact eleventh_run_cert_59
  · exact eleventh_run_cert_60
  · exact eleventh_run_cert_61
  · exact eleventh_run_cert_62
  · exact eleventh_run_cert_63
  · exact eleventh_run_cert_64
  · exact eleventh_run_cert_65
  · exact eleventh_run_cert_66
  · exact eleventh_run_cert_67

def eleventhRunState (n i : ℕ) : Pat :=
  seventhGapFrame n (eighthFill 0)++[mapRow (seventhGapMap n) (eleventhRunTerm i)]

theorem eleventh_run_start : eleventhRunTerm 0=eighthFillTerminal 0 := by decide

theorem init_eleventh_run_step (n i : ℕ) (hi : i<68) :
    Raw.case (eleventhRunState n i)=.M ∧
      M (eleventhRunState n i)=some (eleventhRunState n (i+1)) := by
  have C := eleventh_run_cert_all ⟨i,hi⟩
  unfold eleventhRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (seventhGapRef++eighthFill 0) (eleventhRunTerm i) (eleventhRunTerm (i+1)) :=
    ⟨fromEnd (eleventhRunTerm i).1 ((eleventhRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append ((locals_append_even seventh_gap_reference_local (eighth_fill_even 0)) _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_seven_frame_move n Q (fun j hj=>
    ⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [eleventhRunState] using W

theorem init_eleventh_run_moves (n i r : ℕ) (b : i+r≤68) :
    moves r (eleventhRunState n i)=some (eleventhRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_eleventh_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_eleventh_run_moves
