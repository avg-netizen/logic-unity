import LogicUnity.Lanes.AstraA6.InitTwelfthRangePart17

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem twelfth_run_cert_all : ∀ i : Fin 70, twelfthRunCert i.val := by
  intro i
  fin_cases i
  · exact twelfth_run_cert_0
  · exact twelfth_run_cert_1
  · exact twelfth_run_cert_2
  · exact twelfth_run_cert_3
  · exact twelfth_run_cert_4
  · exact twelfth_run_cert_5
  · exact twelfth_run_cert_6
  · exact twelfth_run_cert_7
  · exact twelfth_run_cert_8
  · exact twelfth_run_cert_9
  · exact twelfth_run_cert_10
  · exact twelfth_run_cert_11
  · exact twelfth_run_cert_12
  · exact twelfth_run_cert_13
  · exact twelfth_run_cert_14
  · exact twelfth_run_cert_15
  · exact twelfth_run_cert_16
  · exact twelfth_run_cert_17
  · exact twelfth_run_cert_18
  · exact twelfth_run_cert_19
  · exact twelfth_run_cert_20
  · exact twelfth_run_cert_21
  · exact twelfth_run_cert_22
  · exact twelfth_run_cert_23
  · exact twelfth_run_cert_24
  · exact twelfth_run_cert_25
  · exact twelfth_run_cert_26
  · exact twelfth_run_cert_27
  · exact twelfth_run_cert_28
  · exact twelfth_run_cert_29
  · exact twelfth_run_cert_30
  · exact twelfth_run_cert_31
  · exact twelfth_run_cert_32
  · exact twelfth_run_cert_33
  · exact twelfth_run_cert_34
  · exact twelfth_run_cert_35
  · exact twelfth_run_cert_36
  · exact twelfth_run_cert_37
  · exact twelfth_run_cert_38
  · exact twelfth_run_cert_39
  · exact twelfth_run_cert_40
  · exact twelfth_run_cert_41
  · exact twelfth_run_cert_42
  · exact twelfth_run_cert_43
  · exact twelfth_run_cert_44
  · exact twelfth_run_cert_45
  · exact twelfth_run_cert_46

  · exact twelfth_run_cert_47
  · exact twelfth_run_cert_48
  · exact twelfth_run_cert_49
  · exact twelfth_run_cert_50
  · exact twelfth_run_cert_51
  · exact twelfth_run_cert_52
  · exact twelfth_run_cert_53
  · exact twelfth_run_cert_54
  · exact twelfth_run_cert_55
  · exact twelfth_run_cert_56
  · exact twelfth_run_cert_57
  · exact twelfth_run_cert_58
  · exact twelfth_run_cert_59
  · exact twelfth_run_cert_60
  · exact twelfth_run_cert_61
  · exact twelfth_run_cert_62
  · exact twelfth_run_cert_63
  · exact twelfth_run_cert_64
  · exact twelfth_run_cert_65
  · exact twelfth_run_cert_66
  · exact twelfth_run_cert_67

  · exact twelfth_run_cert_68
  · exact twelfth_run_cert_69

def twelfthRunState (n i : ℕ) : Pat :=
  seventhGapFrame n (eighthFill 0++[initNinthFive 0])++[mapRow (seventhGapMap n) (twelfthRunTerm i)]

theorem twelfth_run_start : twelfthRunTerm 0=initNinthSix 0 := by decide

theorem init_twelfth_run_step (n i : ℕ) (hi : i<70) :
    Raw.case (twelfthRunState n i)=.M ∧
      M (twelfthRunState n i)=some (twelfthRunState n (i+1)) := by
  have C := twelfth_run_cert_all ⟨i,hi⟩
  unfold twelfthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (seventhGapRef++(eighthFill 0++[initNinthFive 0])) (twelfthRunTerm i) (twelfthRunTerm (i+1)) :=
    ⟨fromEnd (twelfthRunTerm i).1 ((twelfthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · have L : LocallyStable (seventhGapRef++(eighthFill 0++[initNinthFive 0])) := by
          intro r hr h
          rw [←List.append_assoc] at hr ⊢
          rcases List.mem_append.mp hr with left|right
          · exact local_append ((locals_append_even seventh_gap_reference_local (eighth_fill_even 0)) _ left h) _
          · obtain rfl := List.mem_singleton.mp right
            decide +kernel
        exact local_append (L _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_seven_frame_move n Q (fun j hj=>
    ⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [twelfthRunState] using W

theorem init_twelfth_run_moves (n i r : ℕ) (b : i+r≤70) :
    moves r (twelfthRunState n i)=some (twelfthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_twelfth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_twelfth_run_moves
