import LogicUnity.Lanes.AstraA6.InitTenthRangePart11

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private theorem tenth_run_cert_all : ∀ i : Fin 47, tenthRunCert i.val := by
  intro i
  fin_cases i
  · exact tenth_run_cert_0
  · exact tenth_run_cert_1
  · exact tenth_run_cert_2
  · exact tenth_run_cert_3
  · exact tenth_run_cert_4
  · exact tenth_run_cert_5
  · exact tenth_run_cert_6
  · exact tenth_run_cert_7
  · exact tenth_run_cert_8
  · exact tenth_run_cert_9
  · exact tenth_run_cert_10
  · exact tenth_run_cert_11
  · exact tenth_run_cert_12
  · exact tenth_run_cert_13
  · exact tenth_run_cert_14
  · exact tenth_run_cert_15
  · exact tenth_run_cert_16
  · exact tenth_run_cert_17
  · exact tenth_run_cert_18
  · exact tenth_run_cert_19
  · exact tenth_run_cert_20
  · exact tenth_run_cert_21
  · exact tenth_run_cert_22
  · exact tenth_run_cert_23
  · exact tenth_run_cert_24
  · exact tenth_run_cert_25
  · exact tenth_run_cert_26
  · exact tenth_run_cert_27
  · exact tenth_run_cert_28
  · exact tenth_run_cert_29
  · exact tenth_run_cert_30
  · exact tenth_run_cert_31
  · exact tenth_run_cert_32
  · exact tenth_run_cert_33
  · exact tenth_run_cert_34
  · exact tenth_run_cert_35
  · exact tenth_run_cert_36
  · exact tenth_run_cert_37
  · exact tenth_run_cert_38
  · exact tenth_run_cert_39
  · exact tenth_run_cert_40
  · exact tenth_run_cert_41
  · exact tenth_run_cert_42
  · exact tenth_run_cert_43
  · exact tenth_run_cert_44
  · exact tenth_run_cert_45
  · exact tenth_run_cert_46

def tenthRunState (n i : ℕ) : Pat :=
  seventhGapFrame n []++[mapRow (seventhGapMap n) (tenthRunTerm i)]

theorem tenth_run_start : tenthRunTerm 0=eighthSeed := by decide

theorem init_tenth_run_step (n i : ℕ) (hi : i<47) :
    Raw.case (tenthRunState n i)=.M ∧
      M (tenthRunState n i)=some (tenthRunState n (i+1)) := by
  have C := tenth_run_cert_all ⟨i,hi⟩
  unfold tenthRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (seventhGapRef) (tenthRunTerm i) (tenthRunTerm (i+1)) :=
    ⟨fromEnd (tenthRunTerm i).1 ((tenthRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append ((seventh_gap_reference_local) _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have e : seventhGapRef=seventhGapRef++[] := by rw [List.append_nil]
  have W := init_seven_frame_move n (Q.rebase e) (fun j hj=>
    (Q.rebase_safe e j).mpr ⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [tenthRunState] using W

theorem init_tenth_run_moves (n i r : ℕ) (b : i+r≤47) :
    moves r (tenthRunState n i)=some (tenthRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_tenth_run_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_tenth_run_moves
