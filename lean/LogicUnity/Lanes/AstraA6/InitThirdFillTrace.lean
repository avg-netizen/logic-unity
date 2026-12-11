import LogicUnity.Lanes.AstraA6.InitThirdFillPart5

/-! Exact consecutive singleton moves after the third full completion.
Only the finite reference chart is evaluated; relocation is symbolic. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

private theorem filled_body_local : LocallyStable (thirdGapRef++thirdFill 0) :=
  locals_append_even (by decide : ∀ z∈thirdGapRef, suitable z.1=true → Local thirdGapRef z)
    (fun z hz=>third_fill_even 0 z hz)

private theorem fill_cert : ∀ i : Fin 46, fillCert i.val := by
  intro i
  fin_cases i
  · exact fill_cert_0
  · exact fill_cert_1
  · exact fill_cert_2
  · exact fill_cert_3
  · exact fill_cert_4
  · exact fill_cert_5
  · exact fill_cert_6
  · exact fill_cert_7
  · exact fill_cert_8
  · exact fill_cert_9
  · exact fill_cert_10
  · exact fill_cert_11
  · exact fill_cert_12
  · exact fill_cert_13
  · exact fill_cert_14
  · exact fill_cert_15
  · exact fill_cert_16
  · exact fill_cert_17
  · exact fill_cert_18
  · exact fill_cert_19
  · exact fill_cert_20
  · exact fill_cert_21
  · exact fill_cert_22
  · exact fill_cert_23
  · exact fill_cert_24
  · exact fill_cert_25
  · exact fill_cert_26
  · exact fill_cert_27
  · exact fill_cert_28
  · exact fill_cert_29
  · exact fill_cert_30
  · exact fill_cert_31
  · exact fill_cert_32
  · exact fill_cert_33
  · exact fill_cert_34
  · exact fill_cert_35
  · exact fill_cert_36
  · exact fill_cert_37
  · exact fill_cert_38
  · exact fill_cert_39
  · exact fill_cert_40
  · exact fill_cert_41
  · exact fill_cert_42
  · exact fill_cert_43
  · exact fill_cert_44
  · exact fill_cert_45


theorem init_third_fill_step (n i : ℕ) (hi : i<46) :
    Raw.case (initThirdFillState n i)=.M ∧
      M (initThirdFillState n i)=some (initThirdFillState n (i+1)) := by
  have C := fill_cert ⟨i,hi⟩
  unfold fillCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (thirdGapRef++thirdFill 0) (fillTerm i) (fillTerm (i+1)) :=
    ⟨fromEnd (fillTerm i).1 ((fillTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (filled_body_local _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_three_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [initThirdFillState] using W

theorem init_third_fill_moves (n i r : ℕ) (b : i+r≤46) :
    moves r (initThirdFillState n i)=some (initThirdFillState n (i+r)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have W := init_third_fill_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_onefourthree (m : ℕ) :
    moves 143 (firstInitPrefix++initChildRows (m+1))=
      some (initThirdFillState (2^(m+1)-2) 46) := by
  have first := init_positive_child_moves_ninetyseven m
  rw [init_third_completed_frame,←fill_start] at first
  exact moves_append_checked first (init_third_fill_moves _ 0 46 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_onefourthree
