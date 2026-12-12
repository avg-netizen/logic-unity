import LogicUnity.Lanes.AstraA6.InitSeventhRunCertificate
import LogicUnity.Lanes.AstraA6.InitTwoRangeAP

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_fast_cert_0 : seventhRunCert 0 := by
  let T := seventhRunTerm 0
  let S := seventhRunTerm 1
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := (List.range' 261 127++List.range' 389 127,127)
  have Te : T=(List.range' 389 126++List.range' 515 (126+1),126) := by decide +kernel
  have A : fromEnd T.1 (T.2+2)=514 := by decide +kernel
  have E : P.getD (514-1) ([],0)=D := by decide +kernel
  have HB : ∀ x∈D.1, x≤(if (1:ℕ)=0 then 389+126-1 else 515) := by decide +kernel
  have Q := ap_two_consecutive_ranges D.1 389 515 126 1
    (by decide) (by decide) (by decide) HB
  have same : D.1.map (fun x=>if x<389 then x else 515+(x-389))=S.1 := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by rw [Te]; simpa only [same] using Q
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,by decide +kernel,?_,?_,?_⟩
  · rw [kind_concat (by decide +kernel : P.length≠1)]
    decide +kernel
  · have Par : suitable S.1=false := by decide +kernel
    rw [Par]
    simp
  · decide +kernel


theorem seventh_run_fast_cert_1 : seventhRunCert 1 := by
  let T := seventhRunTerm 1
  let S := seventhRunTerm 2
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := (List.range' 133 127++List.range' 261 127,127)
  have Te : T=(List.range' 261 127++List.range' 515 (127+0),127) := by decide +kernel
  have A : fromEnd T.1 (T.2+2)=386 := by decide +kernel
  have E : P.getD (386-1) ([],0)=D := by decide +kernel
  have HB : ∀ x∈D.1, x≤(if (0:ℕ)=0 then 261+127-1 else 515) := by decide +kernel
  have Q := ap_two_consecutive_ranges D.1 261 515 127 0
    (by decide) (by decide) (by decide) HB
  have same : D.1.map (fun x=>if x<261 then x else 515+(x-261))=S.1 := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by rw [Te]; simpa only [same] using Q
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,by decide +kernel,?_,?_,?_⟩
  · rw [kind_concat (by decide +kernel : P.length≠1)]
    decide +kernel
  · have Par : suitable S.1=false := by decide +kernel
    rw [Par]
    simp
  · decide +kernel


theorem seventh_run_fast_cert_2 : seventhRunCert 2 := by
  let T := seventhRunTerm 2
  let S := seventhRunTerm 3
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := (List.range' 0 4++List.range' 5 10++List.range' 16 54++List.range' 71 59++List.range' 133 127,127)
  have Te : T=(List.range' 133 127++List.range' 515 (127+0),127) := by decide +kernel
  have A : fromEnd T.1 (T.2+2)=258 := by decide +kernel
  have E : P.getD (258-1) ([],0)=D := by decide +kernel
  have HB : ∀ x∈D.1, x≤(if (0:ℕ)=0 then 133+127-1 else 515) := by decide +kernel
  have Q := ap_two_consecutive_ranges D.1 133 515 127 0
    (by decide) (by decide) (by decide) HB
  have same : D.1.map (fun x=>if x<133 then x else 515+(x-133))=S.1 := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by rw [Te]; simpa only [same] using Q
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,by decide +kernel,?_,?_,?_⟩
  · rw [kind_concat (by decide +kernel : P.length≠1)]
    decide +kernel
  · have Par : suitable S.1=false := by decide +kernel
    rw [Par]
    simp
  · decide +kernel

private theorem seventh_fast_cases : ∀ i : Fin 3, seventhRunCert i.val := by
  intro i
  fin_cases i
  · exact seventh_run_fast_cert_0
  · exact seventh_run_fast_cert_1
  · exact seventh_run_fast_cert_2

theorem init_seventh_fast_step (n i : ℕ) (hi : i<3) :
    Raw.case (seventhRunState n i)=.M ∧
      M (seventhRunState n i)=some (seventhRunState n (i+1)) := by
  have C := seventh_fast_cases ⟨i,hi⟩
  unfold seventhRunCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (fifthGapRef++sixthFill 0) (seventhRunTerm i) (seventhRunTerm (i+1)) :=
    ⟨fromEnd (seventhRunTerm i).1 ((seventhRunTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append ((locals_append_even fifth_gap_reference_local (sixth_fill_even 0)) _ old hs) _
      · have same := List.mem_singleton.mp last
        subst z
        exact loc hs⟩
  have W := init_five_frame_move n Q (fun j hj=>⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)
  simpa only [seventhRunState] using W

theorem init_seventh_fast_moves (n i r : ℕ) (b : i+r≤3) :
    moves r (seventhRunState n i)=some (seventhRunState n (i+r)) := by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    have W := init_seventh_fast_step n i (by omega)
    have X := ih (i+1) (by omega)
    have E : i+1+r=i+(r+1) := by omega
    simp only [moves,W.1,if_true,W.2,Option.bind_some,X,E]

theorem init_positive_child_moves_three_five_two (m : ℕ) :
    moves 352 (firstInitPrefix++initChildRows (m+1))=
      some (seventhRunState (2^(m+1)-2) 3) := by
  have first := init_positive_child_moves_three_four_nine m
  rw [init_sixth_completed_frame,←seventh_run_start] at first
  exact moves_append_checked first (init_seventh_fast_moves _ 0 3 (by decide))

end LogicUnity.Lanes.AstraA6
#print axioms LogicUnity.Lanes.AstraA6.seventh_run_fast_cert_0
#print axioms LogicUnity.Lanes.AstraA6.seventh_run_fast_cert_1
#print axioms LogicUnity.Lanes.AstraA6.seventh_run_fast_cert_2

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_three_five_two
