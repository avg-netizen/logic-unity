import LogicUnity.Lanes.AstraA6.InitSeventhFastPrelude
import LogicUnity.Lanes.AstraA6.InitRangeAPCertificate

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_3 : seventhRunCert 3 := by
  let T := seventhRunTerm 3
  let S := seventhRunTerm 4
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 47++(List.range' 68 2++List.range' 71 59)))),61)
  have A : fromEnd T.1 (T.2+2)=128 := by decide +kernel
  have E : P.getD (128-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 59++List.range' 515 127)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 59)))) (List.range' 519 123)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 519 10) := by
    exact apEntry_lookup_run T.1 T.2 5 519 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 59++List.range' 515 127))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 59++List.range' 515 4))))) (List.range' 529 113)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 47) = some (List.range' 529 47) := by
    exact apEntry_lookup_run T.1 T.2 16 529 47
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 63 7++(List.range' 71 59++List.range' 515 127))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 59++List.range' 515 14))))) (List.range' 576 66)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 59++List.range' 515 127)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 59++List.range' 515 66))))) (List.range' 583 59)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 57) = some (List.range' 583 57) := by
    exact apEntry_lookup_run T.1 T.2 71 583 57
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 128 2++List.range' 515 127)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 59++List.range' 515 68))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 128 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 128 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+128-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 47++(List.range' 68 2++(List.range' 71 57++List.range' 128 2))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 10++(List.range' 529 47++(List.range' 581 2++(List.range' 583 57++List.range' 640 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem seventh_run_range_cert_4 : seventhRunCert 4 := by
  let T := seventhRunTerm 4
  let S := seventhRunTerm 5
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 61++List.range' 515 61),61)
  have A : fromEnd T.1 (T.2+2)=574 := by decide +kernel
  have E : P.getD (574-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 61) = some (List.range' 389 61) := by
    exact apEntry_old_run T.1 T.2 389 61 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 59) = some (List.range' 581 59) := by
    exact apEntry_lookup_run T.1 T.2 515 581 59
      ([]) ((List.range' 574 2++List.range' 581 61)) (List.range' 515 61) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 574 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 574 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+574-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 61++(List.range' 515 59++List.range' 574 2)) := by decide +kernel
  have sx : S.1=(List.range' 389 61++(List.range' 581 59++List.range' 640 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem seventh_run_range_cert_5 : seventhRunCert 5 := by
  let T := seventhRunTerm 5
  let S := seventhRunTerm 6
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 61++List.range' 389 61),61)
  have A : fromEnd T.1 (T.2+2)=448 := by decide +kernel
  have E : P.getD (448-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 61) = some (List.range' 261 61) := by
    exact apEntry_old_run T.1 T.2 261 61 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 59) = some (List.range' 581 59) := by
    exact apEntry_lookup_run T.1 T.2 389 581 59
      ([]) ((List.range' 448 2++List.range' 581 61)) (List.range' 389 61) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 448 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 448 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+448-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 61++(List.range' 389 59++List.range' 448 2)) := by decide +kernel
  have sx : S.1=(List.range' 261 61++(List.range' 581 59++List.range' 640 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem seventh_run_range_cert_6 : seventhRunCert 6 := by
  let T := seventhRunTerm 6
  let S := seventhRunTerm 7
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 61++List.range' 261 61),61)
  have A : fromEnd T.1 (T.2+2)=320 := by decide +kernel
  have E : P.getD (320-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 61) = some (List.range' 133 61) := by
    exact apEntry_old_run T.1 T.2 133 61 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 59) = some (List.range' 581 59) := by
    exact apEntry_lookup_run T.1 T.2 261 581 59
      ([]) ((List.range' 320 2++List.range' 581 61)) (List.range' 261 61) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 320 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 320 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+320-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 61++(List.range' 261 59++List.range' 320 2)) := by decide +kernel
  have sx : S.1=(List.range' 133 61++(List.range' 581 59++List.range' 640 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel

end LogicUnity.Lanes.AstraA6
