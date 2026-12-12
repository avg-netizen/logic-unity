import LogicUnity.Lanes.AstraA6.InitNinthRangePart0

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ninth_run_cert_4 : ninthRunCert 4 := by
  let T := ninthRunTerm 4
  let S := ninthRunTerm 5
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 45++(List.range' 68 2++List.range' 71 57)))),59)
  have A : fromEnd T.1 (T.2+2)=126 := by decide +kernel
  have E : P.getD (126-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 639 4) := by
    exact apEntry_lookup_run T.1 T.2 0 639 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 639 125)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 57)))) (List.range' 643 121)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 643 10) := by
    exact apEntry_lookup_run T.1 T.2 5 643 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 57++List.range' 639 125))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 639 4))))) (List.range' 653 111)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 45) = some (List.range' 653 45) := by
    exact apEntry_lookup_run T.1 T.2 16 653 45
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 61 9++(List.range' 71 57++List.range' 639 125))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 639 14))))) (List.range' 698 66)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 705 2) := by
    exact apEntry_lookup_run T.1 T.2 68 705 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 57++List.range' 639 125)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 639 66))))) (List.range' 707 57)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 55) = some (List.range' 707 55) := by
    exact apEntry_lookup_run T.1 T.2 71 707 55
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 126 2++List.range' 639 125)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 57++List.range' 639 68))))) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 126 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 126 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+126-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 45++(List.range' 68 2++(List.range' 71 55++List.range' 126 2))))) := by decide +kernel
  have sx : S.1=(List.range' 639 4++(List.range' 643 10++(List.range' 653 45++(List.range' 705 2++(List.range' 707 55++List.range' 762 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem ninth_run_cert_5 : ninthRunCert 5 := by
  let T := ninthRunTerm 5
  let S := ninthRunTerm 6
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 515 59++List.range' 639 59),59)
  have A : fromEnd T.1 (T.2+2)=696 := by decide +kernel
  have E : P.getD (696-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 59) = some (List.range' 515 59) := by
    exact apEntry_old_run T.1 T.2 515 59 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 57) = some (List.range' 705 57) := by
    exact apEntry_lookup_run T.1 T.2 639 705 57
      ([]) ((List.range' 696 2++List.range' 705 59)) (List.range' 639 59) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 696 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 696 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+696-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 59++(List.range' 639 57++List.range' 696 2)) := by decide +kernel
  have sx : S.1=(List.range' 515 59++(List.range' 705 57++List.range' 762 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem ninth_run_cert_6 : ninthRunCert 6 := by
  let T := ninthRunTerm 6
  let S := ninthRunTerm 7
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 389 59++List.range' 515 59),59)
  have A : fromEnd T.1 (T.2+2)=572 := by decide +kernel
  have E : P.getD (572-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 59) = some (List.range' 389 59) := by
    exact apEntry_old_run T.1 T.2 389 59 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 57) = some (List.range' 705 57) := by
    exact apEntry_lookup_run T.1 T.2 515 705 57
      ([]) ((List.range' 572 2++List.range' 705 59)) (List.range' 515 59) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 572 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 572 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+572-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 59++(List.range' 515 57++List.range' 572 2)) := by decide +kernel
  have sx : S.1=(List.range' 389 59++(List.range' 705 57++List.range' 762 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem ninth_run_cert_7 : ninthRunCert 7 := by
  let T := ninthRunTerm 7
  let S := ninthRunTerm 8
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 261 59++List.range' 389 59),59)
  have A : fromEnd T.1 (T.2+2)=446 := by decide +kernel
  have E : P.getD (446-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 59) = some (List.range' 261 59) := by
    exact apEntry_old_run T.1 T.2 261 59 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 57) = some (List.range' 705 57) := by
    exact apEntry_lookup_run T.1 T.2 389 705 57
      ([]) ((List.range' 446 2++List.range' 705 59)) (List.range' 389 59) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 446 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 446 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+446-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 59++(List.range' 389 57++List.range' 446 2)) := by decide +kernel
  have sx : S.1=(List.range' 261 59++(List.range' 705 57++List.range' 762 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel

end LogicUnity.Lanes.AstraA6
