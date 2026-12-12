import LogicUnity.Lanes.AstraA6.InitSeventhRangePart14

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_63 : seventhRunCert 63 := by
  let T := seventhRunTerm 63
  let S := seventhRunTerm 64
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 4++(List.range' 68 2++List.range' 71 6))),8)
  have A : fromEnd T.1 (T.2+2)=75 := by decide +kernel
  have E : P.getD (75-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 515 4) := by
    exact apEntry_lookup_run T.1 T.2 0 515 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 6++(List.range' 515 69++List.range' 637 5))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 6)))) ((List.range' 519 65++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 4) = some (List.range' 519 4) := by
    exact apEntry_lookup_run T.1 T.2 5 519 4
      (List.range' 0 4) ((List.range' 9 6++(List.range' 16 54++(List.range' 71 6++(List.range' 515 69++List.range' 637 5))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 515 4))))) ((List.range' 523 61++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 581 2) := by
    exact apEntry_lookup_run T.1 T.2 68 581 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 6++(List.range' 515 69++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 515 66))))) (([583]++List.range' 637 5))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 1) = some (List.range' 583 1) := by
    exact apEntry_lookup_run T.1 T.2 71 583 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 72 5++(List.range' 515 69++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 515 68))))) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 72 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 72 637 3
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++[71])))) ((List.range' 75 2++(List.range' 515 69++List.range' 637 5))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 6++List.range' 515 69))))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 75 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 75 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+75-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 4++(List.range' 68 2++(List.range' 71 1++(List.range' 72 3++List.range' 75 2))))) := by decide +kernel
  have sx : S.1=(List.range' 515 4++(List.range' 519 4++(List.range' 581 2++(List.range' 583 1++(List.range' 637 3++List.range' 640 2))))) := by decide +kernel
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


theorem seventh_run_range_cert_64 : seventhRunCert 64 := by
  let T := seventhRunTerm 64
  let S := seventhRunTerm 65
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 8++List.range' 515 8),8)
  have A : fromEnd T.1 (T.2+2)=521 := by decide +kernel
  have E : P.getD (521-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 389 8) := by
    exact apEntry_old_run T.1 T.2 389 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 515 581 3
      ([]) ((List.range' 518 5++(List.range' 581 3++List.range' 637 5))) (List.range' 515 8) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 518 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 518 637 3
      (List.range' 515 3) ((List.range' 521 2++(List.range' 581 3++List.range' 637 5))) ((List.range' 515 8++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 521 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 521 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+521-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 8++(List.range' 515 3++(List.range' 518 3++List.range' 521 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 8++(List.range' 581 3++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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


theorem seventh_run_range_cert_65 : seventhRunCert 65 := by
  let T := seventhRunTerm 65
  let S := seventhRunTerm 66
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 8++List.range' 389 8),8)
  have A : fromEnd T.1 (T.2+2)=395 := by decide +kernel
  have E : P.getD (395-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 261 8) := by
    exact apEntry_old_run T.1 T.2 261 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 389 581 3
      ([]) ((List.range' 392 5++(List.range' 581 3++List.range' 637 5))) (List.range' 389 8) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 392 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 392 637 3
      (List.range' 389 3) ((List.range' 395 2++(List.range' 581 3++List.range' 637 5))) ((List.range' 389 8++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 395 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 395 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+395-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 8++(List.range' 389 3++(List.range' 392 3++List.range' 395 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 8++(List.range' 581 3++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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


theorem seventh_run_range_cert_66 : seventhRunCert 66 := by
  let T := seventhRunTerm 66
  let S := seventhRunTerm 67
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 8++List.range' 261 8),8)
  have A : fromEnd T.1 (T.2+2)=267 := by decide +kernel
  have E : P.getD (267-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 133 8) := by
    exact apEntry_old_run T.1 T.2 133 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 261 581 3
      ([]) ((List.range' 264 5++(List.range' 581 3++List.range' 637 5))) (List.range' 261 8) (List.range' 637 5)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 264 3) = some (List.range' 637 3) := by
    exact apEntry_lookup_run T.1 T.2 264 637 3
      (List.range' 261 3) ((List.range' 267 2++(List.range' 581 3++List.range' 637 5))) ((List.range' 261 8++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 267 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 267 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+267-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 8++(List.range' 261 3++(List.range' 264 3++List.range' 267 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 8++(List.range' 581 3++(List.range' 637 3++List.range' 640 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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
