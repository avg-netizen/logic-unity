import LogicUnity.Lanes.AstraA6.InitSeventhRangePart20

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_87 : seventhRunCert 87 := by
  let T := seventhRunTerm 87
  let S := seventhRunTerm 88
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++List.range' 133 53))),53)
  have A : fromEnd T.1 (T.2+2)=184 := by decide +kernel
  have E : P.getD (184-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 39) = some (List.range' 16 39) := by
    exact apEntry_old_run T.1 T.2 16 39 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 50) = some (List.range' 581 50) := by
    exact apEntry_lookup_run T.1 T.2 133 581 50
      ([]) ((List.range' 183 3++(List.range' 581 50++List.range' 639 3))) (List.range' 133 53) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 183 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 183 639 1
      (List.range' 133 50) ((List.range' 184 2++(List.range' 581 50++List.range' 639 3))) ((List.range' 133 53++List.range' 581 50)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 184 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 184 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+184-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 133 50++(List.range' 183 1++List.range' 184 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 581 50++(List.range' 639 1++List.range' 640 2))))) := by decide +kernel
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


theorem seventh_run_range_cert_88 : seventhRunCert 88 := by
  let T := seventhRunTerm 88
  let S := seventhRunTerm 89
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 44 3++List.range' 52 3),3)
  have A : fromEnd T.1 (T.2+2)=53 := by decide +kernel
  have E : P.getD (53-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 44 3) = some (List.range' 623 3) := by
    exact apEntry_lookup_run T.1 T.2 44 623 3
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 47 8++(List.range' 581 50++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++List.range' 581 42)))) ((List.range' 626 5++List.range' 639 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 52 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 52 639 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 53 2++(List.range' 581 50++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++List.range' 581 50)))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 53 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 53 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+53-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 44 3++(List.range' 52 1++List.range' 53 2)) := by decide +kernel
  have sx : S.1=(List.range' 623 3++(List.range' 639 1++List.range' 640 2)) := by decide +kernel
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


theorem seventh_run_range_cert_89 : seventhRunCert 89 := by
  let T := seventhRunTerm 89
  let S := seventhRunTerm 90
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 389 111++List.range' 515 111),111)
  have A : fromEnd T.1 (T.2+2)=624 := by decide +kernel
  have E : P.getD (624-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 111) = some (List.range' 389 111) := by
    exact apEntry_old_run T.1 T.2 389 111 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 108) = some (List.range' 515 108) := by
    exact apEntry_old_run T.1 T.2 515 108 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 623 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 623 639 1
      ([]) ((List.range' 624 2++List.range' 639 3)) (List.range' 623 3) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 624 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 624 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+624-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 111++(List.range' 515 108++(List.range' 623 1++List.range' 624 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 111++(List.range' 515 108++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_90 : seventhRunCert 90 := by
  let T := seventhRunTerm 90
  let S := seventhRunTerm 91
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 111++List.range' 389 111),111)
  have A : fromEnd T.1 (T.2+2)=498 := by decide +kernel
  have E : P.getD (498-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 111) = some (List.range' 261 111) := by
    exact apEntry_old_run T.1 T.2 261 111 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 108) = some (List.range' 515 108) := by
    exact apEntry_lookup_run T.1 T.2 389 515 108
      ([]) ((List.range' 497 3++(List.range' 515 108++List.range' 639 3))) (List.range' 389 111) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 497 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 497 639 1
      (List.range' 389 108) ((List.range' 498 2++(List.range' 515 108++List.range' 639 3))) ((List.range' 389 111++List.range' 515 108)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 498 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 498 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+498-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 111++(List.range' 389 108++(List.range' 497 1++List.range' 498 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 111++(List.range' 515 108++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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
