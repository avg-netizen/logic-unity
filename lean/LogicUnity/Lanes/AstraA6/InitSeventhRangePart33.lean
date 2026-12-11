import LogicUnity.Lanes.AstraA6.InitSeventhRangePart32

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem seventh_run_range_cert_135 : seventhRunCert 135 := by
  let T := seventhRunTerm 135
  let S := seventhRunTerm 136
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 261 6++List.range' 389 6),6)
  have A : fromEnd T.1 (T.2+2)=393 := by decide +kernel
  have E : P.getD (393-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 6) = some (List.range' 261 6) := by
    exact apEntry_old_run T.1 T.2 261 6 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 389 581 3
      ([]) ((List.range' 392 3++(List.range' 581 3++List.range' 639 3))) (List.range' 389 6) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 392 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 392 639 1
      (List.range' 389 3) ((List.range' 393 2++(List.range' 581 3++List.range' 639 3))) ((List.range' 389 6++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 393 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 393 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+393-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 6++(List.range' 389 3++(List.range' 392 1++List.range' 393 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 6++(List.range' 581 3++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_136 : seventhRunCert 136 := by
  let T := seventhRunTerm 136
  let S := seventhRunTerm 137
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 133 6++List.range' 261 6),6)
  have A : fromEnd T.1 (T.2+2)=265 := by decide +kernel
  have E : P.getD (265-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 6) = some (List.range' 133 6) := by
    exact apEntry_old_run T.1 T.2 133 6 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 261 581 3
      ([]) ((List.range' 264 3++(List.range' 581 3++List.range' 639 3))) (List.range' 261 6) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 264 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 264 639 1
      (List.range' 261 3) ((List.range' 265 2++(List.range' 581 3++List.range' 639 3))) ((List.range' 261 6++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 265 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 265 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+265-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 6++(List.range' 261 3++(List.range' 264 1++List.range' 265 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 6++(List.range' 581 3++(List.range' 639 1++List.range' 640 2))) := by decide +kernel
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


theorem seventh_run_range_cert_137 : seventhRunCert 137 := by
  let T := seventhRunTerm 137
  let S := seventhRunTerm 138
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 2++List.range' 133 6)),6)
  have A : fromEnd T.1 (T.2+2)=137 := by decide +kernel
  have E : P.getD (137-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 2) = some (List.range' 5 2) := by
    exact apEntry_old_run T.1 T.2 5 2 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 133 581 3
      ([]) ((List.range' 136 3++(List.range' 581 3++List.range' 639 3))) (List.range' 133 6) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 136 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 136 639 1
      (List.range' 133 3) ((List.range' 137 2++(List.range' 581 3++List.range' 639 3))) ((List.range' 133 6++List.range' 581 3)) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 137 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 137 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+137-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 2++(List.range' 133 3++(List.range' 136 1++List.range' 137 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 2++(List.range' 581 3++(List.range' 639 1++List.range' 640 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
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


theorem seventh_run_range_cert_138 : seventhRunCert 138 := by
  let T := seventhRunTerm 138
  let S := seventhRunTerm 139
  let P := fifthGapRef++sixthFill 0
  let D : Row × ℕ := ((List.range' 0 4++List.range' 5 2),3)
  have A : fromEnd T.1 (T.2+2)=5 := by decide +kernel
  have E : P.getD (5-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 3) = some (List.range' 581 3) := by
    exact apEntry_lookup_run T.1 T.2 0 581 3
      ([]) (([3]++(List.range' 5 2++(List.range' 581 3++List.range' 639 3)))) ((List.range' 0 4++List.range' 5 2)) (List.range' 639 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 3 1) = some (List.range' 639 1) := by
    exact apEntry_lookup_run T.1 T.2 3 639 1
      (List.range' 0 3) ((List.range' 5 2++(List.range' 581 3++List.range' 639 3))) ((List.range' 0 4++(List.range' 5 2++List.range' 581 3))) (List.range' 640 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 5 2) = some (List.range' 640 2) := by
    have H := apEntry_new_run T.1 T.2 5 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+5-fromEnd T.1 (T.2+2)=640 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 3++(List.range' 3 1++List.range' 5 2)) := by decide +kernel
  have sx : S.1=(List.range' 581 3++(List.range' 639 1++List.range' 640 2)) := by decide +kernel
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
