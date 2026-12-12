import LogicUnity.Lanes.AstraA6.InitEighthRangePart6

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem eighth_run_cert_28 : eighthRunCert 28 := by
  let T := eighthRunTerm 28
  let S := eighthRunTerm 29
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 10++List.range' 133 24))),24)
  have A : fromEnd T.1 (T.2+2)=155 := by decide +kernel
  have E : P.getD (155-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 10) = some (List.range' 16 10) := by
    exact apEntry_old_run T.1 T.2 16 10 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 20) = some (List.range' 515 20) := by
    exact apEntry_lookup_run T.1 T.2 133 515 20
      ([]) ((List.range' 153 4++(List.range' 515 20++List.range' 639 4))) (List.range' 133 24) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 153 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 153 639 2
      (List.range' 133 20) ((List.range' 155 2++(List.range' 515 20++List.range' 639 4))) ((List.range' 133 24++List.range' 515 20)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 155 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 155 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+155-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 10++(List.range' 133 20++(List.range' 153 2++List.range' 155 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 10++(List.range' 515 20++(List.range' 639 2++List.range' 641 2))))) := by decide +kernel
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


theorem eighth_run_cert_29 : eighthRunCert 29 := by
  let T := eighthRunTerm 29
  let S := eighthRunTerm 30
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 9 4++List.range' 22 4),4)
  have A : fromEnd T.1 (T.2+2)=24 := by decide +kernel
  have E : P.getD (24-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 9 4) = some (List.range' 523 4) := by
    exact apEntry_lookup_run T.1 T.2 9 523 4
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 13 2++(List.range' 16 10++(List.range' 515 20++List.range' 639 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 10++List.range' 515 8)))) ((List.range' 527 8++List.range' 639 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 22 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 22 639 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 24 2++(List.range' 515 20++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 10++List.range' 515 20)))) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 24 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 24 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+24-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 9 4++(List.range' 22 2++List.range' 24 2)) := by decide +kernel
  have sx : S.1=(List.range' 523 4++(List.range' 639 2++List.range' 641 2)) := by decide +kernel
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


theorem eighth_run_cert_30 : eighthRunCert 30 := by
  let T := eighthRunTerm 30
  let S := eighthRunTerm 31
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 389 12++List.range' 515 12),12)
  have A : fromEnd T.1 (T.2+2)=525 := by decide +kernel
  have E : P.getD (525-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 12) = some (List.range' 389 12) := by
    exact apEntry_old_run T.1 T.2 389 12 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 8) = some (List.range' 515 8) := by
    exact apEntry_old_run T.1 T.2 515 8 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 523 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 523 639 2
      ([]) ((List.range' 525 2++List.range' 639 4)) (List.range' 523 4) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 525 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 525 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+525-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 12++(List.range' 515 8++(List.range' 523 2++List.range' 525 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 12++(List.range' 515 8++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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


theorem eighth_run_cert_31 : eighthRunCert 31 := by
  let T := eighthRunTerm 31
  let S := eighthRunTerm 32
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 261 12++List.range' 389 12),12)
  have A : fromEnd T.1 (T.2+2)=399 := by decide +kernel
  have E : P.getD (399-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 12) = some (List.range' 261 12) := by
    exact apEntry_old_run T.1 T.2 261 12 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 515 8) := by
    exact apEntry_lookup_run T.1 T.2 389 515 8
      ([]) ((List.range' 397 4++(List.range' 515 8++List.range' 639 4))) (List.range' 389 12) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 397 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 397 639 2
      (List.range' 389 8) ((List.range' 399 2++(List.range' 515 8++List.range' 639 4))) ((List.range' 389 12++List.range' 515 8)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 399 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 399 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+399-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 12++(List.range' 389 8++(List.range' 397 2++List.range' 399 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 12++(List.range' 515 8++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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
