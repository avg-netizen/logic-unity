import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart29

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_120 : thirteenthRunCert 120 := by
  let T := thirteenthRunTerm 120
  let S := thirteenthRunTerm 121
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 25++List.range' 761 25),25)
  have A : fromEnd T.1 (T.2+2)=784 := by decide +kernel
  have E : P.getD (784-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 25) = some (List.range' 639 25) := by
    exact apEntry_old_run T.1 T.2 639 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 761 827 20
      ([]) ((List.range' 781 5++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) (List.range' 761 25) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 781 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 781 877 2
      (List.range' 761 20) ((List.range' 783 3++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 761 25++List.range' 827 20)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 783 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 783 883 1
      (List.range' 761 22) ((List.range' 784 2++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 761 25++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 784 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 784 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+784-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 25++(List.range' 761 20++(List.range' 781 2++(List.range' 783 1++List.range' 784 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 25++(List.range' 827 20++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem thirteenth_run_cert_121 : thirteenthRunCert 121 := by
  let T := thirteenthRunTerm 121
  let S := thirteenthRunTerm 122
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 25++List.range' 639 25),25)
  have A : fromEnd T.1 (T.2+2)=662 := by decide +kernel
  have E : P.getD (662-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 25) = some (List.range' 515 25) := by
    exact apEntry_old_run T.1 T.2 515 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 639 827 20
      ([]) ((List.range' 659 5++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 25) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 659 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 659 877 2
      (List.range' 639 20) ((List.range' 661 3++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 25++List.range' 827 20)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 661 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 661 883 1
      (List.range' 639 22) ((List.range' 662 2++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 25++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 662 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 662 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+662-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 25++(List.range' 639 20++(List.range' 659 2++(List.range' 661 1++List.range' 662 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 25++(List.range' 827 20++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem thirteenth_run_cert_122 : thirteenthRunCert 122 := by
  let T := thirteenthRunTerm 122
  let S := thirteenthRunTerm 123
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 25++List.range' 515 25),25)
  have A : fromEnd T.1 (T.2+2)=538 := by decide +kernel
  have E : P.getD (538-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 25) = some (List.range' 389 25) := by
    exact apEntry_old_run T.1 T.2 389 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 515 827 20
      ([]) ((List.range' 535 5++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 25) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 535 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 535 877 2
      (List.range' 515 20) ((List.range' 537 3++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 25++List.range' 827 20)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 537 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 537 883 1
      (List.range' 515 22) ((List.range' 538 2++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 25++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 538 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 538 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+538-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 25++(List.range' 515 20++(List.range' 535 2++(List.range' 537 1++List.range' 538 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 25++(List.range' 827 20++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem thirteenth_run_cert_123 : thirteenthRunCert 123 := by
  let T := thirteenthRunTerm 123
  let S := thirteenthRunTerm 124
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 25++List.range' 389 25),25)
  have A : fromEnd T.1 (T.2+2)=412 := by decide +kernel
  have E : P.getD (412-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 25) = some (List.range' 261 25) := by
    exact apEntry_old_run T.1 T.2 261 25 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 389 827 20
      ([]) ((List.range' 409 5++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 25) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 409 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 409 877 2
      (List.range' 389 20) ((List.range' 411 3++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 25++List.range' 827 20)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 411 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 411 883 1
      (List.range' 389 22) ((List.range' 412 2++(List.range' 827 20++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 25++(List.range' 827 20++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 412 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 412 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+412-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 25++(List.range' 389 20++(List.range' 409 2++(List.range' 411 1++List.range' 412 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 25++(List.range' 827 20++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel

end LogicUnity.Lanes.AstraA6
