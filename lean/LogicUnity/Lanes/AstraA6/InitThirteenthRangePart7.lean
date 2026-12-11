import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart6

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_28 : thirteenthRunCert 28 := by
  let T := thirteenthRunTerm 28
  let S := thirteenthRunTerm 29
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 104++List.range' 761 104),104)
  have A : fromEnd T.1 (T.2+2)=863 := by decide +kernel
  have E : P.getD (863-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 104) = some (List.range' 639 104) := by
    exact apEntry_old_run T.1 T.2 639 104 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 98) = some (List.range' 761 98) := by
    exact apEntry_old_run T.1 T.2 761 98 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 859 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 859 877 2
      ([]) ((List.range' 861 4++(List.range' 877 2++List.range' 882 4))) (List.range' 859 6) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 861 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 861 882 2
      (List.range' 859 2) ((List.range' 863 2++(List.range' 877 2++List.range' 882 4))) ((List.range' 859 6++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 863 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 863 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+863-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 104++(List.range' 761 98++(List.range' 859 2++(List.range' 861 2++List.range' 863 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 104++(List.range' 761 98++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_29 : thirteenthRunCert 29 := by
  let T := thirteenthRunTerm 29
  let S := thirteenthRunTerm 30
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 104++List.range' 639 104),104)
  have A : fromEnd T.1 (T.2+2)=741 := by decide +kernel
  have E : P.getD (741-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 104) = some (List.range' 515 104) := by
    exact apEntry_old_run T.1 T.2 515 104 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 639 761 98
      ([]) ((List.range' 737 6++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) (List.range' 639 104) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 737 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 737 877 2
      (List.range' 639 98) ((List.range' 739 4++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 104++List.range' 761 98)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 739 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 739 882 2
      (List.range' 639 100) ((List.range' 741 2++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 104++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 741 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 741 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+741-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 104++(List.range' 639 98++(List.range' 737 2++(List.range' 739 2++List.range' 741 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 104++(List.range' 761 98++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_30 : thirteenthRunCert 30 := by
  let T := thirteenthRunTerm 30
  let S := thirteenthRunTerm 31
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 104++List.range' 515 104),104)
  have A : fromEnd T.1 (T.2+2)=617 := by decide +kernel
  have E : P.getD (617-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 104) = some (List.range' 389 104) := by
    exact apEntry_old_run T.1 T.2 389 104 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 515 761 98
      ([]) ((List.range' 613 6++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) (List.range' 515 104) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 613 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 613 877 2
      (List.range' 515 98) ((List.range' 615 4++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 104++List.range' 761 98)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 615 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 615 882 2
      (List.range' 515 100) ((List.range' 617 2++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 104++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 617 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 617 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+617-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 104++(List.range' 515 98++(List.range' 613 2++(List.range' 615 2++List.range' 617 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 104++(List.range' 761 98++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_31 : thirteenthRunCert 31 := by
  let T := thirteenthRunTerm 31
  let S := thirteenthRunTerm 32
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 104++List.range' 389 104),104)
  have A : fromEnd T.1 (T.2+2)=491 := by decide +kernel
  have E : P.getD (491-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 104) = some (List.range' 261 104) := by
    exact apEntry_old_run T.1 T.2 261 104 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 389 761 98
      ([]) ((List.range' 487 6++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) (List.range' 389 104) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 487 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 487 877 2
      (List.range' 389 98) ((List.range' 489 4++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 104++List.range' 761 98)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 489 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 489 882 2
      (List.range' 389 100) ((List.range' 491 2++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 104++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 491 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 491 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+491-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 104++(List.range' 389 98++(List.range' 487 2++(List.range' 489 2++List.range' 491 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 104++(List.range' 761 98++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
