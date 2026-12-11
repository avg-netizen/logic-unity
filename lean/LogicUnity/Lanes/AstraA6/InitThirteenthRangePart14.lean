import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart13

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_56 : thirteenthRunCert 56 := by
  let T := thirteenthRunTerm 56
  let S := thirteenthRunTerm 57
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 80++List.range' 761 80),80)
  have A : fromEnd T.1 (T.2+2)=839 := by decide +kernel
  have E : P.getD (839-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 80) = some (List.range' 639 80) := by
    exact apEntry_old_run T.1 T.2 639 80 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 74) = some (List.range' 761 74) := by
    exact apEntry_old_run T.1 T.2 761 74 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 835 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 835 877 2
      ([]) ((List.range' 837 4++(List.range' 877 2++List.range' 882 4))) (List.range' 835 6) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 837 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 837 882 2
      (List.range' 835 2) ((List.range' 839 2++(List.range' 877 2++List.range' 882 4))) ((List.range' 835 6++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 839 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 839 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+839-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 80++(List.range' 761 74++(List.range' 835 2++(List.range' 837 2++List.range' 839 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 80++(List.range' 761 74++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_57 : thirteenthRunCert 57 := by
  let T := thirteenthRunTerm 57
  let S := thirteenthRunTerm 58
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 80++List.range' 639 80),80)
  have A : fromEnd T.1 (T.2+2)=717 := by decide +kernel
  have E : P.getD (717-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 80) = some (List.range' 515 80) := by
    exact apEntry_old_run T.1 T.2 515 80 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 639 761 74
      ([]) ((List.range' 713 6++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) (List.range' 639 80) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 713 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 713 877 2
      (List.range' 639 74) ((List.range' 715 4++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 80++List.range' 761 74)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 715 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 715 882 2
      (List.range' 639 76) ((List.range' 717 2++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 80++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 717 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 717 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+717-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 80++(List.range' 639 74++(List.range' 713 2++(List.range' 715 2++List.range' 717 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 80++(List.range' 761 74++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_58 : thirteenthRunCert 58 := by
  let T := thirteenthRunTerm 58
  let S := thirteenthRunTerm 59
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 80++List.range' 515 80),80)
  have A : fromEnd T.1 (T.2+2)=593 := by decide +kernel
  have E : P.getD (593-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 80) = some (List.range' 389 80) := by
    exact apEntry_old_run T.1 T.2 389 80 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 515 761 74
      ([]) ((List.range' 589 6++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) (List.range' 515 80) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 589 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 589 877 2
      (List.range' 515 74) ((List.range' 591 4++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 80++List.range' 761 74)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 591 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 591 882 2
      (List.range' 515 76) ((List.range' 593 2++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 80++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 593 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 593 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+593-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 80++(List.range' 515 74++(List.range' 589 2++(List.range' 591 2++List.range' 593 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 80++(List.range' 761 74++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_59 : thirteenthRunCert 59 := by
  let T := thirteenthRunTerm 59
  let S := thirteenthRunTerm 60
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 80++List.range' 389 80),80)
  have A : fromEnd T.1 (T.2+2)=467 := by decide +kernel
  have E : P.getD (467-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 80) = some (List.range' 261 80) := by
    exact apEntry_old_run T.1 T.2 261 80 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 389 761 74
      ([]) ((List.range' 463 6++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) (List.range' 389 80) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 463 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 463 877 2
      (List.range' 389 74) ((List.range' 465 4++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 80++List.range' 761 74)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 465 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 465 882 2
      (List.range' 389 76) ((List.range' 467 2++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 80++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 467 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 467 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+467-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 80++(List.range' 389 74++(List.range' 463 2++(List.range' 465 2++List.range' 467 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 80++(List.range' 761 74++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
