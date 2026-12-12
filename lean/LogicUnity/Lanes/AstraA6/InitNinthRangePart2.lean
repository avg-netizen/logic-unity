import LogicUnity.Lanes.AstraA6.InitNinthRangePart1

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ninth_run_cert_8 : ninthRunCert 8 := by
  let T := ninthRunTerm 8
  let S := ninthRunTerm 9
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 133 59++List.range' 261 59),59)
  have A : fromEnd T.1 (T.2+2)=318 := by decide +kernel
  have E : P.getD (318-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 59) = some (List.range' 133 59) := by
    exact apEntry_old_run T.1 T.2 133 59 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 57) = some (List.range' 705 57) := by
    exact apEntry_lookup_run T.1 T.2 261 705 57
      ([]) ((List.range' 318 2++List.range' 705 59)) (List.range' 261 59) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 318 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 318 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+318-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 59++(List.range' 261 57++List.range' 318 2)) := by decide +kernel
  have sx : S.1=(List.range' 133 59++(List.range' 705 57++List.range' 762 2)) := by decide +kernel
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


theorem ninth_run_cert_9 : ninthRunCert 9 := by
  let T := ninthRunTerm 9
  let S := ninthRunTerm 10
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 45++List.range' 133 59))),59)
  have A : fromEnd T.1 (T.2+2)=190 := by decide +kernel
  have E : P.getD (190-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 45) = some (List.range' 16 45) := by
    exact apEntry_old_run T.1 T.2 16 45 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 57) = some (List.range' 705 57) := by
    exact apEntry_lookup_run T.1 T.2 133 705 57
      ([]) ((List.range' 190 2++List.range' 705 59)) (List.range' 133 59) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 190 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 190 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+190-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 45++(List.range' 133 57++List.range' 190 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 45++(List.range' 705 57++List.range' 762 2)))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (slice4))))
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


theorem ninth_run_cert_10 : ninthRunCert 10 := by
  let T := ninthRunTerm 10
  let S := ninthRunTerm 11
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 52 3++List.range' 58 3),3)
  have A : fromEnd T.1 (T.2+2)=59 := by decide +kernel
  have E : P.getD (59-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 52 3) = some (List.range' 755 3) := by
    exact apEntry_lookup_run T.1 T.2 52 755 3
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 55 6++List.range' 705 59)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 45++List.range' 705 50)))) (List.range' 758 6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 58 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 58 761 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 42))) ((List.range' 59 2++List.range' 705 59)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 45++List.range' 705 56)))) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 59 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 59 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+59-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 52 3++(List.range' 58 1++List.range' 59 2)) := by decide +kernel
  have sx : S.1=(List.range' 755 3++(List.range' 761 1++List.range' 762 2)) := by decide +kernel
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


theorem ninth_run_cert_11 : ninthRunCert 11 := by
  let T := ninthRunTerm 11
  let S := ninthRunTerm 12
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 515 119++List.range' 639 119),119)
  have A : fromEnd T.1 (T.2+2)=756 := by decide +kernel
  have E : P.getD (756-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 119) = some (List.range' 515 119) := by
    exact apEntry_old_run T.1 T.2 515 119 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 116) = some (List.range' 639 116) := by
    exact apEntry_old_run T.1 T.2 639 116 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 755 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 755 761 1
      ([]) ((List.range' 756 2++List.range' 761 3)) (List.range' 755 3) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 756 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 756 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+756-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 119++(List.range' 639 116++(List.range' 755 1++List.range' 756 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 119++(List.range' 639 116++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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
