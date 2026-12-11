import LogicUnity.Lanes.AstraA6.InitNinthRangePart12

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ninth_run_cert_52 : ninthRunCert 52 := by
  let T := ninthRunTerm 52
  let S := ninthRunTerm 53
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 9++(List.range' 68 2++List.range' 71 21)))),23)
  have A : fromEnd T.1 (T.2+2)=90 := by decide +kernel
  have E : P.getD (90-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 639 4) := by
    exact apEntry_lookup_run T.1 T.2 0 639 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 21++(List.range' 639 86++List.range' 761 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 21)))) ((List.range' 643 82++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 643 10) := by
    exact apEntry_lookup_run T.1 T.2 5 643 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 21++(List.range' 639 86++List.range' 761 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 21++List.range' 639 4))))) ((List.range' 653 72++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 9) = some (List.range' 653 9) := by
    exact apEntry_lookup_run T.1 T.2 16 653 9
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 25 45++(List.range' 71 21++(List.range' 639 86++List.range' 761 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 21++List.range' 639 14))))) ((List.range' 662 63++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 705 2) := by
    exact apEntry_lookup_run T.1 T.2 68 705 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 21++(List.range' 639 86++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 21++List.range' 639 66))))) ((List.range' 707 18++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 18) = some (List.range' 707 18) := by
    exact apEntry_lookup_run T.1 T.2 71 707 18
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 89 3++(List.range' 639 86++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 21++List.range' 639 68))))) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 89 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 89 761 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 18)))) ((List.range' 90 2++(List.range' 639 86++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 21++List.range' 639 86))))) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 90 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 90 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+90-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 9++(List.range' 68 2++(List.range' 71 18++(List.range' 89 1++List.range' 90 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 639 4++(List.range' 643 10++(List.range' 653 9++(List.range' 705 2++(List.range' 707 18++(List.range' 761 1++List.range' 762 2)))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (slice6))))))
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


theorem ninth_run_cert_53 : ninthRunCert 53 := by
  let T := ninthRunTerm 53
  let S := ninthRunTerm 54
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 515 23++List.range' 639 23),23)
  have A : fromEnd T.1 (T.2+2)=660 := by decide +kernel
  have E : P.getD (660-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 23) = some (List.range' 515 23) := by
    exact apEntry_old_run T.1 T.2 515 23 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 20) = some (List.range' 705 20) := by
    exact apEntry_lookup_run T.1 T.2 639 705 20
      ([]) ((List.range' 659 3++(List.range' 705 20++List.range' 761 3))) (List.range' 639 23) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 659 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 659 761 1
      (List.range' 639 20) ((List.range' 660 2++(List.range' 705 20++List.range' 761 3))) ((List.range' 639 23++List.range' 705 20)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 660 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 660 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+660-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 23++(List.range' 639 20++(List.range' 659 1++List.range' 660 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 23++(List.range' 705 20++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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


theorem ninth_run_cert_54 : ninthRunCert 54 := by
  let T := ninthRunTerm 54
  let S := ninthRunTerm 55
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 389 23++List.range' 515 23),23)
  have A : fromEnd T.1 (T.2+2)=536 := by decide +kernel
  have E : P.getD (536-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 23) = some (List.range' 389 23) := by
    exact apEntry_old_run T.1 T.2 389 23 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 20) = some (List.range' 705 20) := by
    exact apEntry_lookup_run T.1 T.2 515 705 20
      ([]) ((List.range' 535 3++(List.range' 705 20++List.range' 761 3))) (List.range' 515 23) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 535 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 535 761 1
      (List.range' 515 20) ((List.range' 536 2++(List.range' 705 20++List.range' 761 3))) ((List.range' 515 23++List.range' 705 20)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 536 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 536 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+536-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 23++(List.range' 515 20++(List.range' 535 1++List.range' 536 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 23++(List.range' 705 20++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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


theorem ninth_run_cert_55 : ninthRunCert 55 := by
  let T := ninthRunTerm 55
  let S := ninthRunTerm 56
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 261 23++List.range' 389 23),23)
  have A : fromEnd T.1 (T.2+2)=410 := by decide +kernel
  have E : P.getD (410-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 23) = some (List.range' 261 23) := by
    exact apEntry_old_run T.1 T.2 261 23 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 20) = some (List.range' 705 20) := by
    exact apEntry_lookup_run T.1 T.2 389 705 20
      ([]) ((List.range' 409 3++(List.range' 705 20++List.range' 761 3))) (List.range' 389 23) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 409 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 409 761 1
      (List.range' 389 20) ((List.range' 410 2++(List.range' 705 20++List.range' 761 3))) ((List.range' 389 23++List.range' 705 20)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 410 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 410 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+410-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 23++(List.range' 389 20++(List.range' 409 1++List.range' 410 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 23++(List.range' 705 20++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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
