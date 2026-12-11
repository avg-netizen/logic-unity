import LogicUnity.Lanes.AstraA6.InitNinthRangePart18

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ninth_run_cert_76 : ninthRunCert 76 := by
  let T := ninthRunTerm 76
  let S := ninthRunTerm 77
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 2++(List.range' 68 2++List.range' 71 4))),6)
  have A : fromEnd T.1 (T.2+2)=73 := by decide +kernel
  have E : P.getD (73-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 639 4) := by
    exact apEntry_lookup_run T.1 T.2 0 639 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 4++(List.range' 639 69++List.range' 761 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 4)))) ((List.range' 643 65++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 2) = some (List.range' 643 2) := by
    exact apEntry_lookup_run T.1 T.2 5 643 2
      (List.range' 0 4) ((List.range' 7 8++(List.range' 16 54++(List.range' 71 4++(List.range' 639 69++List.range' 761 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 639 4))))) ((List.range' 645 63++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 705 2) := by
    exact apEntry_lookup_run T.1 T.2 68 705 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 4++(List.range' 639 69++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 639 66))))) (([707]++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 1) = some (List.range' 707 1) := by
    exact apEntry_lookup_run T.1 T.2 71 707 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 72 3++(List.range' 639 69++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 639 68))))) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 72 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 72 761 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++[71])))) ((List.range' 73 2++(List.range' 639 69++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 4++List.range' 639 69))))) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 73 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 73 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+73-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 2++(List.range' 68 2++(List.range' 71 1++(List.range' 72 1++List.range' 73 2))))) := by decide +kernel
  have sx : S.1=(List.range' 639 4++(List.range' 643 2++(List.range' 705 2++(List.range' 707 1++(List.range' 761 1++List.range' 762 2))))) := by decide +kernel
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


theorem ninth_run_cert_77 : ninthRunCert 77 := by
  let T := ninthRunTerm 77
  let S := ninthRunTerm 78
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 515 6++List.range' 639 6),6)
  have A : fromEnd T.1 (T.2+2)=643 := by decide +kernel
  have E : P.getD (643-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 6) = some (List.range' 515 6) := by
    exact apEntry_old_run T.1 T.2 515 6 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 3) = some (List.range' 705 3) := by
    exact apEntry_lookup_run T.1 T.2 639 705 3
      ([]) ((List.range' 642 3++(List.range' 705 3++List.range' 761 3))) (List.range' 639 6) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 642 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 642 761 1
      (List.range' 639 3) ((List.range' 643 2++(List.range' 705 3++List.range' 761 3))) ((List.range' 639 6++List.range' 705 3)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 643 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 643 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+643-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 6++(List.range' 639 3++(List.range' 642 1++List.range' 643 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 6++(List.range' 705 3++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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


theorem ninth_run_cert_78 : ninthRunCert 78 := by
  let T := ninthRunTerm 78
  let S := ninthRunTerm 79
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 389 6++List.range' 515 6),6)
  have A : fromEnd T.1 (T.2+2)=519 := by decide +kernel
  have E : P.getD (519-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 6) = some (List.range' 389 6) := by
    exact apEntry_old_run T.1 T.2 389 6 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 3) = some (List.range' 705 3) := by
    exact apEntry_lookup_run T.1 T.2 515 705 3
      ([]) ((List.range' 518 3++(List.range' 705 3++List.range' 761 3))) (List.range' 515 6) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 518 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 518 761 1
      (List.range' 515 3) ((List.range' 519 2++(List.range' 705 3++List.range' 761 3))) ((List.range' 515 6++List.range' 705 3)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 519 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 519 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+519-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 6++(List.range' 515 3++(List.range' 518 1++List.range' 519 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 6++(List.range' 705 3++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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


theorem ninth_run_cert_79 : ninthRunCert 79 := by
  let T := ninthRunTerm 79
  let S := ninthRunTerm 80
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 261 6++List.range' 389 6),6)
  have A : fromEnd T.1 (T.2+2)=393 := by decide +kernel
  have E : P.getD (393-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 6) = some (List.range' 261 6) := by
    exact apEntry_old_run T.1 T.2 261 6 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 3) = some (List.range' 705 3) := by
    exact apEntry_lookup_run T.1 T.2 389 705 3
      ([]) ((List.range' 392 3++(List.range' 705 3++List.range' 761 3))) (List.range' 389 6) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 392 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 392 761 1
      (List.range' 389 3) ((List.range' 393 2++(List.range' 705 3++List.range' 761 3))) ((List.range' 389 6++List.range' 705 3)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 393 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 393 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+393-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 6++(List.range' 389 3++(List.range' 392 1++List.range' 393 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 6++(List.range' 705 3++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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
