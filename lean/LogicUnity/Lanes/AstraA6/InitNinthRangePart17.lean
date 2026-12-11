import LogicUnity.Lanes.AstraA6.InitNinthRangePart16

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ninth_run_cert_68 : ninthRunCert 68 := by
  let T := ninthRunTerm 68
  let S := ninthRunTerm 69
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 133 11++List.range' 261 11),11)
  have A : fromEnd T.1 (T.2+2)=270 := by decide +kernel
  have E : P.getD (270-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 11) = some (List.range' 133 11) := by
    exact apEntry_old_run T.1 T.2 133 11 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 705 8) := by
    exact apEntry_lookup_run T.1 T.2 261 705 8
      ([]) ((List.range' 269 3++(List.range' 705 8++List.range' 761 3))) (List.range' 261 11) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 269 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 269 761 1
      (List.range' 261 8) ((List.range' 270 2++(List.range' 705 8++List.range' 761 3))) ((List.range' 261 11++List.range' 705 8)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 270 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 270 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+270-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 11++(List.range' 261 8++(List.range' 269 1++List.range' 270 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 11++(List.range' 705 8++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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


theorem ninth_run_cert_69 : ninthRunCert 69 := by
  let T := ninthRunTerm 69
  let S := ninthRunTerm 70
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 7++List.range' 133 11)),11)
  have A : fromEnd T.1 (T.2+2)=142 := by decide +kernel
  have E : P.getD (142-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 7) = some (List.range' 5 7) := by
    exact apEntry_old_run T.1 T.2 5 7 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 705 8) := by
    exact apEntry_lookup_run T.1 T.2 133 705 8
      ([]) ((List.range' 141 3++(List.range' 705 8++List.range' 761 3))) (List.range' 133 11) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 141 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 141 761 1
      (List.range' 133 8) ((List.range' 142 2++(List.range' 705 8++List.range' 761 3))) ((List.range' 133 11++List.range' 705 8)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 142 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 142 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+142-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 7++(List.range' 133 8++(List.range' 141 1++List.range' 142 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 7++(List.range' 705 8++(List.range' 761 1++List.range' 762 2)))) := by decide +kernel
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


theorem ninth_run_cert_70 : ninthRunCert 70 := by
  let T := ninthRunTerm 70
  let S := ninthRunTerm 71
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := (([3]++(List.range' 5 2++List.range' 9 3)),3)
  have A : fromEnd T.1 (T.2+2)=10 := by decide +kernel
  have E : P.getD (10-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 3 1) = some (List.range' 708 1) := by
    exact apEntry_lookup_run T.1 T.2 3 708 1
      (List.range' 0 3) ((List.range' 5 7++(List.range' 705 8++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 7++List.range' 705 3))) ((List.range' 709 4++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 2) = some (List.range' 709 2) := by
    exact apEntry_lookup_run T.1 T.2 5 709 2
      (List.range' 0 4) ((List.range' 7 5++(List.range' 705 8++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 7++List.range' 705 4))) ((List.range' 711 2++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 9 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 9 761 1
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 10 2++(List.range' 705 8++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 7++List.range' 705 8))) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 10 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 10 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+10-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 3 1++(List.range' 5 2++(List.range' 9 1++List.range' 10 2))) := by decide +kernel
  have sx : S.1=(List.range' 708 1++(List.range' 709 2++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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


theorem ninth_run_cert_71 : ninthRunCert 71 := by
  let T := ninthRunTerm 71
  let S := ninthRunTerm 72
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 515 72++List.range' 639 72),72)
  have A : fromEnd T.1 (T.2+2)=709 := by decide +kernel
  have E : P.getD (709-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 72) = some (List.range' 515 72) := by
    exact apEntry_old_run T.1 T.2 515 72 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 69) = some (List.range' 639 69) := by
    exact apEntry_old_run T.1 T.2 639 69 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 708 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 708 761 1
      ([]) ((List.range' 709 2++List.range' 761 3)) (List.range' 708 3) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 709 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 709 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+709-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 72++(List.range' 639 69++(List.range' 708 1++List.range' 709 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 72++(List.range' 639 69++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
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
