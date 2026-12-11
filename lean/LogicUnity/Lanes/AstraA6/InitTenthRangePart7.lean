import LogicUnity.Lanes.AstraA6.InitTenthRangePart6

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem tenth_run_cert_28 : tenthRunCert 28 := by
  let T := tenthRunTerm 28
  let S := tenthRunTerm 29
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++List.range' 133 36))),36)
  have A : fromEnd T.1 (T.2+2)=167 := by decide +kernel
  have E : P.getD (167-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 22) = some (List.range' 16 22) := by
    exact apEntry_old_run T.1 T.2 16 22 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 32) = some (List.range' 639 32) := by
    exact apEntry_lookup_run T.1 T.2 133 639 32
      ([]) ((List.range' 165 4++(List.range' 639 32++List.range' 761 4))) (List.range' 133 36) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 165 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 165 761 2
      (List.range' 133 32) ((List.range' 167 2++(List.range' 639 32++List.range' 761 4))) ((List.range' 133 36++List.range' 639 32)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 167 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 167 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+167-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 22++(List.range' 133 32++(List.range' 165 2++List.range' 167 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 22++(List.range' 639 32++(List.range' 761 2++List.range' 763 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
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


theorem tenth_run_cert_29 : tenthRunCert 29 := by
  let T := tenthRunTerm 29
  let S := tenthRunTerm 30
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 22 4++List.range' 34 4),4)
  have A : fromEnd T.1 (T.2+2)=36 := by decide +kernel
  have E : P.getD (36-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 22 4) = some (List.range' 659 4) := by
    exact apEntry_lookup_run T.1 T.2 22 659 4
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 26 12++(List.range' 639 32++List.range' 761 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++List.range' 639 20)))) ((List.range' 663 8++List.range' 761 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 34 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 34 761 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 36 2++(List.range' 639 32++List.range' 761 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++List.range' 639 32)))) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 36 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 36 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+36-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 22 4++(List.range' 34 2++List.range' 36 2)) := by decide +kernel
  have sx : S.1=(List.range' 659 4++(List.range' 761 2++List.range' 763 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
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


theorem tenth_run_cert_30 : tenthRunCert 30 := by
  let T := tenthRunTerm 30
  let S := tenthRunTerm 31
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 515 24++List.range' 639 24),24)
  have A : fromEnd T.1 (T.2+2)=661 := by decide +kernel
  have E : P.getD (661-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 24) = some (List.range' 515 24) := by
    exact apEntry_old_run T.1 T.2 515 24 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 20) = some (List.range' 639 20) := by
    exact apEntry_old_run T.1 T.2 639 20 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 659 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 659 761 2
      ([]) ((List.range' 661 2++List.range' 761 4)) (List.range' 659 4) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 661 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 661 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+661-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 24++(List.range' 639 20++(List.range' 659 2++List.range' 661 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 24++(List.range' 639 20++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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


theorem tenth_run_cert_31 : tenthRunCert 31 := by
  let T := tenthRunTerm 31
  let S := tenthRunTerm 32
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 389 24++List.range' 515 24),24)
  have A : fromEnd T.1 (T.2+2)=537 := by decide +kernel
  have E : P.getD (537-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 24) = some (List.range' 389 24) := by
    exact apEntry_old_run T.1 T.2 389 24 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 20) = some (List.range' 639 20) := by
    exact apEntry_lookup_run T.1 T.2 515 639 20
      ([]) ((List.range' 535 4++(List.range' 639 20++List.range' 761 4))) (List.range' 515 24) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 535 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 535 761 2
      (List.range' 515 20) ((List.range' 537 2++(List.range' 639 20++List.range' 761 4))) ((List.range' 515 24++List.range' 639 20)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 537 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 537 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+537-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 24++(List.range' 515 20++(List.range' 535 2++List.range' 537 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 24++(List.range' 639 20++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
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
