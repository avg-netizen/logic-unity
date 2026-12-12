import LogicUnity.Lanes.AstraA6.InitTenthRangePart5

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem tenth_run_cert_24 : tenthRunCert 24 := by
  let T := tenthRunTerm 24
  let S := tenthRunTerm 25
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 515 36++List.range' 639 36),36)
  have A : fromEnd T.1 (T.2+2)=673 := by decide +kernel
  have E : P.getD (673-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 36) = some (List.range' 515 36) := by
    exact apEntry_old_run T.1 T.2 515 36 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 32) = some (List.range' 639 32) := by
    exact apEntry_old_run T.1 T.2 639 32 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 671 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 671 761 2
      ([]) ((List.range' 673 2++List.range' 761 4)) (List.range' 671 4) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 673 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 673 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+673-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 36++(List.range' 639 32++(List.range' 671 2++List.range' 673 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 36++(List.range' 639 32++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_25 : tenthRunCert 25 := by
  let T := tenthRunTerm 25
  let S := tenthRunTerm 26
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 389 36++List.range' 515 36),36)
  have A : fromEnd T.1 (T.2+2)=549 := by decide +kernel
  have E : P.getD (549-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 36) = some (List.range' 389 36) := by
    exact apEntry_old_run T.1 T.2 389 36 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 32) = some (List.range' 639 32) := by
    exact apEntry_lookup_run T.1 T.2 515 639 32
      ([]) ((List.range' 547 4++(List.range' 639 32++List.range' 761 4))) (List.range' 515 36) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 547 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 547 761 2
      (List.range' 515 32) ((List.range' 549 2++(List.range' 639 32++List.range' 761 4))) ((List.range' 515 36++List.range' 639 32)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 549 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 549 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+549-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 36++(List.range' 515 32++(List.range' 547 2++List.range' 549 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 36++(List.range' 639 32++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_26 : tenthRunCert 26 := by
  let T := tenthRunTerm 26
  let S := tenthRunTerm 27
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 261 36++List.range' 389 36),36)
  have A : fromEnd T.1 (T.2+2)=423 := by decide +kernel
  have E : P.getD (423-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 36) = some (List.range' 261 36) := by
    exact apEntry_old_run T.1 T.2 261 36 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 32) = some (List.range' 639 32) := by
    exact apEntry_lookup_run T.1 T.2 389 639 32
      ([]) ((List.range' 421 4++(List.range' 639 32++List.range' 761 4))) (List.range' 389 36) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 421 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 421 761 2
      (List.range' 389 32) ((List.range' 423 2++(List.range' 639 32++List.range' 761 4))) ((List.range' 389 36++List.range' 639 32)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 423 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 423 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+423-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 36++(List.range' 389 32++(List.range' 421 2++List.range' 423 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 36++(List.range' 639 32++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_27 : tenthRunCert 27 := by
  let T := tenthRunTerm 27
  let S := tenthRunTerm 28
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 133 36++List.range' 261 36),36)
  have A : fromEnd T.1 (T.2+2)=295 := by decide +kernel
  have E : P.getD (295-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 36) = some (List.range' 133 36) := by
    exact apEntry_old_run T.1 T.2 133 36 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 32) = some (List.range' 639 32) := by
    exact apEntry_lookup_run T.1 T.2 261 639 32
      ([]) ((List.range' 293 4++(List.range' 639 32++List.range' 761 4))) (List.range' 261 36) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 293 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 293 761 2
      (List.range' 261 32) ((List.range' 295 2++(List.range' 639 32++List.range' 761 4))) ((List.range' 261 36++List.range' 639 32)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 295 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 295 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+295-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 36++(List.range' 261 32++(List.range' 293 2++List.range' 295 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 36++(List.range' 639 32++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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
