import LogicUnity.Lanes.AstraA6.InitTenthRunCertificate

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem tenth_run_cert_0 : tenthRunCert 0 := by
  let T := tenthRunTerm 0
  let S := tenthRunTerm 1
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 515 66++List.range' 639 66),66)
  have A : fromEnd T.1 (T.2+2)=703 := by decide +kernel
  have E : P.getD (703-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 66) = some (List.range' 515 66) := by
    exact apEntry_old_run T.1 T.2 515 66 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 62) = some (List.range' 639 62) := by
    exact apEntry_old_run T.1 T.2 639 62 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 701 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 701 761 2
      ([]) ((List.range' 703 2++List.range' 761 4)) (List.range' 701 4) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 703 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 703 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+703-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 66++(List.range' 639 62++(List.range' 701 2++List.range' 703 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 66++(List.range' 639 62++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_1 : tenthRunCert 1 := by
  let T := tenthRunTerm 1
  let S := tenthRunTerm 2
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 389 66++List.range' 515 66),66)
  have A : fromEnd T.1 (T.2+2)=579 := by decide +kernel
  have E : P.getD (579-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 66) = some (List.range' 389 66) := by
    exact apEntry_old_run T.1 T.2 389 66 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 62) = some (List.range' 639 62) := by
    exact apEntry_lookup_run T.1 T.2 515 639 62
      ([]) ((List.range' 577 4++(List.range' 639 62++List.range' 761 4))) (List.range' 515 66) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 577 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 577 761 2
      (List.range' 515 62) ((List.range' 579 2++(List.range' 639 62++List.range' 761 4))) ((List.range' 515 66++List.range' 639 62)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 579 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 579 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+579-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 66++(List.range' 515 62++(List.range' 577 2++List.range' 579 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 66++(List.range' 639 62++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_2 : tenthRunCert 2 := by
  let T := tenthRunTerm 2
  let S := tenthRunTerm 3
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 261 66++List.range' 389 66),66)
  have A : fromEnd T.1 (T.2+2)=453 := by decide +kernel
  have E : P.getD (453-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 66) = some (List.range' 261 66) := by
    exact apEntry_old_run T.1 T.2 261 66 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 62) = some (List.range' 639 62) := by
    exact apEntry_lookup_run T.1 T.2 389 639 62
      ([]) ((List.range' 451 4++(List.range' 639 62++List.range' 761 4))) (List.range' 389 66) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 451 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 451 761 2
      (List.range' 389 62) ((List.range' 453 2++(List.range' 639 62++List.range' 761 4))) ((List.range' 389 66++List.range' 639 62)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 453 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 453 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+453-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 66++(List.range' 389 62++(List.range' 451 2++List.range' 453 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 66++(List.range' 639 62++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_3 : tenthRunCert 3 := by
  let T := tenthRunTerm 3
  let S := tenthRunTerm 4
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 133 66++List.range' 261 66),66)
  have A : fromEnd T.1 (T.2+2)=325 := by decide +kernel
  have E : P.getD (325-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 66) = some (List.range' 133 66) := by
    exact apEntry_old_run T.1 T.2 133 66 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 62) = some (List.range' 639 62) := by
    exact apEntry_lookup_run T.1 T.2 261 639 62
      ([]) ((List.range' 323 4++(List.range' 639 62++List.range' 761 4))) (List.range' 261 66) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 323 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 323 761 2
      (List.range' 261 62) ((List.range' 325 2++(List.range' 639 62++List.range' 761 4))) ((List.range' 261 66++List.range' 639 62)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 325 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 325 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+325-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 66++(List.range' 261 62++(List.range' 323 2++List.range' 325 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 66++(List.range' 639 62++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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
