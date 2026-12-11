import LogicUnity.Lanes.AstraA6.InitTenthRangePart10

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem tenth_run_cert_44 : tenthRunCert 44 := by
  let T := tenthRunTerm 44
  let S := tenthRunTerm 45
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 261 7++List.range' 389 7),7)
  have A : fromEnd T.1 (T.2+2)=394 := by decide +kernel
  have E : P.getD (394-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 7) = some (List.range' 261 7) := by
    exact apEntry_old_run T.1 T.2 261 7 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 3) = some (List.range' 639 3) := by
    exact apEntry_lookup_run T.1 T.2 389 639 3
      ([]) ((List.range' 392 4++(List.range' 639 3++List.range' 761 4))) (List.range' 389 7) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 392 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 392 761 2
      (List.range' 389 3) ((List.range' 394 2++(List.range' 639 3++List.range' 761 4))) ((List.range' 389 7++List.range' 639 3)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 394 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 394 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+394-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 7++(List.range' 389 3++(List.range' 392 2++List.range' 394 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 7++(List.range' 639 3++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_45 : tenthRunCert 45 := by
  let T := tenthRunTerm 45
  let S := tenthRunTerm 46
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 133 7++List.range' 261 7),7)
  have A : fromEnd T.1 (T.2+2)=266 := by decide +kernel
  have E : P.getD (266-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 7) = some (List.range' 133 7) := by
    exact apEntry_old_run T.1 T.2 133 7 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 3) = some (List.range' 639 3) := by
    exact apEntry_lookup_run T.1 T.2 261 639 3
      ([]) ((List.range' 264 4++(List.range' 639 3++List.range' 761 4))) (List.range' 261 7) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 264 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 264 761 2
      (List.range' 261 3) ((List.range' 266 2++(List.range' 639 3++List.range' 761 4))) ((List.range' 261 7++List.range' 639 3)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 266 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 266 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+266-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 7++(List.range' 261 3++(List.range' 264 2++List.range' 266 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 7++(List.range' 639 3++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_46 : tenthRunCert 46 := by
  let T := tenthRunTerm 46
  let S := tenthRunTerm 47
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 3++List.range' 133 7)),7)
  have A : fromEnd T.1 (T.2+2)=138 := by decide +kernel
  have E : P.getD (138-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 3) = some (List.range' 5 3) := by
    exact apEntry_old_run T.1 T.2 5 3 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 3) = some (List.range' 639 3) := by
    exact apEntry_lookup_run T.1 T.2 133 639 3
      ([]) ((List.range' 136 4++(List.range' 639 3++List.range' 761 4))) (List.range' 133 7) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 136 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 136 761 2
      (List.range' 133 3) ((List.range' 138 2++(List.range' 639 3++List.range' 761 4))) ((List.range' 133 7++List.range' 639 3)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 138 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 138 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+138-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 3++(List.range' 133 3++(List.range' 136 2++List.range' 138 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 3++(List.range' 639 3++(List.range' 761 2++List.range' 763 2)))) := by decide +kernel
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
