import LogicUnity.Lanes.AstraA6.InitTenthRangePart1

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem tenth_run_cert_8 : tenthRunCert 8 := by
  let T := tenthRunTerm 8
  let S := tenthRunTerm 9
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 261 60++List.range' 389 60),60)
  have A : fromEnd T.1 (T.2+2)=447 := by decide +kernel
  have E : P.getD (447-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 60) = some (List.range' 261 60) := by
    exact apEntry_old_run T.1 T.2 261 60 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 56) = some (List.range' 639 56) := by
    exact apEntry_lookup_run T.1 T.2 389 639 56
      ([]) ((List.range' 445 4++(List.range' 639 56++List.range' 761 4))) (List.range' 389 60) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 445 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 445 761 2
      (List.range' 389 56) ((List.range' 447 2++(List.range' 639 56++List.range' 761 4))) ((List.range' 389 60++List.range' 639 56)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 447 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 447 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+447-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 60++(List.range' 389 56++(List.range' 445 2++List.range' 447 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 60++(List.range' 639 56++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_9 : tenthRunCert 9 := by
  let T := tenthRunTerm 9
  let S := tenthRunTerm 10
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 133 60++List.range' 261 60),60)
  have A : fromEnd T.1 (T.2+2)=319 := by decide +kernel
  have E : P.getD (319-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 60) = some (List.range' 133 60) := by
    exact apEntry_old_run T.1 T.2 133 60 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 56) = some (List.range' 639 56) := by
    exact apEntry_lookup_run T.1 T.2 261 639 56
      ([]) ((List.range' 317 4++(List.range' 639 56++List.range' 761 4))) (List.range' 261 60) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 317 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 317 761 2
      (List.range' 261 56) ((List.range' 319 2++(List.range' 639 56++List.range' 761 4))) ((List.range' 261 60++List.range' 639 56)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 319 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 319 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+319-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 60++(List.range' 261 56++(List.range' 317 2++List.range' 319 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 60++(List.range' 639 56++(List.range' 761 2++List.range' 763 2))) := by decide +kernel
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


theorem tenth_run_cert_10 : tenthRunCert 10 := by
  let T := tenthRunTerm 10
  let S := tenthRunTerm 11
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 46++List.range' 133 60))),60)
  have A : fromEnd T.1 (T.2+2)=191 := by decide +kernel
  have E : P.getD (191-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 46) = some (List.range' 16 46) := by
    exact apEntry_old_run T.1 T.2 16 46 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 56) = some (List.range' 639 56) := by
    exact apEntry_lookup_run T.1 T.2 133 639 56
      ([]) ((List.range' 189 4++(List.range' 639 56++List.range' 761 4))) (List.range' 133 60) (List.range' 761 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 189 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 189 761 2
      (List.range' 133 56) ((List.range' 191 2++(List.range' 639 56++List.range' 761 4))) ((List.range' 133 60++List.range' 639 56)) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 191 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 191 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+191-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 46++(List.range' 133 56++(List.range' 189 2++List.range' 191 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 46++(List.range' 639 56++(List.range' 761 2++List.range' 763 2))))) := by decide +kernel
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


theorem tenth_run_cert_11 : tenthRunCert 11 := by
  let T := tenthRunTerm 11
  let S := tenthRunTerm 12
  let P := seventhGapRef
  let D : Row × ℕ := ((List.range' 52 4++List.range' 58 4),4)
  have A : fromEnd T.1 (T.2+2)=60 := by decide +kernel
  have E : P.getD (60-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 52 4) = some (List.range' 689 4) := by
    exact apEntry_lookup_run T.1 T.2 52 689 4
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 56 6++(List.range' 639 56++List.range' 761 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 46++List.range' 639 50)))) ((List.range' 693 2++List.range' 761 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 58 2) = some (List.range' 761 2) := by
    exact apEntry_lookup_run T.1 T.2 58 761 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 42))) ((List.range' 60 2++(List.range' 639 56++List.range' 761 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 46++List.range' 639 56)))) (List.range' 763 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 60 2) = some (List.range' 763 2) := by
    have H := apEntry_new_run T.1 T.2 60 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+60-fromEnd T.1 (T.2+2)=763 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 52 4++(List.range' 58 2++List.range' 60 2)) := by decide +kernel
  have sx : S.1=(List.range' 689 4++(List.range' 761 2++List.range' 763 2)) := by decide +kernel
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

end LogicUnity.Lanes.AstraA6
