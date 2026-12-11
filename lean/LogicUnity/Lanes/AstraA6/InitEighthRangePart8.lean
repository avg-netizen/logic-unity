import LogicUnity.Lanes.AstraA6.InitEighthRangePart7

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem eighth_run_cert_32 : eighthRunCert 32 := by
  let T := eighthRunTerm 32
  let S := eighthRunTerm 33
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 133 12++List.range' 261 12),12)
  have A : fromEnd T.1 (T.2+2)=271 := by decide +kernel
  have E : P.getD (271-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 12) = some (List.range' 133 12) := by
    exact apEntry_old_run T.1 T.2 133 12 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 515 8) := by
    exact apEntry_lookup_run T.1 T.2 261 515 8
      ([]) ((List.range' 269 4++(List.range' 515 8++List.range' 639 4))) (List.range' 261 12) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 269 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 269 639 2
      (List.range' 261 8) ((List.range' 271 2++(List.range' 515 8++List.range' 639 4))) ((List.range' 261 12++List.range' 515 8)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 271 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 271 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+271-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 12++(List.range' 261 8++(List.range' 269 2++List.range' 271 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 12++(List.range' 515 8++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_33 : eighthRunCert 33 := by
  let T := eighthRunTerm 33
  let S := eighthRunTerm 34
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 8++List.range' 133 12)),12)
  have A : fromEnd T.1 (T.2+2)=143 := by decide +kernel
  have E : P.getD (143-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 8) = some (List.range' 5 8) := by
    exact apEntry_old_run T.1 T.2 5 8 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 515 8) := by
    exact apEntry_lookup_run T.1 T.2 133 515 8
      ([]) ((List.range' 141 4++(List.range' 515 8++List.range' 639 4))) (List.range' 133 12) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 141 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 141 639 2
      (List.range' 133 8) ((List.range' 143 2++(List.range' 515 8++List.range' 639 4))) ((List.range' 133 12++List.range' 515 8)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 143 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 143 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+143-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 8++(List.range' 133 8++(List.range' 141 2++List.range' 143 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 8++(List.range' 515 8++(List.range' 639 2++List.range' 641 2)))) := by decide +kernel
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


theorem eighth_run_cert_34 : eighthRunCert 34 := by
  let T := eighthRunTerm 34
  let S := eighthRunTerm 35
  let P := sixthGapRef
  let D : Row × ℕ := (([3]++(List.range' 5 3++List.range' 9 4)),4)
  have A : fromEnd T.1 (T.2+2)=11 := by decide +kernel
  have E : P.getD (11-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 3 1) = some (List.range' 518 1) := by
    exact apEntry_lookup_run T.1 T.2 3 518 1
      (List.range' 0 3) ((List.range' 5 8++(List.range' 515 8++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 8++List.range' 515 3))) ((List.range' 519 4++List.range' 639 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 3) = some (List.range' 519 3) := by
    exact apEntry_lookup_run T.1 T.2 5 519 3
      (List.range' 0 4) ((List.range' 8 5++(List.range' 515 8++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 8++List.range' 515 4))) (([522]++List.range' 639 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 9 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 9 639 2
      ((List.range' 0 4++List.range' 5 4)) ((List.range' 11 2++(List.range' 515 8++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 8++List.range' 515 8))) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 11 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 11 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+11-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 3 1++(List.range' 5 3++(List.range' 9 2++List.range' 11 2))) := by decide +kernel
  have sx : S.1=(List.range' 518 1++(List.range' 519 3++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_35 : eighthRunCert 35 := by
  let T := eighthRunTerm 35
  let S := eighthRunTerm 36
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 389 7++List.range' 515 7),7)
  have A : fromEnd T.1 (T.2+2)=520 := by decide +kernel
  have E : P.getD (520-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 7) = some (List.range' 389 7) := by
    exact apEntry_old_run T.1 T.2 389 7 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 3) = some (List.range' 515 3) := by
    exact apEntry_old_run T.1 T.2 515 3 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 518 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 518 639 2
      ([]) ((List.range' 520 2++List.range' 639 4)) (List.range' 518 4) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 520 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 520 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+520-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 7++(List.range' 515 3++(List.range' 518 2++List.range' 520 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 7++(List.range' 515 3++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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
