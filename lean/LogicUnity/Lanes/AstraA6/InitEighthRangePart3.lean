import LogicUnity.Lanes.AstraA6.InitEighthRangePart2

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem eighth_run_cert_12 : eighthRunCert 12 := by
  let T := eighthRunTerm 12
  let S := eighthRunTerm 13
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 133 54++List.range' 261 54),54)
  have A : fromEnd T.1 (T.2+2)=313 := by decide +kernel
  have E : P.getD (313-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 54) = some (List.range' 133 54) := by
    exact apEntry_old_run T.1 T.2 133 54 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 50) = some (List.range' 515 50) := by
    exact apEntry_lookup_run T.1 T.2 261 515 50
      ([]) ((List.range' 311 4++(List.range' 515 50++List.range' 639 4))) (List.range' 261 54) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 311 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 311 639 2
      (List.range' 261 50) ((List.range' 313 2++(List.range' 515 50++List.range' 639 4))) ((List.range' 261 54++List.range' 515 50)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 313 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 313 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+313-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 54++(List.range' 261 50++(List.range' 311 2++List.range' 313 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 54++(List.range' 515 50++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_13 : eighthRunCert 13 := by
  let T := eighthRunTerm 13
  let S := eighthRunTerm 14
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 40++List.range' 133 54))),54)
  have A : fromEnd T.1 (T.2+2)=185 := by decide +kernel
  have E : P.getD (185-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 40) = some (List.range' 16 40) := by
    exact apEntry_old_run T.1 T.2 16 40 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 50) = some (List.range' 515 50) := by
    exact apEntry_lookup_run T.1 T.2 133 515 50
      ([]) ((List.range' 183 4++(List.range' 515 50++List.range' 639 4))) (List.range' 133 54) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 183 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 183 639 2
      (List.range' 133 50) ((List.range' 185 2++(List.range' 515 50++List.range' 639 4))) ((List.range' 133 54++List.range' 515 50)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 185 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 185 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+185-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 40++(List.range' 133 50++(List.range' 183 2++List.range' 185 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 40++(List.range' 515 50++(List.range' 639 2++List.range' 641 2))))) := by decide +kernel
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


theorem eighth_run_cert_14 : eighthRunCert 14 := by
  let T := eighthRunTerm 14
  let S := eighthRunTerm 15
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 44 4++List.range' 52 4),4)
  have A : fromEnd T.1 (T.2+2)=54 := by decide +kernel
  have E : P.getD (54-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 44 4) = some (List.range' 557 4) := by
    exact apEntry_lookup_run T.1 T.2 44 557 4
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 48 8++(List.range' 515 50++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 40++List.range' 515 42)))) ((List.range' 561 4++List.range' 639 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 52 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 52 639 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 54 2++(List.range' 515 50++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 40++List.range' 515 50)))) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 54 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 54 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+54-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 44 4++(List.range' 52 2++List.range' 54 2)) := by decide +kernel
  have sx : S.1=(List.range' 557 4++(List.range' 639 2++List.range' 641 2)) := by decide +kernel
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


theorem eighth_run_cert_15 : eighthRunCert 15 := by
  let T := eighthRunTerm 15
  let S := eighthRunTerm 16
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 389 46++List.range' 515 46),46)
  have A : fromEnd T.1 (T.2+2)=559 := by decide +kernel
  have E : P.getD (559-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 46) = some (List.range' 389 46) := by
    exact apEntry_old_run T.1 T.2 389 46 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 42) = some (List.range' 515 42) := by
    exact apEntry_old_run T.1 T.2 515 42 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 557 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 557 639 2
      ([]) ((List.range' 559 2++List.range' 639 4)) (List.range' 557 4) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 559 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 559 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+559-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 46++(List.range' 515 42++(List.range' 557 2++List.range' 559 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 46++(List.range' 515 42++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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
