import LogicUnity.Lanes.AstraA6.InitEighthRangePart5

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem eighth_run_cert_24 : eighthRunCert 24 := by
  let T := eighthRunTerm 24
  let S := eighthRunTerm 25
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 22 4++List.range' 34 4),4)
  have A : fromEnd T.1 (T.2+2)=36 := by decide +kernel
  have E : P.getD (36-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 22 4) = some (List.range' 535 4) := by
    exact apEntry_lookup_run T.1 T.2 22 535 4
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 26 12++(List.range' 515 32++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++List.range' 515 20)))) ((List.range' 539 8++List.range' 639 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 34 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 34 639 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 36 2++(List.range' 515 32++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 22++List.range' 515 32)))) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 36 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 36 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+36-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 22 4++(List.range' 34 2++List.range' 36 2)) := by decide +kernel
  have sx : S.1=(List.range' 535 4++(List.range' 639 2++List.range' 641 2)) := by decide +kernel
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


theorem eighth_run_cert_25 : eighthRunCert 25 := by
  let T := eighthRunTerm 25
  let S := eighthRunTerm 26
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 389 24++List.range' 515 24),24)
  have A : fromEnd T.1 (T.2+2)=537 := by decide +kernel
  have E : P.getD (537-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 24) = some (List.range' 389 24) := by
    exact apEntry_old_run T.1 T.2 389 24 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 20) = some (List.range' 515 20) := by
    exact apEntry_old_run T.1 T.2 515 20 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 535 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 535 639 2
      ([]) ((List.range' 537 2++List.range' 639 4)) (List.range' 535 4) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 537 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 537 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+537-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 24++(List.range' 515 20++(List.range' 535 2++List.range' 537 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 24++(List.range' 515 20++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_26 : eighthRunCert 26 := by
  let T := eighthRunTerm 26
  let S := eighthRunTerm 27
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 261 24++List.range' 389 24),24)
  have A : fromEnd T.1 (T.2+2)=411 := by decide +kernel
  have E : P.getD (411-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 24) = some (List.range' 261 24) := by
    exact apEntry_old_run T.1 T.2 261 24 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 20) = some (List.range' 515 20) := by
    exact apEntry_lookup_run T.1 T.2 389 515 20
      ([]) ((List.range' 409 4++(List.range' 515 20++List.range' 639 4))) (List.range' 389 24) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 409 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 409 639 2
      (List.range' 389 20) ((List.range' 411 2++(List.range' 515 20++List.range' 639 4))) ((List.range' 389 24++List.range' 515 20)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 411 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 411 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+411-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 24++(List.range' 389 20++(List.range' 409 2++List.range' 411 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 24++(List.range' 515 20++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_27 : eighthRunCert 27 := by
  let T := eighthRunTerm 27
  let S := eighthRunTerm 28
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 133 24++List.range' 261 24),24)
  have A : fromEnd T.1 (T.2+2)=283 := by decide +kernel
  have E : P.getD (283-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 24) = some (List.range' 133 24) := by
    exact apEntry_old_run T.1 T.2 133 24 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 20) = some (List.range' 515 20) := by
    exact apEntry_lookup_run T.1 T.2 261 515 20
      ([]) ((List.range' 281 4++(List.range' 515 20++List.range' 639 4))) (List.range' 261 24) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 281 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 281 639 2
      (List.range' 261 20) ((List.range' 283 2++(List.range' 515 20++List.range' 639 4))) ((List.range' 261 24++List.range' 515 20)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 283 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 283 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+283-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 24++(List.range' 261 20++(List.range' 281 2++List.range' 283 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 24++(List.range' 515 20++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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
