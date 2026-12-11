import LogicUnity.Lanes.AstraA6.InitEighthRangePart0

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem eighth_run_cert_4 : eighthRunCert 4 := by
  let T := eighthRunTerm 4
  let S := eighthRunTerm 5
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 58 4++List.range' 64 4),4)
  have A : fromEnd T.1 (T.2+2)=66 := by decide +kernel
  have E : P.getD (66-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 58 4) = some (List.range' 571 4) := by
    exact apEntry_lookup_run T.1 T.2 58 571 4
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 42))) ((List.range' 62 6++(List.range' 515 62++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 52++List.range' 515 56)))) ((List.range' 575 2++List.range' 639 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 64 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 64 639 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 48))) ((List.range' 66 2++(List.range' 515 62++List.range' 639 4))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 52++List.range' 515 62)))) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 66 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 66 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+66-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 58 4++(List.range' 64 2++List.range' 66 2)) := by decide +kernel
  have sx : S.1=(List.range' 571 4++(List.range' 639 2++List.range' 641 2)) := by decide +kernel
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


theorem eighth_run_cert_5 : eighthRunCert 5 := by
  let T := eighthRunTerm 5
  let S := eighthRunTerm 6
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 389 60++List.range' 515 60),60)
  have A : fromEnd T.1 (T.2+2)=573 := by decide +kernel
  have E : P.getD (573-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 60) = some (List.range' 389 60) := by
    exact apEntry_old_run T.1 T.2 389 60 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 56) = some (List.range' 515 56) := by
    exact apEntry_old_run T.1 T.2 515 56 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 571 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 571 639 2
      ([]) ((List.range' 573 2++List.range' 639 4)) (List.range' 571 4) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 573 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 573 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+573-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 60++(List.range' 515 56++(List.range' 571 2++List.range' 573 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 60++(List.range' 515 56++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_6 : eighthRunCert 6 := by
  let T := eighthRunTerm 6
  let S := eighthRunTerm 7
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 261 60++List.range' 389 60),60)
  have A : fromEnd T.1 (T.2+2)=447 := by decide +kernel
  have E : P.getD (447-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 60) = some (List.range' 261 60) := by
    exact apEntry_old_run T.1 T.2 261 60 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 56) = some (List.range' 515 56) := by
    exact apEntry_lookup_run T.1 T.2 389 515 56
      ([]) ((List.range' 445 4++(List.range' 515 56++List.range' 639 4))) (List.range' 389 60) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 445 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 445 639 2
      (List.range' 389 56) ((List.range' 447 2++(List.range' 515 56++List.range' 639 4))) ((List.range' 389 60++List.range' 515 56)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 447 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 447 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+447-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 60++(List.range' 389 56++(List.range' 445 2++List.range' 447 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 60++(List.range' 515 56++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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


theorem eighth_run_cert_7 : eighthRunCert 7 := by
  let T := eighthRunTerm 7
  let S := eighthRunTerm 8
  let P := sixthGapRef
  let D : Row × ℕ := ((List.range' 133 60++List.range' 261 60),60)
  have A : fromEnd T.1 (T.2+2)=319 := by decide +kernel
  have E : P.getD (319-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 60) = some (List.range' 133 60) := by
    exact apEntry_old_run T.1 T.2 133 60 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 56) = some (List.range' 515 56) := by
    exact apEntry_lookup_run T.1 T.2 261 515 56
      ([]) ((List.range' 317 4++(List.range' 515 56++List.range' 639 4))) (List.range' 261 60) (List.range' 639 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 317 2) = some (List.range' 639 2) := by
    exact apEntry_lookup_run T.1 T.2 317 639 2
      (List.range' 261 56) ((List.range' 319 2++(List.range' 515 56++List.range' 639 4))) ((List.range' 261 60++List.range' 515 56)) (List.range' 641 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 319 2) = some (List.range' 641 2) := by
    have H := apEntry_new_run T.1 T.2 319 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+319-fromEnd T.1 (T.2+2)=641 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 60++(List.range' 261 56++(List.range' 317 2++List.range' 319 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 60++(List.range' 515 56++(List.range' 639 2++List.range' 641 2))) := by decide +kernel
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
