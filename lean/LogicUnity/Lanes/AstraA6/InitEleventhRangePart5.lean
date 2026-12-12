import LogicUnity.Lanes.AstraA6.InitEleventhRangePart4

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_20 : eleventhRunCert 20 := by
  let T := eleventhRunTerm 20
  let S := eleventhRunTerm 21
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 639 49++List.range' 761 49),49)
  have A : fromEnd T.1 (T.2+2)=808 := by decide +kernel
  have E : P.getD (808-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 49) = some (List.range' 639 49) := by
    exact apEntry_old_run T.1 T.2 639 49 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 761 827 42
      ([]) ((List.range' 803 7++(List.range' 827 42++List.range' 877 7))) (List.range' 761 49) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 803 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 803 877 5
      (List.range' 761 42) ((List.range' 808 2++(List.range' 827 42++List.range' 877 7))) ((List.range' 761 49++List.range' 827 42)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 808 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 808 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+808-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 49++(List.range' 761 42++(List.range' 803 5++List.range' 808 2))) := by decide +kernel
  have sx : S.1=(List.range' 639 49++(List.range' 827 42++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_21 : eleventhRunCert 21 := by
  let T := eleventhRunTerm 21
  let S := eleventhRunTerm 22
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 515 49++List.range' 639 49),49)
  have A : fromEnd T.1 (T.2+2)=686 := by decide +kernel
  have E : P.getD (686-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 49) = some (List.range' 515 49) := by
    exact apEntry_old_run T.1 T.2 515 49 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 639 827 42
      ([]) ((List.range' 681 7++(List.range' 827 42++List.range' 877 7))) (List.range' 639 49) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 681 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 681 877 5
      (List.range' 639 42) ((List.range' 686 2++(List.range' 827 42++List.range' 877 7))) ((List.range' 639 49++List.range' 827 42)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 686 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 686 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+686-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 49++(List.range' 639 42++(List.range' 681 5++List.range' 686 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 49++(List.range' 827 42++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_22 : eleventhRunCert 22 := by
  let T := eleventhRunTerm 22
  let S := eleventhRunTerm 23
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 389 49++List.range' 515 49),49)
  have A : fromEnd T.1 (T.2+2)=562 := by decide +kernel
  have E : P.getD (562-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 49) = some (List.range' 389 49) := by
    exact apEntry_old_run T.1 T.2 389 49 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 515 827 42
      ([]) ((List.range' 557 7++(List.range' 827 42++List.range' 877 7))) (List.range' 515 49) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 557 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 557 877 5
      (List.range' 515 42) ((List.range' 562 2++(List.range' 827 42++List.range' 877 7))) ((List.range' 515 49++List.range' 827 42)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 562 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 562 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+562-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 49++(List.range' 515 42++(List.range' 557 5++List.range' 562 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 49++(List.range' 827 42++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_23 : eleventhRunCert 23 := by
  let T := eleventhRunTerm 23
  let S := eleventhRunTerm 24
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 261 49++List.range' 389 49),49)
  have A : fromEnd T.1 (T.2+2)=436 := by decide +kernel
  have E : P.getD (436-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 49) = some (List.range' 261 49) := by
    exact apEntry_old_run T.1 T.2 261 49 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 42) = some (List.range' 827 42) := by
    exact apEntry_lookup_run T.1 T.2 389 827 42
      ([]) ((List.range' 431 7++(List.range' 827 42++List.range' 877 7))) (List.range' 389 49) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 431 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 431 877 5
      (List.range' 389 42) ((List.range' 436 2++(List.range' 827 42++List.range' 877 7))) ((List.range' 389 49++List.range' 827 42)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 436 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 436 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+436-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 49++(List.range' 389 42++(List.range' 431 5++List.range' 436 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 49++(List.range' 827 42++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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
