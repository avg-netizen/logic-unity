import LogicUnity.Lanes.AstraA6.InitEleventhRangePart2

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_12 : eleventhRunCert 12 := by
  let T := eleventhRunTerm 12
  let S := eleventhRunTerm 13
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 44 7++List.range' 52 7),7)
  have A : fromEnd T.1 (T.2+2)=57 := by decide +kernel
  have E : P.getD (57-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 44 7) = some (List.range' 869 7) := by
    exact apEntry_lookup_run T.1 T.2 44 869 7
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 51 8++List.range' 827 57)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 43++List.range' 827 42)))) (List.range' 876 8)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 52 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 52 877 5
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 57 2++List.range' 827 57)) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 43++List.range' 827 50)))) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 57 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 57 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+57-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 44 7++(List.range' 52 5++List.range' 57 2)) := by decide +kernel
  have sx : S.1=(List.range' 869 7++(List.range' 877 5++List.range' 882 2)) := by decide +kernel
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


theorem eleventh_run_cert_13 : eleventhRunCert 13 := by
  let T := eleventhRunTerm 13
  let S := eleventhRunTerm 14
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 639 115++List.range' 761 115),115)
  have A : fromEnd T.1 (T.2+2)=874 := by decide +kernel
  have E : P.getD (874-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 115) = some (List.range' 639 115) := by
    exact apEntry_old_run T.1 T.2 639 115 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 108) = some (List.range' 761 108) := by
    exact apEntry_old_run T.1 T.2 761 108 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 869 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 869 877 5
      ([]) ((List.range' 874 2++List.range' 877 7)) (List.range' 869 7) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 874 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 874 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+874-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 115++(List.range' 761 108++(List.range' 869 5++List.range' 874 2))) := by decide +kernel
  have sx : S.1=(List.range' 639 115++(List.range' 761 108++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_14 : eleventhRunCert 14 := by
  let T := eleventhRunTerm 14
  let S := eleventhRunTerm 15
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 515 115++List.range' 639 115),115)
  have A : fromEnd T.1 (T.2+2)=752 := by decide +kernel
  have E : P.getD (752-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 115) = some (List.range' 515 115) := by
    exact apEntry_old_run T.1 T.2 515 115 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 639 761 108
      ([]) ((List.range' 747 7++(List.range' 761 108++List.range' 877 7))) (List.range' 639 115) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 747 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 747 877 5
      (List.range' 639 108) ((List.range' 752 2++(List.range' 761 108++List.range' 877 7))) ((List.range' 639 115++List.range' 761 108)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 752 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 752 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+752-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 115++(List.range' 639 108++(List.range' 747 5++List.range' 752 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 115++(List.range' 761 108++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_15 : eleventhRunCert 15 := by
  let T := eleventhRunTerm 15
  let S := eleventhRunTerm 16
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 389 115++List.range' 515 115),115)
  have A : fromEnd T.1 (T.2+2)=628 := by decide +kernel
  have E : P.getD (628-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 115) = some (List.range' 389 115) := by
    exact apEntry_old_run T.1 T.2 389 115 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 515 761 108
      ([]) ((List.range' 623 7++(List.range' 761 108++List.range' 877 7))) (List.range' 515 115) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 623 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 623 877 5
      (List.range' 515 108) ((List.range' 628 2++(List.range' 761 108++List.range' 877 7))) ((List.range' 515 115++List.range' 761 108)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 628 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 628 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+628-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 115++(List.range' 515 108++(List.range' 623 5++List.range' 628 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 115++(List.range' 761 108++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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
