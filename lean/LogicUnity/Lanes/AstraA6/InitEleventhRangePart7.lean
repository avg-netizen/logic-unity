import LogicUnity.Lanes.AstraA6.InitEleventhRangePart6

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_28 : eleventhRunCert 28 := by
  let T := eleventhRunTerm 28
  let S := eleventhRunTerm 29
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 515 105++List.range' 639 105),105)
  have A : fromEnd T.1 (T.2+2)=742 := by decide +kernel
  have E : P.getD (742-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 105) = some (List.range' 515 105) := by
    exact apEntry_old_run T.1 T.2 515 105 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 639 761 98
      ([]) ((List.range' 737 7++(List.range' 761 98++List.range' 877 7))) (List.range' 639 105) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 737 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 737 877 5
      (List.range' 639 98) ((List.range' 742 2++(List.range' 761 98++List.range' 877 7))) ((List.range' 639 105++List.range' 761 98)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 742 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 742 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+742-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 105++(List.range' 639 98++(List.range' 737 5++List.range' 742 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 105++(List.range' 761 98++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_29 : eleventhRunCert 29 := by
  let T := eleventhRunTerm 29
  let S := eleventhRunTerm 30
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 389 105++List.range' 515 105),105)
  have A : fromEnd T.1 (T.2+2)=618 := by decide +kernel
  have E : P.getD (618-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 105) = some (List.range' 389 105) := by
    exact apEntry_old_run T.1 T.2 389 105 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 515 761 98
      ([]) ((List.range' 613 7++(List.range' 761 98++List.range' 877 7))) (List.range' 515 105) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 613 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 613 877 5
      (List.range' 515 98) ((List.range' 618 2++(List.range' 761 98++List.range' 877 7))) ((List.range' 515 105++List.range' 761 98)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 618 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 618 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+618-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 105++(List.range' 515 98++(List.range' 613 5++List.range' 618 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 105++(List.range' 761 98++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_30 : eleventhRunCert 30 := by
  let T := eleventhRunTerm 30
  let S := eleventhRunTerm 31
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 261 105++List.range' 389 105),105)
  have A : fromEnd T.1 (T.2+2)=492 := by decide +kernel
  have E : P.getD (492-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 105) = some (List.range' 261 105) := by
    exact apEntry_old_run T.1 T.2 261 105 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 389 761 98
      ([]) ((List.range' 487 7++(List.range' 761 98++List.range' 877 7))) (List.range' 389 105) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 487 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 487 877 5
      (List.range' 389 98) ((List.range' 492 2++(List.range' 761 98++List.range' 877 7))) ((List.range' 389 105++List.range' 761 98)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 492 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 492 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+492-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 105++(List.range' 389 98++(List.range' 487 5++List.range' 492 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 105++(List.range' 761 98++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_31 : eleventhRunCert 31 := by
  let T := eleventhRunTerm 31
  let S := eleventhRunTerm 32
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 133 105++List.range' 261 105),105)
  have A : fromEnd T.1 (T.2+2)=364 := by decide +kernel
  have E : P.getD (364-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 105) = some (List.range' 133 105) := by
    exact apEntry_old_run T.1 T.2 133 105 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 261 761 98
      ([]) ((List.range' 359 7++(List.range' 761 98++List.range' 877 7))) (List.range' 261 105) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 359 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 359 877 5
      (List.range' 261 98) ((List.range' 364 2++(List.range' 761 98++List.range' 877 7))) ((List.range' 261 105++List.range' 761 98)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 364 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 364 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+364-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 105++(List.range' 261 98++(List.range' 359 5++List.range' 364 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 105++(List.range' 761 98++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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
