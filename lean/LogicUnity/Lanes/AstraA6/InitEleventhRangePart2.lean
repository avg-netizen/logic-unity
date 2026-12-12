import LogicUnity.Lanes.AstraA6.InitEleventhRangePart1

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_8 : eleventhRunCert 8 := by
  let T := eleventhRunTerm 8
  let S := eleventhRunTerm 9
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 389 57++List.range' 515 57),57)
  have A : fromEnd T.1 (T.2+2)=570 := by decide +kernel
  have E : P.getD (570-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 57) = some (List.range' 389 57) := by
    exact apEntry_old_run T.1 T.2 389 57 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 55) = some (List.range' 827 55) := by
    exact apEntry_lookup_run T.1 T.2 515 827 55
      ([]) ((List.range' 570 2++List.range' 827 57)) (List.range' 515 57) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 570 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 570 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+570-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 57++(List.range' 515 55++List.range' 570 2)) := by decide +kernel
  have sx : S.1=(List.range' 389 57++(List.range' 827 55++List.range' 882 2)) := by decide +kernel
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


theorem eleventh_run_cert_9 : eleventhRunCert 9 := by
  let T := eleventhRunTerm 9
  let S := eleventhRunTerm 10
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 261 57++List.range' 389 57),57)
  have A : fromEnd T.1 (T.2+2)=444 := by decide +kernel
  have E : P.getD (444-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 57) = some (List.range' 261 57) := by
    exact apEntry_old_run T.1 T.2 261 57 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 55) = some (List.range' 827 55) := by
    exact apEntry_lookup_run T.1 T.2 389 827 55
      ([]) ((List.range' 444 2++List.range' 827 57)) (List.range' 389 57) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 444 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 444 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+444-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 57++(List.range' 389 55++List.range' 444 2)) := by decide +kernel
  have sx : S.1=(List.range' 261 57++(List.range' 827 55++List.range' 882 2)) := by decide +kernel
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


theorem eleventh_run_cert_10 : eleventhRunCert 10 := by
  let T := eleventhRunTerm 10
  let S := eleventhRunTerm 11
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 133 57++List.range' 261 57),57)
  have A : fromEnd T.1 (T.2+2)=316 := by decide +kernel
  have E : P.getD (316-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 57) = some (List.range' 133 57) := by
    exact apEntry_old_run T.1 T.2 133 57 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 55) = some (List.range' 827 55) := by
    exact apEntry_lookup_run T.1 T.2 261 827 55
      ([]) ((List.range' 316 2++List.range' 827 57)) (List.range' 261 57) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 316 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 316 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+316-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 57++(List.range' 261 55++List.range' 316 2)) := by decide +kernel
  have sx : S.1=(List.range' 133 57++(List.range' 827 55++List.range' 882 2)) := by decide +kernel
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


theorem eleventh_run_cert_11 : eleventhRunCert 11 := by
  let T := eleventhRunTerm 11
  let S := eleventhRunTerm 12
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 43++List.range' 133 57))),57)
  have A : fromEnd T.1 (T.2+2)=188 := by decide +kernel
  have E : P.getD (188-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 43) = some (List.range' 16 43) := by
    exact apEntry_old_run T.1 T.2 16 43 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 55) = some (List.range' 827 55) := by
    exact apEntry_lookup_run T.1 T.2 133 827 55
      ([]) ((List.range' 188 2++List.range' 827 57)) (List.range' 133 57) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 188 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 188 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+188-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 43++(List.range' 133 55++List.range' 188 2)))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 43++(List.range' 827 55++List.range' 882 2)))) := by decide +kernel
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
