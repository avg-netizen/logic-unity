import LogicUnity.Lanes.AstraA6.InitEleventhRangePart3

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_16 : eleventhRunCert 16 := by
  let T := eleventhRunTerm 16
  let S := eleventhRunTerm 17
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 261 115++List.range' 389 115),115)
  have A : fromEnd T.1 (T.2+2)=502 := by decide +kernel
  have E : P.getD (502-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 115) = some (List.range' 261 115) := by
    exact apEntry_old_run T.1 T.2 261 115 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 389 761 108
      ([]) ((List.range' 497 7++(List.range' 761 108++List.range' 877 7))) (List.range' 389 115) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 497 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 497 877 5
      (List.range' 389 108) ((List.range' 502 2++(List.range' 761 108++List.range' 877 7))) ((List.range' 389 115++List.range' 761 108)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 502 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 502 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+502-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 115++(List.range' 389 108++(List.range' 497 5++List.range' 502 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 115++(List.range' 761 108++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_17 : eleventhRunCert 17 := by
  let T := eleventhRunTerm 17
  let S := eleventhRunTerm 18
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 133 115++List.range' 261 115),115)
  have A : fromEnd T.1 (T.2+2)=374 := by decide +kernel
  have E : P.getD (374-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 115) = some (List.range' 133 115) := by
    exact apEntry_old_run T.1 T.2 133 115 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 261 761 108
      ([]) ((List.range' 369 7++(List.range' 761 108++List.range' 877 7))) (List.range' 261 115) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 369 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 369 877 5
      (List.range' 261 108) ((List.range' 374 2++(List.range' 761 108++List.range' 877 7))) ((List.range' 261 115++List.range' 761 108)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 374 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 374 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+374-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 115++(List.range' 261 108++(List.range' 369 5++List.range' 374 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 115++(List.range' 761 108++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_18 : eleventhRunCert 18 := by
  let T := eleventhRunTerm 18
  let S := eleventhRunTerm 19
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++List.range' 133 115)))),115)
  have A : fromEnd T.1 (T.2+2)=246 := by decide +kernel
  have E : P.getD (246-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 47) = some (List.range' 71 47) := by
    exact apEntry_old_run T.1 T.2 71 47 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 133 761 108
      ([]) ((List.range' 241 7++(List.range' 761 108++List.range' 877 7))) (List.range' 133 115) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 241 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 241 877 5
      (List.range' 133 108) ((List.range' 246 2++(List.range' 761 108++List.range' 877 7))) ((List.range' 133 115++List.range' 761 108)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 246 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 246 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+246-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++(List.range' 133 108++(List.range' 241 5++List.range' 246 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++(List.range' 761 108++(List.range' 877 5++List.range' 882 2)))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (slice6))))))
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


theorem eleventh_run_cert_19 : eleventhRunCert 19 := by
  let T := eleventhRunTerm 19
  let S := eleventhRunTerm 20
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 35++(List.range' 68 2++List.range' 71 47)))),49)
  have A : fromEnd T.1 (T.2+2)=116 := by decide +kernel
  have E : P.getD (116-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 47++(List.range' 761 108++List.range' 877 7))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 47)))) ((List.range' 765 104++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 47++(List.range' 761 108++List.range' 877 7)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++List.range' 761 4))))) ((List.range' 775 94++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 35) = some (List.range' 775 35) := by
    exact apEntry_lookup_run T.1 T.2 16 775 35
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 51 19++(List.range' 71 47++(List.range' 761 108++List.range' 877 7)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++List.range' 761 14))))) ((List.range' 810 59++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 47++(List.range' 761 108++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++List.range' 761 66))))) ((List.range' 829 40++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 40) = some (List.range' 829 40) := by
    exact apEntry_lookup_run T.1 T.2 71 829 40
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 111 7++(List.range' 761 108++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++List.range' 761 68))))) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 111 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 111 877 5
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 40)))) ((List.range' 116 2++(List.range' 761 108++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 47++List.range' 761 108))))) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 116 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 116 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+116-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 35++(List.range' 68 2++(List.range' 71 40++(List.range' 111 5++List.range' 116 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 35++(List.range' 827 2++(List.range' 829 40++(List.range' 877 5++List.range' 882 2)))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (slice6))))))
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
