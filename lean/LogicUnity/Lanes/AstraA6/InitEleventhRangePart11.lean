import LogicUnity.Lanes.AstraA6.InitEleventhRangePart10

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_44 : eleventhRunCert 44 := by
  let T := eleventhRunTerm 44
  let S := eleventhRunTerm 45
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 261 93++List.range' 389 93),93)
  have A : fromEnd T.1 (T.2+2)=480 := by decide +kernel
  have E : P.getD (480-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 93) = some (List.range' 261 93) := by
    exact apEntry_old_run T.1 T.2 261 93 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 389 761 86
      ([]) ((List.range' 475 7++(List.range' 761 86++List.range' 877 7))) (List.range' 389 93) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 475 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 475 877 5
      (List.range' 389 86) ((List.range' 480 2++(List.range' 761 86++List.range' 877 7))) ((List.range' 389 93++List.range' 761 86)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 480 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 480 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+480-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 93++(List.range' 389 86++(List.range' 475 5++List.range' 480 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 93++(List.range' 761 86++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_45 : eleventhRunCert 45 := by
  let T := eleventhRunTerm 45
  let S := eleventhRunTerm 46
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 133 93++List.range' 261 93),93)
  have A : fromEnd T.1 (T.2+2)=352 := by decide +kernel
  have E : P.getD (352-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 93) = some (List.range' 133 93) := by
    exact apEntry_old_run T.1 T.2 133 93 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 261 761 86
      ([]) ((List.range' 347 7++(List.range' 761 86++List.range' 877 7))) (List.range' 261 93) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 347 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 347 877 5
      (List.range' 261 86) ((List.range' 352 2++(List.range' 761 86++List.range' 877 7))) ((List.range' 261 93++List.range' 761 86)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 352 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 352 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+352-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 93++(List.range' 261 86++(List.range' 347 5++List.range' 352 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 93++(List.range' 761 86++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_46 : eleventhRunCert 46 := by
  let T := eleventhRunTerm 46
  let S := eleventhRunTerm 47
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++List.range' 133 93)))),93)
  have A : fromEnd T.1 (T.2+2)=224 := by decide +kernel
  have E : P.getD (224-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 25) = some (List.range' 71 25) := by
    exact apEntry_old_run T.1 T.2 71 25 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 133 761 86
      ([]) ((List.range' 219 7++(List.range' 761 86++List.range' 877 7))) (List.range' 133 93) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 219 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 219 877 5
      (List.range' 133 86) ((List.range' 224 2++(List.range' 761 86++List.range' 877 7))) ((List.range' 133 93++List.range' 761 86)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 224 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 224 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+224-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++(List.range' 133 86++(List.range' 219 5++List.range' 224 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++(List.range' 761 86++(List.range' 877 5++List.range' 882 2)))))) := by decide +kernel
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


theorem eleventh_run_cert_47 : eleventhRunCert 47 := by
  let T := eleventhRunTerm 47
  let S := eleventhRunTerm 48
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 13++(List.range' 68 2++List.range' 71 25)))),27)
  have A : fromEnd T.1 (T.2+2)=94 := by decide +kernel
  have E : P.getD (94-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 25++(List.range' 761 86++List.range' 877 7))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 25)))) ((List.range' 765 82++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 25++(List.range' 761 86++List.range' 877 7)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++List.range' 761 4))))) ((List.range' 775 72++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 13) = some (List.range' 775 13) := by
    exact apEntry_lookup_run T.1 T.2 16 775 13
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 29 41++(List.range' 71 25++(List.range' 761 86++List.range' 877 7)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++List.range' 761 14))))) ((List.range' 788 59++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 25++(List.range' 761 86++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++List.range' 761 66))))) ((List.range' 829 18++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 18) = some (List.range' 829 18) := by
    exact apEntry_lookup_run T.1 T.2 71 829 18
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 89 7++(List.range' 761 86++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++List.range' 761 68))))) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 89 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 89 877 5
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 18)))) ((List.range' 94 2++(List.range' 761 86++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 25++List.range' 761 86))))) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 94 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 94 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+94-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 13++(List.range' 68 2++(List.range' 71 18++(List.range' 89 5++List.range' 94 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 13++(List.range' 827 2++(List.range' 829 18++(List.range' 877 5++List.range' 882 2)))))) := by decide +kernel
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
