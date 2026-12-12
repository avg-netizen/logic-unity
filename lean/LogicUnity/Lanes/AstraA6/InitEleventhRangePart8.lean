import LogicUnity.Lanes.AstraA6.InitEleventhRangePart7

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_32 : eleventhRunCert 32 := by
  let T := eleventhRunTerm 32
  let S := eleventhRunTerm 33
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++List.range' 133 105)))),105)
  have A : fromEnd T.1 (T.2+2)=236 := by decide +kernel
  have E : P.getD (236-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 37) = some (List.range' 71 37) := by
    exact apEntry_old_run T.1 T.2 71 37 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 133 761 98
      ([]) ((List.range' 231 7++(List.range' 761 98++List.range' 877 7))) (List.range' 133 105) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 231 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 231 877 5
      (List.range' 133 98) ((List.range' 236 2++(List.range' 761 98++List.range' 877 7))) ((List.range' 133 105++List.range' 761 98)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 236 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 236 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+236-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++(List.range' 133 98++(List.range' 231 5++List.range' 236 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++(List.range' 761 98++(List.range' 877 5++List.range' 882 2)))))) := by decide +kernel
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


theorem eleventh_run_cert_33 : eleventhRunCert 33 := by
  let T := eleventhRunTerm 33
  let S := eleventhRunTerm 34
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 25++(List.range' 68 2++List.range' 71 37)))),39)
  have A : fromEnd T.1 (T.2+2)=106 := by decide +kernel
  have E : P.getD (106-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 37++(List.range' 761 98++List.range' 877 7))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 37)))) ((List.range' 765 94++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 37++(List.range' 761 98++List.range' 877 7)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++List.range' 761 4))))) ((List.range' 775 84++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 25) = some (List.range' 775 25) := by
    exact apEntry_lookup_run T.1 T.2 16 775 25
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 41 29++(List.range' 71 37++(List.range' 761 98++List.range' 877 7)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++List.range' 761 14))))) ((List.range' 800 59++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 37++(List.range' 761 98++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++List.range' 761 66))))) ((List.range' 829 30++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 30) = some (List.range' 829 30) := by
    exact apEntry_lookup_run T.1 T.2 71 829 30
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 101 7++(List.range' 761 98++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++List.range' 761 68))))) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 101 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 101 877 5
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 30)))) ((List.range' 106 2++(List.range' 761 98++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 37++List.range' 761 98))))) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 106 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 106 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+106-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 25++(List.range' 68 2++(List.range' 71 30++(List.range' 101 5++List.range' 106 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 25++(List.range' 827 2++(List.range' 829 30++(List.range' 877 5++List.range' 882 2)))))) := by decide +kernel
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


theorem eleventh_run_cert_34 : eleventhRunCert 34 := by
  let T := eleventhRunTerm 34
  let S := eleventhRunTerm 35
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 639 39++List.range' 761 39),39)
  have A : fromEnd T.1 (T.2+2)=798 := by decide +kernel
  have E : P.getD (798-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 39) = some (List.range' 639 39) := by
    exact apEntry_old_run T.1 T.2 639 39 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 761 827 32
      ([]) ((List.range' 793 7++(List.range' 827 32++List.range' 877 7))) (List.range' 761 39) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 793 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 793 877 5
      (List.range' 761 32) ((List.range' 798 2++(List.range' 827 32++List.range' 877 7))) ((List.range' 761 39++List.range' 827 32)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 798 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 798 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+798-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 39++(List.range' 761 32++(List.range' 793 5++List.range' 798 2))) := by decide +kernel
  have sx : S.1=(List.range' 639 39++(List.range' 827 32++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_35 : eleventhRunCert 35 := by
  let T := eleventhRunTerm 35
  let S := eleventhRunTerm 36
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 515 39++List.range' 639 39),39)
  have A : fromEnd T.1 (T.2+2)=676 := by decide +kernel
  have E : P.getD (676-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 39) = some (List.range' 515 39) := by
    exact apEntry_old_run T.1 T.2 515 39 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 639 827 32
      ([]) ((List.range' 671 7++(List.range' 827 32++List.range' 877 7))) (List.range' 639 39) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 671 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 671 877 5
      (List.range' 639 32) ((List.range' 676 2++(List.range' 827 32++List.range' 877 7))) ((List.range' 639 39++List.range' 827 32)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 676 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 676 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+676-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 39++(List.range' 639 32++(List.range' 671 5++List.range' 676 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 39++(List.range' 827 32++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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
