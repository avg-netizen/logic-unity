import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart7

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_32 : thirteenthRunCert 32 := by
  let T := thirteenthRunTerm 32
  let S := thirteenthRunTerm 33
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 104++List.range' 261 104),104)
  have A : fromEnd T.1 (T.2+2)=363 := by decide +kernel
  have E : P.getD (363-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 104) = some (List.range' 133 104) := by
    exact apEntry_old_run T.1 T.2 133 104 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 261 761 98
      ([]) ((List.range' 359 6++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) (List.range' 261 104) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 359 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 359 877 2
      (List.range' 261 98) ((List.range' 361 4++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 104++List.range' 761 98)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 361 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 361 882 2
      (List.range' 261 100) ((List.range' 363 2++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 104++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 363 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 363 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+363-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 104++(List.range' 261 98++(List.range' 359 2++(List.range' 361 2++List.range' 363 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 104++(List.range' 761 98++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_33 : thirteenthRunCert 33 := by
  let T := thirteenthRunTerm 33
  let S := thirteenthRunTerm 34
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++List.range' 133 104)))),104)
  have A : fromEnd T.1 (T.2+2)=235 := by decide +kernel
  have E : P.getD (235-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 36) = some (List.range' 71 36) := by
    exact apEntry_old_run T.1 T.2 71 36 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 98) = some (List.range' 761 98) := by
    exact apEntry_lookup_run T.1 T.2 133 761 98
      ([]) ((List.range' 231 6++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) (List.range' 133 104) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 231 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 231 877 2
      (List.range' 133 98) ((List.range' 233 4++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 104++List.range' 761 98)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 233 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 233 882 2
      (List.range' 133 100) ((List.range' 235 2++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 104++(List.range' 761 98++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 235 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 235 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+235-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++(List.range' 133 98++(List.range' 231 2++(List.range' 233 2++List.range' 235 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++(List.range' 761 98++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (optMap_append_some (apEntry T.1 T.2) slice6 (slice7)))))))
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


theorem thirteenth_run_cert_34 : thirteenthRunCert 34 := by
  let T := thirteenthRunTerm 34
  let S := thirteenthRunTerm 35
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 24++(List.range' 68 2++List.range' 71 36)))),38)
  have A : fromEnd T.1 (T.2+2)=105 := by decide +kernel
  have E : P.getD (105-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 36++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 36)))) ((List.range' 765 94++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 36++(List.range' 761 98++(List.range' 877 2++List.range' 882 4))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++List.range' 761 4))))) ((List.range' 775 84++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 24) = some (List.range' 775 24) := by
    exact apEntry_lookup_run T.1 T.2 16 775 24
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 40 30++(List.range' 71 36++(List.range' 761 98++(List.range' 877 2++List.range' 882 4))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++List.range' 761 14))))) ((List.range' 799 60++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 36++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++List.range' 761 66))))) ((List.range' 829 30++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 30) = some (List.range' 829 30) := by
    exact apEntry_lookup_run T.1 T.2 71 829 30
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 101 6++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++List.range' 761 68))))) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 101 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 101 877 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 30)))) ((List.range' 103 4++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++List.range' 761 98))))) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 103 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 103 882 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 32)))) ((List.range' 105 2++(List.range' 761 98++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 36++(List.range' 761 98++List.range' 877 2)))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 105 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 105 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+105-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 24++(List.range' 68 2++(List.range' 71 30++(List.range' 101 2++(List.range' 103 2++List.range' 105 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 24++(List.range' 827 2++(List.range' 829 30++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (optMap_append_some (apEntry T.1 T.2) slice5 (optMap_append_some (apEntry T.1 T.2) slice6 (slice7)))))))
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


theorem thirteenth_run_cert_35 : thirteenthRunCert 35 := by
  let T := thirteenthRunTerm 35
  let S := thirteenthRunTerm 36
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 38++List.range' 761 38),38)
  have A : fromEnd T.1 (T.2+2)=797 := by decide +kernel
  have E : P.getD (797-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 38) = some (List.range' 639 38) := by
    exact apEntry_old_run T.1 T.2 639 38 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 761 827 32
      ([]) ((List.range' 793 6++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) (List.range' 761 38) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 793 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 793 877 2
      (List.range' 761 32) ((List.range' 795 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 761 38++List.range' 827 32)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 795 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 795 882 2
      (List.range' 761 34) ((List.range' 797 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 761 38++(List.range' 827 32++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 797 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 797 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+797-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 38++(List.range' 761 32++(List.range' 793 2++(List.range' 795 2++List.range' 797 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 38++(List.range' 827 32++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
