import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart14

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_60 : thirteenthRunCert 60 := by
  let T := thirteenthRunTerm 60
  let S := thirteenthRunTerm 61
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 80++List.range' 261 80),80)
  have A : fromEnd T.1 (T.2+2)=339 := by decide +kernel
  have E : P.getD (339-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 80) = some (List.range' 133 80) := by
    exact apEntry_old_run T.1 T.2 133 80 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 261 761 74
      ([]) ((List.range' 335 6++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) (List.range' 261 80) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 335 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 335 877 2
      (List.range' 261 74) ((List.range' 337 4++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 80++List.range' 761 74)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 337 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 337 882 2
      (List.range' 261 76) ((List.range' 339 2++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 80++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 339 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 339 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+339-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 80++(List.range' 261 74++(List.range' 335 2++(List.range' 337 2++List.range' 339 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 80++(List.range' 761 74++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_61 : thirteenthRunCert 61 := by
  let T := thirteenthRunTerm 61
  let S := thirteenthRunTerm 62
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++List.range' 133 80)))),80)
  have A : fromEnd T.1 (T.2+2)=211 := by decide +kernel
  have E : P.getD (211-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 12) = some (List.range' 71 12) := by
    exact apEntry_old_run T.1 T.2 71 12 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 74) = some (List.range' 761 74) := by
    exact apEntry_lookup_run T.1 T.2 133 761 74
      ([]) ((List.range' 207 6++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) (List.range' 133 80) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 207 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 207 877 2
      (List.range' 133 74) ((List.range' 209 4++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 80++List.range' 761 74)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 209 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 209 882 2
      (List.range' 133 76) ((List.range' 211 2++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 80++(List.range' 761 74++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 211 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 211 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+211-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++(List.range' 133 74++(List.range' 207 2++(List.range' 209 2++List.range' 211 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++(List.range' 761 74++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))))))) := by decide +kernel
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


theorem thirteenth_run_cert_62 : thirteenthRunCert 62 := by
  let T := thirteenthRunTerm 62
  let S := thirteenthRunTerm 63
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 68 2++List.range' 71 12))),14)
  have A : fromEnd T.1 (T.2+2)=81 := by decide +kernel
  have E : P.getD (81-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 12++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 12)))) ((List.range' 765 70++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 12++(List.range' 761 74++(List.range' 877 2++List.range' 882 4))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++List.range' 761 4))))) ((List.range' 775 60++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 12++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++List.range' 761 66))))) ((List.range' 829 6++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 6) = some (List.range' 829 6) := by
    exact apEntry_lookup_run T.1 T.2 71 829 6
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 77 6++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++List.range' 761 68))))) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 77 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 77 877 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 6)))) ((List.range' 79 4++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++List.range' 761 74))))) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 79 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 79 882 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 8)))) ((List.range' 81 2++(List.range' 761 74++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 12++(List.range' 761 74++List.range' 877 2)))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 81 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 81 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+81-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 68 2++(List.range' 71 6++(List.range' 77 2++(List.range' 79 2++List.range' 81 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 827 2++(List.range' 829 6++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))))) := by decide +kernel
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


theorem thirteenth_run_cert_63 : thirteenthRunCert 63 := by
  let T := thirteenthRunTerm 63
  let S := thirteenthRunTerm 64
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 14++List.range' 761 14),14)
  have A : fromEnd T.1 (T.2+2)=773 := by decide +kernel
  have E : P.getD (773-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 14) = some (List.range' 639 14) := by
    exact apEntry_old_run T.1 T.2 639 14 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 761 827 8
      ([]) ((List.range' 769 6++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) (List.range' 761 14) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 769 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 769 877 2
      (List.range' 761 8) ((List.range' 771 4++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 761 14++List.range' 827 8)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 771 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 771 882 2
      (List.range' 761 10) ((List.range' 773 2++(List.range' 827 8++(List.range' 877 2++List.range' 882 4)))) ((List.range' 761 14++(List.range' 827 8++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 773 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 773 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+773-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 14++(List.range' 761 8++(List.range' 769 2++(List.range' 771 2++List.range' 773 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 14++(List.range' 827 8++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
