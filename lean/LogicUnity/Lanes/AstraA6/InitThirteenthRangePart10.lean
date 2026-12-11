import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart9

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_40 : thirteenthRunCert 40 := by
  let T := thirteenthRunTerm 40
  let S := thirteenthRunTerm 41
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 24++List.range' 133 38))),38)
  have A : fromEnd T.1 (T.2+2)=169 := by decide +kernel
  have E : P.getD (169-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 24) = some (List.range' 16 24) := by
    exact apEntry_old_run T.1 T.2 16 24 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 133 827 32
      ([]) ((List.range' 165 6++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) (List.range' 133 38) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 165 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 165 877 2
      (List.range' 133 32) ((List.range' 167 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 38++List.range' 827 32)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 167 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 167 882 2
      (List.range' 133 34) ((List.range' 169 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 133 38++(List.range' 827 32++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 169 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 169 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+169-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 24++(List.range' 133 32++(List.range' 165 2++(List.range' 167 2++List.range' 169 2)))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 24++(List.range' 827 32++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))))) := by decide +kernel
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


theorem thirteenth_run_cert_41 : thirteenthRunCert 41 := by
  let T := thirteenthRunTerm 41
  let S := thirteenthRunTerm 42
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 22 6++List.range' 34 6),6)
  have A : fromEnd T.1 (T.2+2)=38 := by decide +kernel
  have E : P.getD (38-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 22 6) = some (List.range' 847 6) := by
    exact apEntry_lookup_run T.1 T.2 22 847 6
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 28 12++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 24++List.range' 827 20)))) ((List.range' 853 6++(List.range' 877 2++List.range' 882 4)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 34 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 34 877 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 36 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 24++List.range' 827 32)))) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 36 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 36 882 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 20))) ((List.range' 38 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 24++(List.range' 827 32++List.range' 877 2))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 38 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 38 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+38-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 22 6++(List.range' 34 2++(List.range' 36 2++List.range' 38 2))) := by decide +kernel
  have sx : S.1=(List.range' 847 6++(List.range' 877 2++(List.range' 882 2++List.range' 884 2))) := by decide +kernel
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


theorem thirteenth_run_cert_42 : thirteenthRunCert 42 := by
  let T := thirteenthRunTerm 42
  let S := thirteenthRunTerm 43
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 92++List.range' 761 92),92)
  have A : fromEnd T.1 (T.2+2)=851 := by decide +kernel
  have E : P.getD (851-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 92) = some (List.range' 639 92) := by
    exact apEntry_old_run T.1 T.2 639 92 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 86) = some (List.range' 761 86) := by
    exact apEntry_old_run T.1 T.2 761 86 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 847 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 847 877 2
      ([]) ((List.range' 849 4++(List.range' 877 2++List.range' 882 4))) (List.range' 847 6) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 849 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 849 882 2
      (List.range' 847 2) ((List.range' 851 2++(List.range' 877 2++List.range' 882 4))) ((List.range' 847 6++List.range' 877 2)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 851 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 851 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+851-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 92++(List.range' 761 86++(List.range' 847 2++(List.range' 849 2++List.range' 851 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 92++(List.range' 761 86++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_43 : thirteenthRunCert 43 := by
  let T := thirteenthRunTerm 43
  let S := thirteenthRunTerm 44
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 92++List.range' 639 92),92)
  have A : fromEnd T.1 (T.2+2)=729 := by decide +kernel
  have E : P.getD (729-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 92) = some (List.range' 515 92) := by
    exact apEntry_old_run T.1 T.2 515 92 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 639 761 86
      ([]) ((List.range' 725 6++(List.range' 761 86++(List.range' 877 2++List.range' 882 4)))) (List.range' 639 92) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 725 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 725 877 2
      (List.range' 639 86) ((List.range' 727 4++(List.range' 761 86++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 92++List.range' 761 86)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 727 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 727 882 2
      (List.range' 639 88) ((List.range' 729 2++(List.range' 761 86++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 92++(List.range' 761 86++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 729 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 729 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+729-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 92++(List.range' 639 86++(List.range' 725 2++(List.range' 727 2++List.range' 729 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 92++(List.range' 761 86++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
