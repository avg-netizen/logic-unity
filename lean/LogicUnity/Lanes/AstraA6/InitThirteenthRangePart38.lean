import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart37

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_152 : thirteenthRunCert 152 := by
  let T := thirteenthRunTerm 152
  let S := thirteenthRunTerm 153
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 8++List.range' 261 8),8)
  have A : fromEnd T.1 (T.2+2)=267 := by decide +kernel
  have E : P.getD (267-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 133 8) := by
    exact apEntry_old_run T.1 T.2 133 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 3) = some (List.range' 827 3) := by
    exact apEntry_lookup_run T.1 T.2 261 827 3
      ([]) ((List.range' 264 5++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 8) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 264 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 264 877 2
      (List.range' 261 3) ((List.range' 266 3++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 8++List.range' 827 3)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 266 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 266 883 1
      (List.range' 261 5) ((List.range' 267 2++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 8++(List.range' 827 3++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 267 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 267 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+267-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 8++(List.range' 261 3++(List.range' 264 2++(List.range' 266 1++List.range' 267 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 8++(List.range' 827 3++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_153 : thirteenthRunCert 153 := by
  let T := thirteenthRunTerm 153
  let S := thirteenthRunTerm 154
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 4++List.range' 133 8)),8)
  have A : fromEnd T.1 (T.2+2)=139 := by decide +kernel
  have E : P.getD (139-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 4) = some (List.range' 5 4) := by
    exact apEntry_old_run T.1 T.2 5 4 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 3) = some (List.range' 827 3) := by
    exact apEntry_lookup_run T.1 T.2 133 827 3
      ([]) ((List.range' 136 5++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) (List.range' 133 8) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 136 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 136 877 2
      (List.range' 133 3) ((List.range' 138 3++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 8++List.range' 827 3)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 138 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 138 883 1
      (List.range' 133 5) ((List.range' 139 2++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 8++(List.range' 827 3++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 139 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 139 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+139-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 4++(List.range' 133 3++(List.range' 136 2++(List.range' 138 1++List.range' 139 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 4++(List.range' 827 3++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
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
