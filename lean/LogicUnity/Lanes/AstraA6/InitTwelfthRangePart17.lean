import LogicUnity.Lanes.AstraA6.InitTwelfthRangePart16

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem twelfth_run_cert_68 : twelfthRunCert 68 := by
  let T := twelfthRunTerm 68
  let S := twelfthRunTerm 69
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++List.range' 133 14)),14)
  have A : fromEnd T.1 (T.2+2)=145 := by decide +kernel
  have E : P.getD (145-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 133 8) = some (List.range' 827 8) := by
    exact apEntry_lookup_run T.1 T.2 133 827 8
      ([]) ((List.range' 141 6++(List.range' 827 8++(List.range' 877 2++List.range' 881 4)))) (List.range' 133 14) ((List.range' 877 2++List.range' 881 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 141 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 141 877 2
      (List.range' 133 8) ((List.range' 143 4++(List.range' 827 8++(List.range' 877 2++List.range' 881 4)))) ((List.range' 133 14++List.range' 827 8)) (List.range' 881 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 143 2) = some (List.range' 881 2) := by
    exact apEntry_lookup_run T.1 T.2 143 881 2
      (List.range' 133 10) ((List.range' 145 2++(List.range' 827 8++(List.range' 877 2++List.range' 881 4)))) ((List.range' 133 14++(List.range' 827 8++List.range' 877 2))) (List.range' 883 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 145 2) = some (List.range' 883 2) := by
    have H := apEntry_new_run T.1 T.2 145 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+145-fromEnd T.1 (T.2+2)=883 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 133 8++(List.range' 141 2++(List.range' 143 2++List.range' 145 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 827 8++(List.range' 877 2++(List.range' 881 2++List.range' 883 2))))) := by decide +kernel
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


theorem twelfth_run_cert_69 : twelfthRunCert 69 := by
  let T := twelfthRunTerm 69
  let S := twelfthRunTerm 70
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0]))
  let D : Row × ℕ := (List.range' 11 4,1)
  have A : fromEnd T.1 (T.2+2)=13 := by decide +kernel
  have E : P.getD (13-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 11 2) = some (List.range' 881 2) := by
    exact apEntry_lookup_run T.1 T.2 11 881 2
      ((List.range' 0 4++List.range' 5 6)) ((List.range' 13 2++(List.range' 827 8++(List.range' 877 2++List.range' 881 4)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 827 8++List.range' 877 2)))) (List.range' 883 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 13 2) = some (List.range' 883 2) := by
    have H := apEntry_new_run T.1 T.2 13 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+13-fromEnd T.1 (T.2+2)=883 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 11 2++List.range' 13 2) := by decide +kernel
  have sx : S.1=(List.range' 881 2++List.range' 883 2) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (slice1)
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
