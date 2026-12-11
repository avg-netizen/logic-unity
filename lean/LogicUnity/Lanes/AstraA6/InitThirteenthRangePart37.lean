import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart36

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_148 : thirteenthRunCert 148 := by
  let T := thirteenthRunTerm 148
  let S := thirteenthRunTerm 149
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 639 8++List.range' 761 8),8)
  have A : fromEnd T.1 (T.2+2)=767 := by decide +kernel
  have E : P.getD (767-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 8) = some (List.range' 639 8) := by
    exact apEntry_old_run T.1 T.2 639 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 3) = some (List.range' 827 3) := by
    exact apEntry_lookup_run T.1 T.2 761 827 3
      ([]) ((List.range' 764 5++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) (List.range' 761 8) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 764 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 764 877 2
      (List.range' 761 3) ((List.range' 766 3++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 761 8++List.range' 827 3)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 766 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 766 883 1
      (List.range' 761 5) ((List.range' 767 2++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 761 8++(List.range' 827 3++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 767 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 767 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+767-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 8++(List.range' 761 3++(List.range' 764 2++(List.range' 766 1++List.range' 767 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 8++(List.range' 827 3++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_149 : thirteenthRunCert 149 := by
  let T := thirteenthRunTerm 149
  let S := thirteenthRunTerm 150
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 8++List.range' 639 8),8)
  have A : fromEnd T.1 (T.2+2)=645 := by decide +kernel
  have E : P.getD (645-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 8) = some (List.range' 515 8) := by
    exact apEntry_old_run T.1 T.2 515 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 3) = some (List.range' 827 3) := by
    exact apEntry_lookup_run T.1 T.2 639 827 3
      ([]) ((List.range' 642 5++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) (List.range' 639 8) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 642 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 642 877 2
      (List.range' 639 3) ((List.range' 644 3++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 8++List.range' 827 3)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 644 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 644 883 1
      (List.range' 639 5) ((List.range' 645 2++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 639 8++(List.range' 827 3++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 645 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 645 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+645-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 8++(List.range' 639 3++(List.range' 642 2++(List.range' 644 1++List.range' 645 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 8++(List.range' 827 3++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_150 : thirteenthRunCert 150 := by
  let T := thirteenthRunTerm 150
  let S := thirteenthRunTerm 151
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 8++List.range' 515 8),8)
  have A : fromEnd T.1 (T.2+2)=521 := by decide +kernel
  have E : P.getD (521-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 8) = some (List.range' 389 8) := by
    exact apEntry_old_run T.1 T.2 389 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 3) = some (List.range' 827 3) := by
    exact apEntry_lookup_run T.1 T.2 515 827 3
      ([]) ((List.range' 518 5++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) (List.range' 515 8) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 518 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 518 877 2
      (List.range' 515 3) ((List.range' 520 3++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 8++List.range' 827 3)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 520 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 520 883 1
      (List.range' 515 5) ((List.range' 521 2++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 515 8++(List.range' 827 3++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 521 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 521 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+521-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 8++(List.range' 515 3++(List.range' 518 2++(List.range' 520 1++List.range' 521 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 8++(List.range' 827 3++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_151 : thirteenthRunCert 151 := by
  let T := thirteenthRunTerm 151
  let S := thirteenthRunTerm 152
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 8++List.range' 389 8),8)
  have A : fromEnd T.1 (T.2+2)=395 := by decide +kernel
  have E : P.getD (395-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 8) = some (List.range' 261 8) := by
    exact apEntry_old_run T.1 T.2 261 8 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 3) = some (List.range' 827 3) := by
    exact apEntry_lookup_run T.1 T.2 389 827 3
      ([]) ((List.range' 392 5++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 8) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 392 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 392 877 2
      (List.range' 389 3) ((List.range' 394 3++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 8++List.range' 827 3)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 394 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 394 883 1
      (List.range' 389 5) ((List.range' 395 2++(List.range' 827 3++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 8++(List.range' 827 3++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 395 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 395 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+395-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 8++(List.range' 389 3++(List.range' 392 2++(List.range' 394 1++List.range' 395 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 8++(List.range' 827 3++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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
