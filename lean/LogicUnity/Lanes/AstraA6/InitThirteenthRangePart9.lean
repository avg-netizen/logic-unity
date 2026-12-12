import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart8

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_36 : thirteenthRunCert 36 := by
  let T := thirteenthRunTerm 36
  let S := thirteenthRunTerm 37
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 38++List.range' 639 38),38)
  have A : fromEnd T.1 (T.2+2)=675 := by decide +kernel
  have E : P.getD (675-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 38) = some (List.range' 515 38) := by
    exact apEntry_old_run T.1 T.2 515 38 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 639 827 32
      ([]) ((List.range' 671 6++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) (List.range' 639 38) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 671 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 671 877 2
      (List.range' 639 32) ((List.range' 673 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 38++List.range' 827 32)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 673 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 673 882 2
      (List.range' 639 34) ((List.range' 675 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 639 38++(List.range' 827 32++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 675 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 675 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+675-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 38++(List.range' 639 32++(List.range' 671 2++(List.range' 673 2++List.range' 675 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 38++(List.range' 827 32++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_37 : thirteenthRunCert 37 := by
  let T := thirteenthRunTerm 37
  let S := thirteenthRunTerm 38
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 38++List.range' 515 38),38)
  have A : fromEnd T.1 (T.2+2)=551 := by decide +kernel
  have E : P.getD (551-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 38) = some (List.range' 389 38) := by
    exact apEntry_old_run T.1 T.2 389 38 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 515 827 32
      ([]) ((List.range' 547 6++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) (List.range' 515 38) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 547 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 547 877 2
      (List.range' 515 32) ((List.range' 549 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 38++List.range' 827 32)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 549 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 549 882 2
      (List.range' 515 34) ((List.range' 551 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 515 38++(List.range' 827 32++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 551 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 551 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+551-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 38++(List.range' 515 32++(List.range' 547 2++(List.range' 549 2++List.range' 551 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 38++(List.range' 827 32++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_38 : thirteenthRunCert 38 := by
  let T := thirteenthRunTerm 38
  let S := thirteenthRunTerm 39
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 38++List.range' 389 38),38)
  have A : fromEnd T.1 (T.2+2)=425 := by decide +kernel
  have E : P.getD (425-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 38) = some (List.range' 261 38) := by
    exact apEntry_old_run T.1 T.2 261 38 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 389 827 32
      ([]) ((List.range' 421 6++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) (List.range' 389 38) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 421 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 421 877 2
      (List.range' 389 32) ((List.range' 423 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 38++List.range' 827 32)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 423 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 423 882 2
      (List.range' 389 34) ((List.range' 425 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 389 38++(List.range' 827 32++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 425 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 425 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+425-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 38++(List.range' 389 32++(List.range' 421 2++(List.range' 423 2++List.range' 425 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 38++(List.range' 827 32++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_39 : thirteenthRunCert 39 := by
  let T := thirteenthRunTerm 39
  let S := thirteenthRunTerm 40
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 38++List.range' 261 38),38)
  have A : fromEnd T.1 (T.2+2)=297 := by decide +kernel
  have E : P.getD (297-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 38) = some (List.range' 133 38) := by
    exact apEntry_old_run T.1 T.2 133 38 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 32) = some (List.range' 827 32) := by
    exact apEntry_lookup_run T.1 T.2 261 827 32
      ([]) ((List.range' 293 6++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) (List.range' 261 38) ((List.range' 877 2++List.range' 882 4))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 293 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 293 877 2
      (List.range' 261 32) ((List.range' 295 4++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 38++List.range' 827 32)) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 295 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 295 882 2
      (List.range' 261 34) ((List.range' 297 2++(List.range' 827 32++(List.range' 877 2++List.range' 882 4)))) ((List.range' 261 38++(List.range' 827 32++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 297 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 297 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+297-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 38++(List.range' 261 32++(List.range' 293 2++(List.range' 295 2++List.range' 297 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 38++(List.range' 827 32++(List.range' 877 2++(List.range' 882 2++List.range' 884 2)))) := by decide +kernel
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
