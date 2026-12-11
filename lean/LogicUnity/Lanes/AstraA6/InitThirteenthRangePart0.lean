import LogicUnity.Lanes.AstraA6.InitThirteenthRunCertificate

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_0 : thirteenthRunCert 0 := by
  let T := thirteenthRunTerm 0
  let S := thirteenthRunTerm 1
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := (List.range' 639 244,122)
  have A : fromEnd T.1 (T.2+2)=881 := by decide +kernel
  have E : P.getD (881-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 240) = some (List.range' 639 240) := by
    exact apEntry_old_run T.1 T.2 639 240 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 879 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 879 882 2
      ([]) (List.range' 881 5) (List.range' 879 3) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 881 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 881 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+881-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 240++(List.range' 879 2++List.range' 881 2)) := by decide +kernel
  have sx : S.1=(List.range' 639 240++(List.range' 882 2++List.range' 884 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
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


theorem thirteenth_run_cert_1 : thirteenthRunCert 1 := by
  let T := thirteenthRunTerm 1
  let S := thirteenthRunTerm 2
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 515 122++List.range' 639 122),122)
  have A : fromEnd T.1 (T.2+2)=759 := by decide +kernel
  have E : P.getD (759-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 122) = some (List.range' 515 122) := by
    exact apEntry_old_run T.1 T.2 515 122 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 118) = some (List.range' 761 118) := by
    exact apEntry_lookup_run T.1 T.2 639 761 118
      ([]) ((List.range' 757 122++List.range' 882 4)) (List.range' 639 122) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 757 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 757 882 2
      (List.range' 639 118) ((List.range' 759 120++List.range' 882 4)) (List.range' 639 240) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 759 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 759 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+759-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 122++(List.range' 639 118++(List.range' 757 2++List.range' 759 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 122++(List.range' 761 118++(List.range' 882 2++List.range' 884 2))) := by decide +kernel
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


theorem thirteenth_run_cert_2 : thirteenthRunCert 2 := by
  let T := thirteenthRunTerm 2
  let S := thirteenthRunTerm 3
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 389 122++List.range' 515 122),122)
  have A : fromEnd T.1 (T.2+2)=635 := by decide +kernel
  have E : P.getD (635-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 122) = some (List.range' 389 122) := by
    exact apEntry_old_run T.1 T.2 389 122 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 118) = some (List.range' 761 118) := by
    exact apEntry_lookup_run T.1 T.2 515 761 118
      ([]) ((List.range' 633 4++(List.range' 761 118++List.range' 882 4))) (List.range' 515 122) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 633 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 633 882 2
      (List.range' 515 118) ((List.range' 635 2++(List.range' 761 118++List.range' 882 4))) ((List.range' 515 122++List.range' 761 118)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 635 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 635 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+635-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 122++(List.range' 515 118++(List.range' 633 2++List.range' 635 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 122++(List.range' 761 118++(List.range' 882 2++List.range' 884 2))) := by decide +kernel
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


theorem thirteenth_run_cert_3 : thirteenthRunCert 3 := by
  let T := thirteenthRunTerm 3
  let S := thirteenthRunTerm 4
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 122++List.range' 389 122),122)
  have A : fromEnd T.1 (T.2+2)=509 := by decide +kernel
  have E : P.getD (509-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 122) = some (List.range' 261 122) := by
    exact apEntry_old_run T.1 T.2 261 122 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 118) = some (List.range' 761 118) := by
    exact apEntry_lookup_run T.1 T.2 389 761 118
      ([]) ((List.range' 507 4++(List.range' 761 118++List.range' 882 4))) (List.range' 389 122) (List.range' 882 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 507 2) = some (List.range' 882 2) := by
    exact apEntry_lookup_run T.1 T.2 507 882 2
      (List.range' 389 118) ((List.range' 509 2++(List.range' 761 118++List.range' 882 4))) ((List.range' 389 122++List.range' 761 118)) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 509 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 509 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+509-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 122++(List.range' 389 118++(List.range' 507 2++List.range' 509 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 122++(List.range' 761 118++(List.range' 882 2++List.range' 884 2))) := by decide +kernel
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
