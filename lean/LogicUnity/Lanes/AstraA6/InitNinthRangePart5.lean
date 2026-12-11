import LogicUnity.Lanes.AstraA6.InitNinthRangePart4

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem ninth_run_cert_20 : ninthRunCert 20 := by
  let T := ninthRunTerm 20
  let S := ninthRunTerm 21
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 133 53++List.range' 261 53),53)
  have A : fromEnd T.1 (T.2+2)=312 := by decide +kernel
  have E : P.getD (312-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 53) = some (List.range' 133 53) := by
    exact apEntry_old_run T.1 T.2 133 53 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 50) = some (List.range' 705 50) := by
    exact apEntry_lookup_run T.1 T.2 261 705 50
      ([]) ((List.range' 311 3++(List.range' 705 50++List.range' 761 3))) (List.range' 261 53) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 311 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 311 761 1
      (List.range' 261 50) ((List.range' 312 2++(List.range' 705 50++List.range' 761 3))) ((List.range' 261 53++List.range' 705 50)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 312 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 312 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+312-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 53++(List.range' 261 50++(List.range' 311 1++List.range' 312 2))) := by decide +kernel
  have sx : S.1=(List.range' 133 53++(List.range' 705 50++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem ninth_run_cert_21 : ninthRunCert 21 := by
  let T := ninthRunTerm 21
  let S := ninthRunTerm 22
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++List.range' 133 53))),53)
  have A : fromEnd T.1 (T.2+2)=184 := by decide +kernel
  have E : P.getD (184-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 39) = some (List.range' 16 39) := by
    exact apEntry_old_run T.1 T.2 16 39 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 133 50) = some (List.range' 705 50) := by
    exact apEntry_lookup_run T.1 T.2 133 705 50
      ([]) ((List.range' 183 3++(List.range' 705 50++List.range' 761 3))) (List.range' 133 53) (List.range' 761 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 183 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 183 761 1
      (List.range' 133 50) ((List.range' 184 2++(List.range' 705 50++List.range' 761 3))) ((List.range' 133 53++List.range' 705 50)) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 184 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 184 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+184-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 133 50++(List.range' 183 1++List.range' 184 2))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 39++(List.range' 705 50++(List.range' 761 1++List.range' 762 2))))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (optMap_append_some (apEntry T.1 T.2) slice3 (optMap_append_some (apEntry T.1 T.2) slice4 (slice5)))))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem ninth_run_cert_22 : ninthRunCert 22 := by
  let T := ninthRunTerm 22
  let S := ninthRunTerm 23
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 44 3++List.range' 52 3),3)
  have A : fromEnd T.1 (T.2+2)=53 := by decide +kernel
  have E : P.getD (53-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 44 3) = some (List.range' 747 3) := by
    exact apEntry_lookup_run T.1 T.2 44 747 3
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 28))) ((List.range' 47 8++(List.range' 705 50++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++List.range' 705 42)))) ((List.range' 750 5++List.range' 761 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 52 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 52 761 1
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 36))) ((List.range' 53 2++(List.range' 705 50++List.range' 761 3))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 39++List.range' 705 50)))) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 53 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 53 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+53-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 44 3++(List.range' 52 1++List.range' 53 2)) := by decide +kernel
  have sx : S.1=(List.range' 747 3++(List.range' 761 1++List.range' 762 2)) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (slice2))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel


theorem ninth_run_cert_23 : ninthRunCert 23 := by
  let T := ninthRunTerm 23
  let S := ninthRunTerm 24
  let P := sixthGapRef++seventhFill 0
  let D : Row × ℕ := ((List.range' 515 111++List.range' 639 111),111)
  have A : fromEnd T.1 (T.2+2)=748 := by decide +kernel
  have E : P.getD (748-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 111) = some (List.range' 515 111) := by
    exact apEntry_old_run T.1 T.2 515 111 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 108) = some (List.range' 639 108) := by
    exact apEntry_old_run T.1 T.2 639 108 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 747 1) = some (List.range' 761 1) := by
    exact apEntry_lookup_run T.1 T.2 747 761 1
      ([]) ((List.range' 748 2++List.range' 761 3)) (List.range' 747 3) (List.range' 762 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 748 2) = some (List.range' 762 2) := by
    have H := apEntry_new_run T.1 T.2 748 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+748-fromEnd T.1 (T.2+2)=762 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 111++(List.range' 639 108++(List.range' 747 1++List.range' 748 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 111++(List.range' 639 108++(List.range' 761 1++List.range' 762 2))) := by decide +kernel
  have app : ap D.1 T.1 T.2=some S.1 := by
    unfold ap
    rw [if_neg (by decide +kernel),dx,sx]
    exact optMap_append_some (apEntry T.1 T.2) slice0 (optMap_append_some (apEntry T.1 T.2) slice1 (optMap_append_some (apEntry T.1 T.2) slice2 (slice3)))
  change T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))
  rw [A,E]
  refine ⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel,app,
    by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  rw [kind_concat (by decide +kernel : P.length≠1)]
  decide +kernel

end LogicUnity.Lanes.AstraA6
