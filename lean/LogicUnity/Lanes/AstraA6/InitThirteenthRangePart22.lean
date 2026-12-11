import LogicUnity.Lanes.AstraA6.InitThirteenthRangePart21

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem thirteenth_run_cert_88 : thirteenthRunCert 88 := by
  let T := thirteenthRunTerm 88
  let S := thirteenthRunTerm 89
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 261 113++List.range' 389 113),113)
  have A : fromEnd T.1 (T.2+2)=500 := by decide +kernel
  have E : P.getD (500-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 113) = some (List.range' 261 113) := by
    exact apEntry_old_run T.1 T.2 261 113 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 389 761 108
      ([]) ((List.range' 497 5++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) (List.range' 389 113) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 497 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 497 877 2
      (List.range' 389 108) ((List.range' 499 3++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 113++List.range' 761 108)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 499 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 499 883 1
      (List.range' 389 110) ((List.range' 500 2++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 389 113++(List.range' 761 108++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 500 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 500 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+500-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 113++(List.range' 389 108++(List.range' 497 2++(List.range' 499 1++List.range' 500 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 113++(List.range' 761 108++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_89 : thirteenthRunCert 89 := by
  let T := thirteenthRunTerm 89
  let S := thirteenthRunTerm 90
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 133 113++List.range' 261 113),113)
  have A : fromEnd T.1 (T.2+2)=372 := by decide +kernel
  have E : P.getD (372-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 113) = some (List.range' 133 113) := by
    exact apEntry_old_run T.1 T.2 133 113 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 261 761 108
      ([]) ((List.range' 369 5++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) (List.range' 261 113) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 369 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 369 877 2
      (List.range' 261 108) ((List.range' 371 3++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 113++List.range' 761 108)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 371 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 371 883 1
      (List.range' 261 110) ((List.range' 372 2++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 261 113++(List.range' 761 108++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 372 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 372 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+372-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 133 113++(List.range' 261 108++(List.range' 369 2++(List.range' 371 1++List.range' 372 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 113++(List.range' 761 108++(List.range' 877 2++(List.range' 883 1++List.range' 884 2)))) := by decide +kernel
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


theorem thirteenth_run_cert_90 : thirteenthRunCert 90 := by
  let T := thirteenthRunTerm 90
  let S := thirteenthRunTerm 91
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 133 113)))),113)
  have A : fromEnd T.1 (T.2+2)=244 := by decide +kernel
  have E : P.getD (244-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 45) = some (List.range' 71 45) := by
    exact apEntry_old_run T.1 T.2 71 45 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 108) = some (List.range' 761 108) := by
    exact apEntry_lookup_run T.1 T.2 133 761 108
      ([]) ((List.range' 241 5++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) (List.range' 133 113) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 241 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 241 877 2
      (List.range' 133 108) ((List.range' 243 3++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 113++List.range' 761 108)) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 243 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 243 883 1
      (List.range' 133 110) ((List.range' 244 2++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 133 113++(List.range' 761 108++List.range' 877 2))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 244 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 244 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+244-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++(List.range' 133 108++(List.range' 241 2++(List.range' 243 1++List.range' 244 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++(List.range' 761 108++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))))) := by decide +kernel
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


theorem thirteenth_run_cert_91 : thirteenthRunCert 91 := by
  let T := thirteenthRunTerm 91
  let S := thirteenthRunTerm 92
  let P := (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0]))
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 68 2++List.range' 71 45)))),47)
  have A : fromEnd T.1 (T.2+2)=114 := by decide +kernel
  have E : P.getD (114-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 45++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 45)))) ((List.range' 765 104++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 45++(List.range' 761 108++(List.range' 877 2++List.range' 883 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 761 4))))) ((List.range' 775 94++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 33) = some (List.range' 775 33) := by
    exact apEntry_lookup_run T.1 T.2 16 775 33
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 49 21++(List.range' 71 45++(List.range' 761 108++(List.range' 877 2++List.range' 883 3))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 761 14))))) ((List.range' 808 61++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 45++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 761 66))))) ((List.range' 829 40++(List.range' 877 2++List.range' 883 3)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 40) = some (List.range' 829 40) := by
    exact apEntry_lookup_run T.1 T.2 71 829 40
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 111 5++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 761 68))))) ((List.range' 877 2++List.range' 883 3))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 111 2) = some (List.range' 877 2) := by
    exact apEntry_lookup_run T.1 T.2 111 877 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 40)))) ((List.range' 113 3++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++List.range' 761 108))))) (List.range' 883 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 113 1) = some (List.range' 883 1) := by
    exact apEntry_lookup_run T.1 T.2 113 883 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 42)))) ((List.range' 114 2++(List.range' 761 108++(List.range' 877 2++List.range' 883 3)))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 45++(List.range' 761 108++List.range' 877 2)))))) (List.range' 884 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 114 2) = some (List.range' 884 2) := by
    have H := apEntry_new_run T.1 T.2 114 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+114-fromEnd T.1 (T.2+2)=884 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 33++(List.range' 68 2++(List.range' 71 40++(List.range' 111 2++(List.range' 113 1++List.range' 114 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 33++(List.range' 827 2++(List.range' 829 40++(List.range' 877 2++(List.range' 883 1++List.range' 884 2))))))) := by decide +kernel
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

end LogicUnity.Lanes.AstraA6
