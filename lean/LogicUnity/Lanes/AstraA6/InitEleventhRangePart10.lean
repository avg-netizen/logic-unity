import LogicUnity.Lanes.AstraA6.InitEleventhRangePart9

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_40 : eleventhRunCert 40 := by
  let T := eleventhRunTerm 40
  let S := eleventhRunTerm 41
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 22 7++List.range' 34 7),7)
  have A : fromEnd T.1 (T.2+2)=39 := by decide +kernel
  have E : P.getD (39-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 22 7) = some (List.range' 847 7) := by
    exact apEntry_lookup_run T.1 T.2 22 847 7
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 6))) ((List.range' 29 12++(List.range' 827 32++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 25++List.range' 827 20)))) ((List.range' 854 5++List.range' 877 7))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 34 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 34 877 5
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 18))) ((List.range' 39 2++(List.range' 827 32++List.range' 877 7))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 25++List.range' 827 32)))) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 39 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 39 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+39-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 22 7++(List.range' 34 5++List.range' 39 2)) := by decide +kernel
  have sx : S.1=(List.range' 847 7++(List.range' 877 5++List.range' 882 2)) := by decide +kernel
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


theorem eleventh_run_cert_41 : eleventhRunCert 41 := by
  let T := eleventhRunTerm 41
  let S := eleventhRunTerm 42
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 639 93++List.range' 761 93),93)
  have A : fromEnd T.1 (T.2+2)=852 := by decide +kernel
  have E : P.getD (852-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 93) = some (List.range' 639 93) := by
    exact apEntry_old_run T.1 T.2 639 93 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 86) = some (List.range' 761 86) := by
    exact apEntry_old_run T.1 T.2 761 86 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 847 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 847 877 5
      ([]) ((List.range' 852 2++List.range' 877 7)) (List.range' 847 7) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 852 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 852 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+852-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 93++(List.range' 761 86++(List.range' 847 5++List.range' 852 2))) := by decide +kernel
  have sx : S.1=(List.range' 639 93++(List.range' 761 86++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_42 : eleventhRunCert 42 := by
  let T := eleventhRunTerm 42
  let S := eleventhRunTerm 43
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 515 93++List.range' 639 93),93)
  have A : fromEnd T.1 (T.2+2)=730 := by decide +kernel
  have E : P.getD (730-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 93) = some (List.range' 515 93) := by
    exact apEntry_old_run T.1 T.2 515 93 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 639 761 86
      ([]) ((List.range' 725 7++(List.range' 761 86++List.range' 877 7))) (List.range' 639 93) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 725 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 725 877 5
      (List.range' 639 86) ((List.range' 730 2++(List.range' 761 86++List.range' 877 7))) ((List.range' 639 93++List.range' 761 86)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 730 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 730 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+730-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 93++(List.range' 639 86++(List.range' 725 5++List.range' 730 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 93++(List.range' 761 86++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_43 : eleventhRunCert 43 := by
  let T := eleventhRunTerm 43
  let S := eleventhRunTerm 44
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 389 93++List.range' 515 93),93)
  have A : fromEnd T.1 (T.2+2)=606 := by decide +kernel
  have E : P.getD (606-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 93) = some (List.range' 389 93) := by
    exact apEntry_old_run T.1 T.2 389 93 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 86) = some (List.range' 761 86) := by
    exact apEntry_lookup_run T.1 T.2 515 761 86
      ([]) ((List.range' 601 7++(List.range' 761 86++List.range' 877 7))) (List.range' 515 93) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 601 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 601 877 5
      (List.range' 515 86) ((List.range' 606 2++(List.range' 761 86++List.range' 877 7))) ((List.range' 515 93++List.range' 761 86)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 606 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 606 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+606-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 93++(List.range' 515 86++(List.range' 601 5++List.range' 606 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 93++(List.range' 761 86++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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
