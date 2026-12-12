import LogicUnity.Lanes.AstraA6.InitEleventhRangePart11

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem eleventh_run_cert_48 : eleventhRunCert 48 := by
  let T := eleventhRunTerm 48
  let S := eleventhRunTerm 49
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 639 27++List.range' 761 27),27)
  have A : fromEnd T.1 (T.2+2)=786 := by decide +kernel
  have E : P.getD (786-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 27) = some (List.range' 639 27) := by
    exact apEntry_old_run T.1 T.2 639 27 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 761 827 20
      ([]) ((List.range' 781 7++(List.range' 827 20++List.range' 877 7))) (List.range' 761 27) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 781 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 781 877 5
      (List.range' 761 20) ((List.range' 786 2++(List.range' 827 20++List.range' 877 7))) ((List.range' 761 27++List.range' 827 20)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 786 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 786 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+786-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 639 27++(List.range' 761 20++(List.range' 781 5++List.range' 786 2))) := by decide +kernel
  have sx : S.1=(List.range' 639 27++(List.range' 827 20++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_49 : eleventhRunCert 49 := by
  let T := eleventhRunTerm 49
  let S := eleventhRunTerm 50
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 515 27++List.range' 639 27),27)
  have A : fromEnd T.1 (T.2+2)=664 := by decide +kernel
  have E : P.getD (664-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 27) = some (List.range' 515 27) := by
    exact apEntry_old_run T.1 T.2 515 27 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 639 827 20
      ([]) ((List.range' 659 7++(List.range' 827 20++List.range' 877 7))) (List.range' 639 27) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 659 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 659 877 5
      (List.range' 639 20) ((List.range' 664 2++(List.range' 827 20++List.range' 877 7))) ((List.range' 639 27++List.range' 827 20)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 664 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 664 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+664-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 515 27++(List.range' 639 20++(List.range' 659 5++List.range' 664 2))) := by decide +kernel
  have sx : S.1=(List.range' 515 27++(List.range' 827 20++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_50 : eleventhRunCert 50 := by
  let T := eleventhRunTerm 50
  let S := eleventhRunTerm 51
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 389 27++List.range' 515 27),27)
  have A : fromEnd T.1 (T.2+2)=540 := by decide +kernel
  have E : P.getD (540-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 27) = some (List.range' 389 27) := by
    exact apEntry_old_run T.1 T.2 389 27 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 515 827 20
      ([]) ((List.range' 535 7++(List.range' 827 20++List.range' 877 7))) (List.range' 515 27) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 535 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 535 877 5
      (List.range' 515 20) ((List.range' 540 2++(List.range' 827 20++List.range' 877 7))) ((List.range' 515 27++List.range' 827 20)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 540 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 540 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+540-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 389 27++(List.range' 515 20++(List.range' 535 5++List.range' 540 2))) := by decide +kernel
  have sx : S.1=(List.range' 389 27++(List.range' 827 20++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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


theorem eleventh_run_cert_51 : eleventhRunCert 51 := by
  let T := eleventhRunTerm 51
  let S := eleventhRunTerm 52
  let P := (seventhGapRef++eighthFill 0)
  let D : Row × ℕ := ((List.range' 261 27++List.range' 389 27),27)
  have A : fromEnd T.1 (T.2+2)=414 := by decide +kernel
  have E : P.getD (414-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 27) = some (List.range' 261 27) := by
    exact apEntry_old_run T.1 T.2 261 27 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 20) = some (List.range' 827 20) := by
    exact apEntry_lookup_run T.1 T.2 389 827 20
      ([]) ((List.range' 409 7++(List.range' 827 20++List.range' 877 7))) (List.range' 389 27) (List.range' 877 7)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 409 5) = some (List.range' 877 5) := by
    exact apEntry_lookup_run T.1 T.2 409 877 5
      (List.range' 389 20) ((List.range' 414 2++(List.range' 827 20++List.range' 877 7))) ((List.range' 389 27++List.range' 827 20)) (List.range' 882 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 414 2) = some (List.range' 882 2) := by
    have H := apEntry_new_run T.1 T.2 414 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+414-fromEnd T.1 (T.2+2)=882 by decide +kernel] at H
    exact H

  have dx : D.1=(List.range' 261 27++(List.range' 389 20++(List.range' 409 5++List.range' 414 2))) := by decide +kernel
  have sx : S.1=(List.range' 261 27++(List.range' 827 20++(List.range' 877 5++List.range' 882 2))) := by decide +kernel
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
