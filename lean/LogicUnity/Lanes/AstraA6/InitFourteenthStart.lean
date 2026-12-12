import LogicUnity.Lanes.AstraA6.InitTenthPostMoves

/-! The next seven singleton steps retain the completed archive.
Compact consecutive runs are checked with AP lookup/translation
theorems rather than reducing a large linear search in the kernel. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def fourteenthStartTerm : ℕ → Row × ℕ
  | 0 => tenthPostTail
  | 1 => ((List.range' 639 121++(List.range' 761 116++[883,884,887,888,889])),121)
  | 2 => ((List.range' 515 121++(List.range' 761 116++[883,884,887,888,889])),121)
  | 3 => ((List.range' 389 121++(List.range' 761 116++[883,884,887,888,889])),121)
  | 4 => ((List.range' 261 121++(List.range' 761 116++[883,884,887,888,889])),121)
  | 5 => ((List.range' 133 121++(List.range' 761 116++[883,884,887,888,889])),121)
  | 6 => ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++(List.range' 761 116++[883,884,887,888,889]))))),121)
  | _ => ((List.range' 761 55++(List.range' 827 50++[883,884,887,888,889])),55)

private def FourteenthCert (i : ℕ) : Prop :=
  let T := fourteenthStartTerm i
  let S := fourteenthStartTerm (i+1)
  let P := seventhGapRef++tenthPostSuffix
  T.2+2≤T.1.length ∧ 0<fromEnd T.1 (T.2+2) ∧
    fromEnd T.1 (T.2+2)≤P.length ∧ fromEnd T.1 (T.2+1)=fromEnd T.1 (T.2+2)+1 ∧
    ap (P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1 T.1 T.2=some S.1 ∧
    S.2=(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).2 ∧ Raw.kind (P++[T])=.M ∧
    (suitable S.1=true → Local (P++[S]) S) ∧
    (∀ j∈([71,135,263,391,517,641,763] : List ℕ), j≤fromEnd T.1 2 ∧
      fromEnd T.1 (T.2+2)+1≠j ∧ (fromEnd T.1 (T.2+2)<j → ∀ x∈(P.getD (fromEnd T.1 (T.2+2)-1) ([],0)).1,x<j))

private theorem fourteenth_step (n i : ℕ) (C : FourteenthCert i) :
    Raw.case (tenthPostState n (fourteenthStartTerm i))=.M ∧
      M (tenthPostState n (fourteenthStartTerm i))=some (tenthPostState n (fourteenthStartTerm (i+1))) := by
  unfold FourteenthCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q : SingletonChart (seventhGapRef++tenthPostSuffix)
      (fourteenthStartTerm i) (fourteenthStartTerm (i+1)) :=
    ⟨fromEnd (fourteenthStartTerm i).1 ((fourteenthStartTerm i).2+2),len,pos,up,rfl,adj,app,st,kind,by
      intro z hz hs
      rcases List.mem_append.mp hz with old|last
      · exact local_append (tenth_post_frame_local _ old hs) _
      · obtain rfl := List.mem_singleton.mp last
        exact loc hs⟩
  exact init_seven_frame_move n Q (fun j hj=>
    ⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩)

private theorem fourteenth_cert_0 : FourteenthCert 0 := by
  let T := fourteenthStartTerm 0
  let S := fourteenthStartTerm 1
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 639 121++List.range' 761 121),121)
  have A : fromEnd T.1 (T.2+2)=880 := by decide +kernel
  have E : P.getD (880-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 639 121) = some (List.range' 639 121) := by
    exact apEntry_old_run T.1 T.2 639 121 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 761 116) = some (List.range' 761 116) := by
    exact apEntry_old_run T.1 T.2 761 116 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 877 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 877 883 2
      ([]) ([879,880,881,883,884,887,888,889]) (List.range' 877 5) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 879 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 879 887 1
      ([877,878]) ([880,881,883,884,887,888,889]) ((List.range' 877 5++[883,884])) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 880 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 880 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+880-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 639 121++(List.range' 761 116++(List.range' 877 2++(List.range' 879 1++List.range' 880 2)))) := by decide +kernel
  have sx : S.1=(List.range' 639 121++(List.range' 761 116++(List.range' 883 2++(List.range' 887 1++List.range' 888 2)))) := by decide +kernel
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

private theorem fourteenth_cert_1 : FourteenthCert 1 := by
  let T := fourteenthStartTerm 1
  let S := fourteenthStartTerm 2
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 515 121++List.range' 639 121),121)
  have A : fromEnd T.1 (T.2+2)=758 := by decide +kernel
  have E : P.getD (758-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 515 121) = some (List.range' 515 121) := by
    exact apEntry_old_run T.1 T.2 515 121 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 639 116) = some (List.range' 761 116) := by
    exact apEntry_lookup_run T.1 T.2 639 761 116
      ([]) ((List.range' 755 5++(List.range' 761 116++[883,884,887,888,889]))) (List.range' 639 121) ([883,884,887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 755 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 755 883 2
      (List.range' 639 116) (([757,758,759]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 639 121++List.range' 761 116)) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 757 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 757 887 1
      (List.range' 639 118) (([758,759]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 639 121++(List.range' 761 116++[883,884]))) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 758 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 758 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+758-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 515 121++(List.range' 639 116++(List.range' 755 2++(List.range' 757 1++List.range' 758 2)))) := by decide +kernel
  have sx : S.1=(List.range' 515 121++(List.range' 761 116++(List.range' 883 2++(List.range' 887 1++List.range' 888 2)))) := by decide +kernel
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

private theorem fourteenth_cert_2 : FourteenthCert 2 := by
  let T := fourteenthStartTerm 2
  let S := fourteenthStartTerm 3
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 389 121++List.range' 515 121),121)
  have A : fromEnd T.1 (T.2+2)=634 := by decide +kernel
  have E : P.getD (634-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 389 121) = some (List.range' 389 121) := by
    exact apEntry_old_run T.1 T.2 389 121 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 515 116) = some (List.range' 761 116) := by
    exact apEntry_lookup_run T.1 T.2 515 761 116
      ([]) ((List.range' 631 5++(List.range' 761 116++[883,884,887,888,889]))) (List.range' 515 121) ([883,884,887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 631 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 631 883 2
      (List.range' 515 116) (([633,634,635]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 515 121++List.range' 761 116)) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 633 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 633 887 1
      (List.range' 515 118) (([634,635]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 515 121++(List.range' 761 116++[883,884]))) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 634 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 634 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+634-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 389 121++(List.range' 515 116++(List.range' 631 2++(List.range' 633 1++List.range' 634 2)))) := by decide +kernel
  have sx : S.1=(List.range' 389 121++(List.range' 761 116++(List.range' 883 2++(List.range' 887 1++List.range' 888 2)))) := by decide +kernel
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

private theorem fourteenth_cert_3 : FourteenthCert 3 := by
  let T := fourteenthStartTerm 3
  let S := fourteenthStartTerm 4
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 261 121++List.range' 389 121),121)
  have A : fromEnd T.1 (T.2+2)=508 := by decide +kernel
  have E : P.getD (508-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 261 121) = some (List.range' 261 121) := by
    exact apEntry_old_run T.1 T.2 261 121 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 389 116) = some (List.range' 761 116) := by
    exact apEntry_lookup_run T.1 T.2 389 761 116
      ([]) ((List.range' 505 5++(List.range' 761 116++[883,884,887,888,889]))) (List.range' 389 121) ([883,884,887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 505 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 505 883 2
      (List.range' 389 116) (([507,508,509]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 389 121++List.range' 761 116)) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 507 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 507 887 1
      (List.range' 389 118) (([508,509]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 389 121++(List.range' 761 116++[883,884]))) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 508 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 508 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+508-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 261 121++(List.range' 389 116++(List.range' 505 2++(List.range' 507 1++List.range' 508 2)))) := by decide +kernel
  have sx : S.1=(List.range' 261 121++(List.range' 761 116++(List.range' 883 2++(List.range' 887 1++List.range' 888 2)))) := by decide +kernel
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

private theorem fourteenth_cert_4 : FourteenthCert 4 := by
  let T := fourteenthStartTerm 4
  let S := fourteenthStartTerm 5
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 133 121++List.range' 261 121),121)
  have A : fromEnd T.1 (T.2+2)=380 := by decide +kernel
  have E : P.getD (380-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 133 121) = some (List.range' 133 121) := by
    exact apEntry_old_run T.1 T.2 133 121 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 261 116) = some (List.range' 761 116) := by
    exact apEntry_lookup_run T.1 T.2 261 761 116
      ([]) ((List.range' 377 5++(List.range' 761 116++[883,884,887,888,889]))) (List.range' 261 121) ([883,884,887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 377 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 377 883 2
      (List.range' 261 116) (([379,380,381]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 261 121++List.range' 761 116)) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 379 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 379 887 1
      (List.range' 261 118) (([380,381]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 261 121++(List.range' 761 116++[883,884]))) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 380 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 380 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+380-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 133 121++(List.range' 261 116++(List.range' 377 2++(List.range' 379 1++List.range' 380 2)))) := by decide +kernel
  have sx : S.1=(List.range' 133 121++(List.range' 761 116++(List.range' 883 2++(List.range' 887 1++List.range' 888 2)))) := by decide +kernel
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

private theorem fourteenth_cert_5 : FourteenthCert 5 := by
  let T := fourteenthStartTerm 5
  let S := fourteenthStartTerm 6
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++List.range' 133 121)))),121)
  have A : fromEnd T.1 (T.2+2)=252 := by decide +kernel
  have E : P.getD (252-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 0 4) := by
    exact apEntry_old_run T.1 T.2 0 4 (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 5 10) := by
    exact apEntry_old_run T.1 T.2 5 10 (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 54) = some (List.range' 16 54) := by
    exact apEntry_old_run T.1 T.2 16 54 (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 71 53) = some (List.range' 71 53) := by
    exact apEntry_old_run T.1 T.2 71 53 (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 133 116) = some (List.range' 761 116) := by
    exact apEntry_lookup_run T.1 T.2 133 761 116
      ([]) ((List.range' 249 5++(List.range' 761 116++[883,884,887,888,889]))) (List.range' 133 121) ([883,884,887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 249 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 249 883 2
      (List.range' 133 116) (([251,252,253]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 133 121++List.range' 761 116)) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 251 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 251 887 1
      (List.range' 133 118) (([252,253]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 133 121++(List.range' 761 116++[883,884]))) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 252 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 252 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+252-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++(List.range' 133 116++(List.range' 249 2++(List.range' 251 1++List.range' 252 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++(List.range' 761 116++(List.range' 883 2++(List.range' 887 1++List.range' 888 2))))))) := by decide +kernel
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

private theorem fourteenth_cert_6 : FourteenthCert 6 := by
  let T := fourteenthStartTerm 6
  let S := fourteenthStartTerm 7
  let P := seventhGapRef++tenthPostSuffix
  let D : Row × ℕ := ((List.range' 0 4++(List.range' 5 10++(List.range' 16 41++([68,69]++List.range' 71 53)))),55)
  have A : fromEnd T.1 (T.2+2)=122 := by decide +kernel
  have E : P.getD (122-1) ([],0)=D := by decide +kernel
  have slice0 : optMap (apEntry T.1 T.2) (List.range' 0 4) = some (List.range' 761 4) := by
    exact apEntry_lookup_run T.1 T.2 0 761 4
      ([]) ((List.range' 5 10++(List.range' 16 54++(List.range' 71 53++(List.range' 761 116++[883,884,887,888,889]))))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 53)))) ((List.range' 765 112++[883,884,887,888,889]))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice1 : optMap (apEntry T.1 T.2) (List.range' 5 10) = some (List.range' 765 10) := by
    exact apEntry_lookup_run T.1 T.2 5 765 10
      (List.range' 0 4) ((List.range' 16 54++(List.range' 71 53++(List.range' 761 116++[883,884,887,888,889])))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++List.range' 761 4))))) ((List.range' 775 102++[883,884,887,888,889]))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice2 : optMap (apEntry T.1 T.2) (List.range' 16 41) = some (List.range' 775 41) := by
    exact apEntry_lookup_run T.1 T.2 16 775 41
      ((List.range' 0 4++List.range' 5 10)) ((List.range' 57 13++(List.range' 71 53++(List.range' 761 116++[883,884,887,888,889])))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++List.range' 761 14))))) ((List.range' 816 61++[883,884,887,888,889]))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice3 : optMap (apEntry T.1 T.2) (List.range' 68 2) = some (List.range' 827 2) := by
    exact apEntry_lookup_run T.1 T.2 68 827 2
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 52))) ((List.range' 71 53++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++List.range' 761 66))))) ((List.range' 829 48++[883,884,887,888,889]))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice4 : optMap (apEntry T.1 T.2) (List.range' 71 48) = some (List.range' 829 48) := by
    exact apEntry_lookup_run T.1 T.2 71 829 48
      ((List.range' 0 4++(List.range' 5 10++List.range' 16 54))) ((List.range' 119 5++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++List.range' 761 68))))) ([883,884,887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice5 : optMap (apEntry T.1 T.2) (List.range' 119 2) = some (List.range' 883 2) := by
    exact apEntry_lookup_run T.1 T.2 119 883 2
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 48)))) (([121,122,123]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++List.range' 761 116))))) ([887,888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice6 : optMap (apEntry T.1 T.2) (List.range' 121 1) = some (List.range' 887 1) := by
    exact apEntry_lookup_run T.1 T.2 121 887 1
      ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++List.range' 71 50)))) (([122,123]++(List.range' 761 116++[883,884,887,888,889]))) ((List.range' 0 4++(List.range' 5 10++(List.range' 16 54++(List.range' 71 53++(List.range' 761 116++[883,884])))))) ([888,889])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slice7 : optMap (apEntry T.1 T.2) (List.range' 122 2) = some (List.range' 888 2) := by
    have H := apEntry_new_run T.1 T.2 122 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show fromEnd T.1 2+122-fromEnd T.1 (T.2+2)=888 by decide +kernel] at H
    exact H
  have dx : D.1=(List.range' 0 4++(List.range' 5 10++(List.range' 16 41++(List.range' 68 2++(List.range' 71 48++(List.range' 119 2++(List.range' 121 1++List.range' 122 2))))))) := by decide +kernel
  have sx : S.1=(List.range' 761 4++(List.range' 765 10++(List.range' 775 41++(List.range' 827 2++(List.range' 829 48++(List.range' 883 2++(List.range' 887 1++List.range' 888 2))))))) := by decide +kernel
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

theorem init_tenth_post_moves_9 (n : ℕ) :
    moves 9 (initTenthCompleted n)=some (tenthPostState n (fourteenthStartTerm 7)) := by
  have base := init_tenth_post_moves n
  have w0 := fourteenth_step n 0 fourteenth_cert_0
  have w1 := fourteenth_step n 1 fourteenth_cert_1
  have w2 := fourteenth_step n 2 fourteenth_cert_2
  have w3 := fourteenth_step n 3 fourteenth_cert_3
  have w4 := fourteenth_step n 4 fourteenth_cert_4
  have w5 := fourteenth_step n 5 fourteenth_cert_5
  have w6 := fourteenth_step n 6 fourteenth_cert_6
  refine moves_append_checked base (n:=7) ?_
  change moves 7 (tenthPostState n (fourteenthStartTerm 0))=_
  simp only [moves,w0.1,if_true,w0.2,Option.bind_some,w1.1,if_true,w1.2,Option.bind_some,w2.1,if_true,w2.2,Option.bind_some,w3.1,if_true,w3.2,Option.bind_some,w4.1,if_true,w4.2,Option.bind_some,w5.1,if_true,w5.2,Option.bind_some,w6.1,if_true,w6.2,Option.bind_some] <;> rfl

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_tenth_post_moves_9
