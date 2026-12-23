import LogicUnity.CrossRepo.DotRankWidthCompressionLiveTransport

namespace LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotRankWidthCompressionPrune DotRankWidthCompressionNecessary
open DotRankWidthCompressionInternal DotRankWidthCompressionLiveTransport

private theorem fixed_entry {r : Row×ℕ} {i x : ℕ} (V : RowAt i r) (H : x<r.1.headD 0) :
    apEntry r.1 r.2 x=some x := by
  have L := head_le_cut V.increasing V.step_fits
  have B := cuts V
  have X : x≤fromEnd r.1 (r.2+1) := H.le.trans (L.trans B.1.le)
  simp only [apEntry,if_neg (not_lt.mpr X),if_pos H]

theorem fixed_cuts_head {r s t : Row×ℕ} {i j : ℕ}
    (V : RowAt i r) (U : RowAt j s) (M : remap r s=some t)
    (H : cutHi s<r.1.headD 0) :
    cutLo t=cutLo s ∧ cutHi t=cutHi s ∧ t.1.headD 0=s.1.headD 0 := by
  obtain ⟨z,A,E⟩ := Option.map_eq_some_iff.mp M
  obtain rfl := E.symm
  have S := cuts U
  have Z1 := ap_fromEnd A (j:=s.2+2) (by omega) U.step_fits
  have Z2 := ap_fromEnd A (j:=s.2+1) (by omega) (by have := U.step_fits;omega)
  have F1 := fixed_entry V (S.1.trans H)
  have F2 := fixed_entry V H
  refine ⟨Option.some.inj (Z1.symm.trans F1),Option.some.inj (Z2.symm.trans F2),?_⟩
  have R := ap_rel A
  have Len := R.length_eq
  have J : 0<s.1.length := by have := U.nontrivial;omega
  have K : 0<z.length := Len ▸ J
  have HA : s.1[0]<r.1.headD 0 := by
    have X := head_le_cut U.increasing U.step_fits
    rw [head_getD,List.getD_eq_getElem _ _ J] at X
    exact X.trans_lt (S.1.trans H)
  have F := fixed_entry V HA
  have G := R.get J K
  change apEntry r.1 r.2 s.1[0]=some z[0] at G
  rw [head_getD,head_getD,List.getD_eq_getElem _ _ K,List.getD_eq_getElem _ _ J]
  exact Option.some.inj (G.symm.trans F)

theorem fixed_span {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (H : cutHi s<r.1.headD 0) :
    spanRows Q t=spanRows (P++[r]) s := by
  have E := fixed_cuts_head V U M H
  have L := head_le_cut V.increasing V.step_fits
  have R := cuts V
  have S := cuts U
  have Bnd : cutHi s≤P.length := by
    have X := H.trans_le (L.trans R.1.le)
    omega
  obtain ⟨D,_,K⟩ := copy_data B C
  unfold spanRows
  rw [E.1,E.2.1,K,List.drop_append_of_le_length (by omega),List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp [List.length_drop];omega),
      List.take_append_of_le_length (by simp [List.length_drop];omega)]

theorem live_fixed {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (H : cutHi s<r.1.headD 0) :
    externalOn Q t=externalOn (P++[r]) s := by
  have E := fixed_cuts_head V U M H
  unfold externalOn liveNames
  rw [fixed_span B V U C M H,E.1,E.2.2]

/-- Any change in the effective external-register count for a copied row
whose owner sits inside the active donor must be a genuine cut seam.
Fixed and fully interior donor spans cannot cause the increase. -/
theorem live_change_requires_seam {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (I : i<cutHi r)
    (G : (externalOn Q t).toFinset.card ≠ (externalOn (P++[r]) s).toFinset.card) :
    r.1.headD 0≤cutHi s ∧ cutLo s<cutLo r := by
  constructor
  · by_contra! H
    exact G (congrArg (fun xs : Row=>xs.toFinset.card) (live_fixed B V U C M H))
  · by_contra! H
    exact G (live_internal_card B V U C M H ((cuts U).2.trans_lt I))

#print axioms fixed_cuts_head
#print axioms live_fixed
#print axioms live_change_requires_seam
end LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam
