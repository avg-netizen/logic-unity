import LogicUnity.CrossRepo.DotRankWidthCompressionNecessary

namespace LogicUnity.CrossRepo.DotRankWidthCompressionInternal
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotRankWidthCompressionPrune DotRankWidthCompressionNecessary

def imageEntry (r : Row×ℕ) (x : ℕ) : ℕ := (apEntry r.1 r.2 x).getD 0
def imageRow (r s : Row×ℕ) : Row×ℕ := (s.1.map (imageEntry r),s.2)
def shiftPoint (P : Pat) (r : Row×ℕ) (x : ℕ) := P.length+1+(x-cutLo r)

theorem remap_image {r s t : Row×ℕ} (M : remap r s=some t) :
    imageRow r s=t ∧ ∀ x∈s.1, apEntry r.1 r.2 x=some (imageEntry r x) := by
  obtain ⟨u,A,E⟩ := Option.map_eq_some_iff.mp M
  change ap s.1 r.1 r.2=some u at A
  have R := ap_rel A
  have Len := R.length_eq
  have Eq : s.1.map (imageEntry r)=u := by
    apply List.ext_getElem (by simp [Len])
    intro j J K
    have I : j<s.1.length := by simpa using J
    have H := R.get I K
    change apEntry r.1 r.2 s.1[j]=some u[j] at H
    rw [List.getElem_map]
    simp [imageEntry,H]
  refine ⟨Prod.ext ?_ ?_,?_⟩
  · exact Eq.trans (congrArg Prod.fst E)
  · change s.2=t.2
    have Z := congrArg (fun p : Row×ℕ=>p.2) E
    exact Z
  · intro x X
    obtain ⟨j,J,F⟩ := List.getElem_of_mem X
    have K : j<u.length := Len ▸ J
    have H := R.get J K
    change apEntry r.1 r.2 s.1[j]=some u[j] at H
    rw [F] at H
    simp [imageEntry,H]

/-- The exact row read from every point in the caller's donor interval
is present at its affine owner image, even for a non-affine caller. -/
theorem copied_row_at {P Q : Pat} {r : Row×ℕ} (B : 2≤P.length)
    (V : RowAt (P.length+1) r) (C : copied (P++[r])=some Q)
    {x : ℕ} (L : cutLo r≤x) (U : x<cutHi r) :
    remap r ((P++[r]).getD (x-1) ([],0))=
      some (Q.getD (shiftPoint P r x-1) ([],0)) := by
  obtain ⟨D,M,E⟩ := copy_data B C
  have H := copy_positive B C
  have R := cuts V
  have S : (spanRows (P++[r]) r).length=cutHi r-cutLo r := span_length H (by simp;omega)
  let j := x-cutLo r
  have J : j<(spanRows (P++[r]) r).length := by rw [S];dsimp [j];omega
  have Rel := optMap_rel _ M
  have K : j<D.length := Rel.length_eq ▸ J
  obtain ⟨I,F⟩ := span_get j J
  have EE : cutLo r-1+j=x-1 := by dsimp [j];omega
  have X : x-1<(P++[r]).length := by simp;omega
  have Y : shiftPoint P r x-1<Q.length := by
    rw [E,List.length_append]
    unfold shiftPoint
    dsimp [j] at K
    omega
  have G := Rel.get J K
  change remap r (spanRows (P++[r]) r)[j]=some D[j] at G
  rw [F] at G
  have F' : shiftPoint P r x-1-P.length=j := by unfold shiftPoint j;omega
  have T : Q.getD (shiftPoint P r x-1) ([],0)=D[j] := by
    rw [E,List.getD_append_right _ _ _ _ (by unfold shiftPoint;omega),F',List.getD_eq_getElem _ _ K]
  rw [List.getD_eq_getElem _ _ X,T]
  simpa only [EE] using G

theorem image_affine {P Q : Pat} {r : Row×ℕ} (V : RowAt (P.length+1) r)
    {x : ℕ} (L : cutLo r≤x) (U : x≤cutHi r) :
    apEntry r.1 r.2 x=some (shiftPoint P r x) := by
  have E := entry_affine V.increasing V.step_fits L U
  rw [V.own] at E
  change apEntry r.1 r.2 x=some (P.length+1+x-cutLo r) at E
  convert E using 2
  unfold shiftPoint
  omega

theorem remap_cut {r s t : Row×ℕ} {P : Pat} {i : ℕ}
    (V : RowAt (P.length+1) r) (U : RowAt i s) (M : remap r s=some t)
    (L : cutLo r≤cutLo s) (H : cutHi s≤cutHi r) :
    cutLo t=shiftPoint P r (cutLo s) ∧ cutHi t=shiftPoint P r (cutHi s) := by
  obtain ⟨u,A,E⟩ := Option.map_eq_some_iff.mp M
  change ap s.1 r.1 r.2=some u at A
  obtain rfl := E.symm
  have R := cuts U
  have Z1 := ap_fromEnd A (j:=s.2+2) (by omega) U.step_fits
  have Z2 := ap_fromEnd A (j:=s.2+1) (by omega) (by have := U.step_fits;omega)
  have F1 := image_affine (Q:=P) V L (R.1.le.trans H)
  have F2 := image_affine (Q:=P) V (L.trans R.1.le) H
  exact ⟨Option.some.inj (Z1.symm.trans F1),Option.some.inj (Z2.symm.trans F2)⟩

/-- If the entire smaller donor interval lies strictly inside the
copier's interval, exact row transport identifies the entire span. -/
theorem internal_span {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (L : cutLo r≤cutLo s) (H : cutHi s<cutHi r) :
    spanRows Q t=(spanRows (P++[r]) s).map (imageRow r) := by
  have E := remap_cut V U M L H.le
  have Y := cuts V
  have Z := cuts U
  have Pos := copy_positive B C
  obtain ⟨D,A,QE⟩ := copy_data B C
  have Len : D.length=cutHi r-cutLo r := (optMap_rel _ A).length_eq.symm.trans (span_length Pos (by simp;omega))
  have Qt : cutHi t≤Q.length := by
    rw [QE,List.length_append,Len,E.2]
    unfold shiftPoint
    omega
  have Pt : cutHi s≤(P++[r]).length := by simp;omega
  have Qpos : 0<cutLo t := by rw [E.1];unfold shiftPoint;omega
  have Ls := span_length (Pos.trans_le L) Pt
  have Lt := span_length Qpos Qt
  have EqLen : (spanRows Q t).length=(spanRows (P++[r]) s).length := by
    rw [Ls,Lt,E.1,E.2]
    unfold shiftPoint
    omega
  apply List.ext_getElem (by simpa using EqLen)
  intro j J K
  have J' : j<(spanRows (P++[r]) s).length := by omega
  rw [List.getElem_map]
  obtain ⟨I,F⟩ := span_get j J
  obtain ⟨I',G⟩ := span_get j J'
  let x := cutLo s+j
  have X : x<cutHi r := by dsimp [x];omega
  have X' : cutLo r≤x := by dsimp [x];omega
  have Eq₁ : x-1=cutLo s-1+j := by dsimp [x];omega
  have Eq₂ : shiftPoint P r x-1=cutLo t-1+j := by
    rw [E.1];unfold shiftPoint x;omega
  have W := copied_row_at B V C X' X
  rw [Eq₁,Eq₂,List.getD_eq_getElem _ _ I',List.getD_eq_getElem _ _ I] at W
  rw [F,G]
  exact (remap_image W).1.symm

#print axioms remap_image
#print axioms copied_row_at
#print axioms remap_cut
#print axioms internal_span
end LogicUnity.CrossRepo.DotRankWidthCompressionInternal
