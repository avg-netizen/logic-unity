import LogicUnity.CrossRepo.DotRankWidthCompressionInternal
import LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound

namespace LogicUnity.CrossRepo.DotRankWidthCompressionLiveTransport
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotRankWidthCompressionPrune DotRankWidthCompressionNecessary
open DotRankWidthCompressionInternal DotRankWidthCompressionLiveBound

def externalOn (P : Pat) (s : Row×ℕ) : Row :=
  (liveNames P s).filter (fun x=>s.1.headD 0≤x ∧ x<cutLo s)

private theorem map_names (r : Row×ℕ) (D : Pat) :
    (D.map (imageRow r)).flatMap Prod.fst=(D.flatMap Prod.fst).map (imageEntry r) := by
  induction D with
  | nil => rfl
  | cons s D IH => simp [imageRow,IH]

private theorem defined_lt_iff {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (A : apEntry r.1 r.2 x=some (imageEntry r x))
    (B : apEntry r.1 r.2 y=some (imageEntry r y)) :
    imageEntry r x < imageEntry r y ↔ x<y := by
  constructor
  · intro H
    by_contra! L
    rcases L.eq_or_lt with E|E
    · subst x;omega
    · exact H.not_ge (apEntry_strict V.increasing V.step_pos V.step_fits E B A).le
  · intro H
    exact apEntry_strict V.increasing V.step_pos V.step_fits H A B

private theorem defined_le_iff {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (A : apEntry r.1 r.2 x=some (imageEntry r x))
    (B : apEntry r.1 r.2 y=some (imageEntry r y)) :
    imageEntry r x ≤ imageEntry r y ↔ x≤y := by
  rw [←not_lt,←not_lt,defined_lt_iff V B A]

theorem donor_defined {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (L : cutLo r≤cutLo s) (H : cutHi s<cutHi r) :
    ∀ x∈liveNames (P++[r]) s, apEntry r.1 r.2 x=some (imageEntry r x) := by
  have Pos := copy_positive B C
  have R := cuts V
  have Len : (spanRows (P++[r]) s).length=cutHi s-cutLo s :=
    span_length (Pos.trans_le L) (by simp;omega)
  intro x X
  obtain ⟨p,Mp,Xp⟩ := List.mem_flatMap.mp X
  obtain ⟨j,J,E⟩ := List.getElem_of_mem Mp
  obtain ⟨I,S⟩ := span_get j J
  let u := cutLo s+j
  have L' : cutLo r≤u := by dsimp [u];omega
  have H' : u<cutHi r := by dsimp [u];omega
  have W := copied_row_at B V C L' H'
  have D : u-1=cutLo s-1+j := by dsimp [u];omega
  rw [D,List.getD_eq_getElem _ _ I,←S,E] at W
  exact (remap_image W).2 x Xp

/-- Live external names are invariant up to the actual partial renaming
when the donor is fully internal to a copied interval. No global affine
or monotone extension of the partial map is required. -/
theorem live_internal {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (L : cutLo r≤cutLo s) (H : cutHi s<cutHi r) :
    externalOn Q t=(externalOn (P++[r]) s).map (imageEntry r) := by
  have Span := internal_span B V U C M L H
  have ⟨E,F⟩ := remap_image M
  have Cut := remap_cut V U M L H.le
  have R := cuts U
  have CA := image_affine (Q:=P) V L (R.1.le.trans H.le)
  have D : apEntry r.1 r.2 (cutLo s)=some (imageEntry r (cutLo s)) := by simp [imageEntry,CA]
  have Cut' : cutLo t=imageEntry r (cutLo s) := by rw [Cut.1];simp [imageEntry,CA]
  have Mem : s.1.headD 0∈s.1 := by
    have N := U.nontrivial
    cases A : s.1 with
    | nil => simp [A] at N
    | cons x xs => simp
  have HA := F _ Mem
  have Head : t.1.headD 0=imageEntry r (s.1.headD 0) := by
    rw [←E]
    cases A : s.1 with
    | nil => have := U.nontrivial;simp [A] at this
    | cons x xs => simp [imageRow,A]
  have Dom := donor_defined B V U C M L H
  unfold externalOn liveNames
  rw [Span,map_names,Head,Cut',List.filter_map]
  congr 1
  apply List.filter_congr
  intro x X
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,defined_le_iff V HA (Dom x X),
    defined_lt_iff V (Dom x X) D]

theorem live_internal_card {P Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r) (U : RowAt i s)
    (C : copied (P++[r])=some Q) (M : remap r s=some t)
    (L : cutLo r≤cutLo s) (H : cutHi s<cutHi r) :
    (externalOn Q t).toFinset.card=(externalOn (P++[r]) s).toFinset.card := by
  rw [live_internal B V U C M L H]
  let X := externalOn (P++[r]) s
  have E : (X.map (imageEntry r)).toFinset=X.toFinset.image (imageEntry r) := by
    ext x
    simp [List.mem_map]
  change (X.map (imageEntry r)).toFinset.card=X.toFinset.card
  rw [E]
  apply Finset.card_image_of_injOn
  intro x Xx y Yy Eq
  have XX : x∈liveNames (P++[r]) s := by
    exact (List.mem_filter.mp (List.mem_toFinset.mp Xx)).1
  have YY : y∈liveNames (P++[r]) s := by
    exact (List.mem_filter.mp (List.mem_toFinset.mp Yy)).1
  have G := defined_lt_iff V (donor_defined B V U C M L H x XX) (donor_defined B V U C M L H y YY)
  have F := defined_lt_iff V (donor_defined B V U C M L H y YY) (donor_defined B V U C M L H x XX)
  omega

#print axioms live_internal
#print axioms live_internal_card
end LogicUnity.CrossRepo.DotRankWidthCompressionLiveTransport
