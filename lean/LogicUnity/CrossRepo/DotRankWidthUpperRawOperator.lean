import LogicUnity.CrossRepo.DotRankWidthUpperOperatorRename
import LogicUnity.CrossRepo.RawValidCopy

namespace LogicUnity.CrossRepo.DotRankWidthUpperRawOperator
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open PointerCover.Stack Script DotRankWidthUpperOperatorRename
noncomputable section

def external (r : Row×ℕ) (p : ℕ) : ℕ := (apEntry r.1 r.2 p).getD 0

def actualRename (P : Pat) (r : Row×ℕ) : ℕ→ℕ :=
  shiftOutside (cutLo r) (P.length+1) (external r)

private theorem first_image {P : Pat} {r : Row×ℕ} (T : RowAt (P.length+1) r) :
    apEntry r.1 r.2 (cutLo r)=some (P.length+1) := by
  change apEntry r.1 r.2 (fromEnd r.1 (r.2+2))=some (P.length+1)
  rw [entry_affine T.increasing T.step_fits le_rfl (cuts T).1.le,T.own]
  change some (P.length+1+cutLo r-cutLo r)=_
  simp

theorem external_lt {P : Pat} {r : Row×ℕ} (T : RowAt (P.length+1) r) :
    ∀ p<cutLo r,external r p<P.length+1 := by
  intro p L
  unfold external
  cases E : apEntry r.1 r.2 p with
  | none => simp
  | some q =>
    simp only [Option.getD_some]
    exact apEntry_strict T.increasing T.step_pos T.step_fits L E (first_image T)

theorem actualRename_entry {P : Pat} {r : Row×ℕ} (T : RowAt (P.length+1) r)
    {p q : ℕ} (A : apEntry r.1 r.2 p=some q) : actualRename P r p=q := by
  unfold actualRename shiftOutside
  by_cases L : p<cutLo r
  · rw [if_pos L]
    simp [external,A]
  · rw [if_neg L]
    have H : p≤cutHi r := by
      by_contra! H
      unfold apEntry at A
      change fromEnd r.1 (r.2+1)<p at H
      simp [H] at A
    rw [entry_affine T.increasing T.step_fits (not_lt.mp L) H,T.own] at A
    have E := Option.some.inj A
    change P.length+1+p-cutLo r=q at E
    omega

/-- Choose the same entry counted from the end of each row before and
after copying. This includes the cut and the predecessor channels, and
any combination of the two, without imposing a forest-node tag. -/
def selectedWord (R : Pat) (n : ℕ) (k : ℕ→ℕ) : List ℕ :=
  (List.range n).map (fun j=>fromEnd (R.getD j ([],0)).1 (k j))

/-- Actual successful copy: all such simultaneous row selectors are
transported by the very same external substitution, with one common
translation of the owned positions. -/
theorem copied_selectors {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r]))
    (C : copied (P++[r])=some Q) :
    ∃ D, Q=P++D ∧ D.length=(spanRows (P++[r]) r).length ∧
      ∀ k : ℕ→ℕ,
        (∀ j<(spanRows (P++[r]) r).length,
          0<k j ∧ k j≤((spanRows (P++[r]) r).getD j ([],0)).1.length) →
        selectedWord D D.length k=
          (selectedWord (spanRows (P++[r]) r) D.length k).map (actualRename P r) := by
  have L : P.length≠1 := by
    intro E
    simp [copied,E] at C
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  obtain ⟨s,l⟩ := r
  rw [copied_concat L] at C
  change (if s.length<l+2 ∨ cutLo (s,l)<1 then none else
    (optMap (remap (s,l)) (spanRows (P++[(s,l)]) (s,l))).map
      ((P++[(s,l)]).dropLast++·))=some Q at C
  split at C
  · contradiction
  obtain ⟨D,E,F⟩ := Option.map_eq_some_iff.mp C
  simp only [List.dropLast_concat] at F
  have R := optMap_rel _ E
  let S := spanRows (P++[(s,l)]) (s,l)
  have Len : D.length=S.length := R.length_eq.symm
  refine ⟨D,F.symm,Len,?_⟩
  intro k H
  unfold selectedWord
  rw [List.map_map]
  apply List.map_congr_left
  intro j J
  have JD : j<D.length := List.mem_range.mp J
  have JS : j<S.length := Len ▸ JD
  have A := R.get JS JD
  change remap (s,l) S[j]=some D[j] at A
  obtain ⟨u,W,U⟩ := Option.map_eq_some_iff.mp A
  have B := H j JS
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ JS] at B
  rw [List.getD_eq_getElem _ _ JD,List.getD_eq_getElem _ _ JS,←U]
  exact (actualRename_entry T (ap_fromEnd W B.1 B.2)).symm

/-- Full block-operator identity for every valid choice of row entry.
The old external assignments must be renamed, not replaced by a
single scalar. This is what the simple maximum-shadow potential loses. -/
theorem copied_operator {X : Type 1} [PartialOrder X] [Flow X]
    {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r])) (C : copied (P++[r])=some Q)
    (ρ : ℕ→X) :
    ∃ D,Q=P++D ∧ D.length=(spanRows (P++[r]) r).length ∧
      ∀ k : ℕ→ℕ,
        (∀ j<(spanRows (P++[r]) r).length,
          0<k j ∧ k j≤((spanRows (P++[r]) r).getD j ([],0)).1.length) →
        out ρ (P.length+1) (selectedWord D D.length k)=
          out (ρ ∘ actualRename P r) (cutLo r)
            (selectedWord (spanRows (P++[r]) r) D.length k) := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  obtain ⟨D,E,L,H⟩ := copied_selectors V C
  refine ⟨D,E,L,fun k A=>?_⟩
  rw [H k A]
  exact shifted_operator (external_lt T) _ ρ

#print axioms copied_selectors
#print axioms copied_operator

end
end LogicUnity.CrossRepo.DotRankWidthUpperRawOperator
