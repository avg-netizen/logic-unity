import LogicUnity.CrossRepo.RawBLPWellFormed

/-! Validity of deletion and every successful ordinary copy,
with exact lengths for the copied interval. This proof is for
literal patterns, not a quotient or an abstract seed grammar. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy

theorem Valid.base_len {P : Pat} (h : Valid P) : 2≤P.length :=
  h.starts.length_le

theorem Valid.prefix {P Q : Pat} (h : Valid Q) (baseP : base<+:P) (pre : P<+:Q) : Valid P := by
  refine ⟨baseP,?_⟩
  intro i hi
  rw [pre.getElem hi]
  exact h.rows i (hi.trans_le pre.length_le)

theorem Valid.dropLast {P : Pat} (h : Valid P) (len : 2<P.length) : Valid P.dropLast := by
  apply h.prefix _ (List.dropLast_prefix P)
  obtain ⟨D,e⟩ := h.starts
  have ne : D≠[] := by
    intro eq
    simp [eq,base] at e
    rw [←e] at len
    change 2<2 at len
    omega
  refine ⟨D.dropLast,?_⟩
  rw [←e,List.dropLast_append_of_ne_nil ne]

theorem fromEnd_strict {s : Row} (inc : Increasing s) {i j : ℕ}
    (hi : 0 < i) (ij : i < j) (hj : j≤s.length) :
    fromEnd s j < fromEnd s i := by
  have si : s.length-i<s.length := by omega
  have sj : s.length-j<s.length := by omega
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ si,List.getD_eq_getElem _ _ sj]
  exact List.pairwise_iff_getElem.mp inc _ _ sj si (by omega)

def cutLo (r : Row×ℕ) := fromEnd r.1 (r.2+2)
def cutHi (r : Row×ℕ) := fromEnd r.1 (r.2+1)
def spanRows (P : Pat) (r : Row×ℕ) := (P.drop (cutLo r-1)).take (cutHi r-cutLo r)
def remap (r s : Row×ℕ) := (ap s.1 r.1 r.2).map (fun t=>(t,s.2))

theorem cuts {n : ℕ} {r : Row×ℕ} (tag : RowAt n r) : cutLo r<cutHi r ∧ cutHi r≤n := by
  have fit := tag.step_fits
  have pos := tag.step_pos
  exact ⟨fromEnd_strict tag.increasing (by omega) (by omega) fit,
    tag.own ▸ fromEnd_antitone tag.increasing (by omega) (by omega) (by omega)⟩

theorem span_length {P : Pat} {r : Row×ℕ} (pos : 0<cutLo r) (hi : cutHi r≤P.length) :
    (spanRows P r).length=cutHi r-cutLo r := by
  simp only [spanRows,List.length_take,List.length_drop]
  omega

theorem span_get {P : Pat} {r : Row×ℕ} (k : ℕ) (hk : k<(spanRows P r).length) :
    ∃ h : cutLo r-1+k<P.length,(spanRows P r)[k]=P[cutLo r-1+k] := by
  unfold spanRows at hk
  have hD : k<(P.drop (cutLo r-1)).length := by
    simp only [List.length_take] at hk
    omega
  have hP : cutLo r-1+k<P.length := by
    simp only [List.length_drop] at hD
    omega
  exact ⟨hP,(List.getElem_take (h:=hk)).trans (List.getElem_drop (h:=hD))⟩

theorem copiedWith_valid {P Q : Pat} {r : Row×ℕ} (hp : Valid P) (size : 2<P.length)
    (tag : RowAt P.length r) (run : copiedWith P r.1 r.2=some Q) :
    Valid Q ∧ Q.length=P.length-1+(cutHi r-cutLo r) := by
  let L := P.dropLast
  have validL := hp.dropLast size
  have lenL : L.length=P.length-1 := List.length_dropLast
  have bound := cuts tag
  change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
    (optMap (remap r) (spanRows P r)).map (L++·))=some Q at run
  split at run
  · contradiction
  rename_i ok
  have pos : 0<cutLo r := by
    by_contra h
    exact ok (Or.inr (by omega))
  cases mapE : optMap (remap r) (spanRows P r) with
  | none => simp [mapE] at run
  | some C =>
    have eq : L++C=Q := by simpa [mapE] using run
    subst Q
    have rel := optMap_rel _ mapE
    have lenC : C.length=cutHi r-cutLo r := rel.length_eq.symm.trans (span_length pos bound.2)
    refine ⟨⟨validL.starts.trans (List.prefix_append L C),?_⟩,by simp [lenL,lenC]⟩
    intro i hi
    by_cases old : i<L.length
    · rw [List.getElem_append_left old]
      exact validL.rows i old
    · have ge : L.length ≤ i := by omega
      rw [List.getElem_append_right ge]
      let k := i-L.length
      have kc : k<C.length := by simp only [List.length_append] at hi; dsimp [k]; omega
      have ks : k<(spanRows P r).length := by rw [rel.length_eq]; exact kc
      obtain ⟨ki,se⟩ := span_get k ks
      have hm := rel.get ks kc
      change remap r (spanRows P r)[k]=some C[k] at hm
      rw [se] at hm
      let j := cutLo r-1+k
      change remap r P[j]=some C[k] at hm
      have sourceRow := hp.rows j ki
      have lo : cutLo r≤j+1 := by dsimp [j]; omega
      have up : j+1<cutHi r := by dsimp [j]; omega
      unfold remap at hm
      cases img : ap P[j].1 r.1 r.2 with
      | none => simp [img] at hm
      | some t =>
        have eqR : (t,P[j].2)=C[k] := by simpa [img] using hm
        have line := map_row sourceRow tag lo up img
        rw [eqR] at line
        have idx : P.length+(j+1)-cutLo r=i+1 := by dsimp [j,k]; omega
        change RowAt (P.length+(j+1)-cutLo r) C[k] at line
        rwa [idx] at line

theorem copied_valid {P Q : Pat} (hp : Valid P) (r : copied P=some Q) : Valid Q := by
  unfold copied at r
  split at r
  · contradiction
  rename_i len
  have size : 2<P.length := by have := hp.base_len; omega
  cases endR : P.getLast? with
  | none => simp [endR] at r
  | some x =>
    rcases x with ⟨t,l⟩
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at endR
    have tag := hp.rows (P.length-1) (by omega)
    rw [Option.some.inj endR,show P.length-1+1=P.length by omega] at tag
    simp only [List.getLast?_eq_getElem?] at r
    rw [List.getElem?_eq_getElem (by omega)] at r
    simp only [Option.some.inj endR] at r
    exact (copiedWith_valid hp size tag r).1

end LogicUnity.CrossRepo.RawBLPWellFormed
