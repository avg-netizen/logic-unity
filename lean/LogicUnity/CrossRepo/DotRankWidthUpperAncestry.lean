import LogicUnity.CrossRepo.RawCompletionPrefix
import LogicUnity.CrossRepo.RawCompletionTransport
import LogicUnity.CrossRepo.RawAffineTransient

namespace LogicUnity.CrossRepo.DotRankWidthUpperAncestry

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawAncestrySignatures RawCompletionPrefix

def toCopy (P : Pat) (r : Row×ℕ) (x : ℕ) := P.length+1+(x-cutLo r)

/-- The edge at a freshly copied point is the actual partial image of the
old predecessor. No affineness hypothesis is required. -/
theorem copied_predecessor {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r]))
    (C : copied (P++[r])=some Q) {x : ℕ} (L : cutLo r≤x) (H : x<cutHi r) :
    apEntry r.1 r.2 (predecessor (P++[r]) x)=some (predecessor Q (toCopy P r x)) := by
  have PL : P.length≠1 := by
    intro E
    simp [copied,E] at C
  have T : RowAt (P.length+1) r := by
    simpa using V.rows P.length (by simp)
  have lim := (cuts T).2
  obtain ⟨s,l⟩ := r
  rw [copied_concat PL] at C
  change (if s.length<l+2 ∨ cutLo (s,l)<1 then none else
    (optMap (remap (s,l)) (spanRows (P++[(s,l)]) (s,l))).map
      ((P++[(s,l)]).dropLast++·))=some Q at C
  split at C
  · contradiction
  rename_i N
  have Pos : 0<cutLo (s,l) := by omega
  have X : 0<x := by omega
  obtain ⟨D,E,F⟩ := Option.map_eq_some_iff.mp C
  simp only [List.dropLast_concat] at F
  let S := spanRows (P++[(s,l)]) (s,l)
  let k := x-cutLo (s,l)
  have Sz : S.length=cutHi (s,l)-cutLo (s,l) :=
    span_length Pos (by simp;omega)
  have K : k<S.length := by dsimp [k];omega
  have rel := optMap_rel _ E
  have KD : k<D.length := rel.length_eq ▸ K
  obtain ⟨I,SP⟩ := span_get k K
  have IDX : cutLo (s,l)-1+k=x-1 := by dsimp [k];omega
  have J : x-1<(P++[(s,l)]).length := by simp;omega
  have Source : S[k]=(P++[(s,l)])[x-1] := by simpa [IDX] using SP
  have M := rel.get K KD
  change remap (s,l) S[k]=some D[k] at M
  obtain ⟨t,A,B⟩ := Option.map_eq_some_iff.mp M
  have Dst : predecessor Q (toCopy P (s,l) x)=fromEnd D[k].1 3 := by
    unfold predecessor
    rw [←F,show toCopy P (s,l) x-1=P.length+k by unfold toCopy k;omega,
      List.getD_append_right _ _ _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ KD]
  have Src : predecessor (P++[(s,l)]) x=fromEnd S[k].1 3 := by
    unfold predecessor
    rw [List.getD_eq_getElem _ _ J,Source]
  have Len : 3≤S[k].1.length := by
    rw [Source]
    exact (V.rows (x-1) J).nontrivial
  rw [Dst,Src,←B]
  exact ap_fromEnd A (by decide) Len

/-- Interior links of a copied interval translate by the same offset.
Only an edge that exits the interval can introduce a predecessor seam. -/
theorem copied_internal_edge {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r]))
    (C : copied (P++[r])=some Q) {x : ℕ} (L : cutLo r≤x) (H : x<cutHi r)
    (I : cutLo r≤predecessor (P++[r]) x) :
    predecessor Q (toCopy P r x)=toCopy P r (predecessor (P++[r]) x) := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  have X : 0<x := by
    by_contra! E
    have U : x=0 := by omega
    have O : cutLo r=0 := by omega
    have B : P.length≠1 := by intro E; simp [copied,E] at C
    obtain ⟨s,l⟩ := r
    rw [copied_concat B] at C
    have Z : fromEnd s (l+2)<1 := by change cutLo (s,l)<1;omega
    simp [copiedWith,Z] at C
  have XP := predecessor_lt V X (by have := (cuts T).2; simp;omega)
  have HI : predecessor (P++[r]) x≤cutHi r := by omega
  have M := copied_predecessor V C L H
  rw [entry_affine T.increasing T.step_fits I HI] at M
  have E := Option.some.inj M
  rw [←E,T.own]
  unfold toCopy
  change P.length+1+predecessor (P++[r]) x-cutLo r=
    P.length+1+(predecessor (P++[r]) x-cutLo r)
  omega

private theorem drop_end_cons {α : Type} (x : α) (A : List α) (H : A≠[]) :
    (x::A).dropLast=x::A.dropLast := by
  cases A with
  | nil => contradiction
  | cons y B => simp

private theorem translated_entry {P : Pat} {r : Row×ℕ} (T : RowAt (P.length+1) r)
    {x : ℕ} (L : cutLo r≤x) (H : x≤cutHi r) :
    apEntry r.1 r.2 x=some (toCopy P r x) := by
  rw [entry_affine T.increasing T.step_fits L H]
  unfold toCopy
  rw [T.own]
  congr 1
  change P.length+1+x-cutLo r=P.length+1+(x-cutLo r)
  omega

/-- A whole internal request chain survives a non-affine copy. The terminal
predecessor may land outside the copied interval, but its image still stops
the chain at the corresponding cut. -/
theorem internal_chain {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r]))
    (C : copied (P++[r])=some Q) {lo hi : ℕ} (L : cutLo r≤lo)
    (H : hi<cutHi r) :
    ∀ a d, hi≤a → toCopy P r hi≤d →
    ((chainXs (P++[r]) lo a hi).dropLast).map (toCopy P r) =
      (chainXs Q (toCopy P r lo) d (toCopy P r hi)).dropLast := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  have U := (cuts T).2
  induction hi using Nat.strong_induction_on with
  | h hi IH =>
    intro a d A D
    let f := toCopy P r
    have Pin : ∀ {x y : ℕ}, x≤y → f x≤f y := by
      intro x y E
      unfold f toCopy
      omega
    have Strict : ∀ {x y : ℕ}, cutLo r≤x → x<y → f x<f y := by
      intro x y K E
      unfold f toCopy
      omega
    change ((chainXs (P++[r]) lo a hi).dropLast).map f=(chainXs Q (f lo) d (f hi)).dropLast
    by_cases Active : lo<hi
    · have Factive := Strict L Active
      cases a with
      | zero => omega
      | succ a =>
        cases d with
        | zero => unfold toCopy at D;omega
        | succ d =>
          let p := predecessor (P++[r]) hi
          let q := predecessor Q (f hi)
          have PD : p<hi := predecessor_lt V (by omega) (by simp;omega)
          have AP : apEntry r.1 r.2 p=some q :=
            copied_predecessor V C (by omega) H
          have HL : apEntry r.1 r.2 lo=some (f lo) := translated_entry T L (by omega)
          change ((if lo<hi then hi::chainXs (P++[r]) lo a p else [hi]).dropLast).map f =
            (if f lo<f hi then f hi::chainXs Q (f lo) d q else [f hi]).dropLast
          rw [if_pos Active,if_pos Factive,drop_end_cons _ _ (chain_nonempty (P++[r]) lo a p),
            drop_end_cons _ _ (chain_nonempty Q (f lo) d q),List.map_cons]
          congr 1
          by_cases Inside : lo<p
          · have E : q=f p := copied_internal_edge V C (by omega) H (by omega)
            rw [E]
            have X := Strict (show cutLo r≤p by omega) PD
            change f hi≤d+1 at D
            exact IH p PD (by omega) a d (by omega) (Nat.lt_succ_iff.mp (X.trans_le D))
          · have Fstop : ¬ f lo<q := by
              have G : p≤lo := by omega
              rcases G.eq_or_lt with E|E
              · rw [E,HL] at AP
                exact not_lt.mpr (Option.some.inj AP).ge
              · exact not_lt.mpr ((apEntry_strict T.increasing T.step_pos T.step_fits E AP HL).le)
            cases a <;> cases d <;> simp [chainXs,Inside,Fstop]
    · have Fstop : ¬ f lo<f hi := not_lt.mpr (Pin (by omega))
      cases a <;> cases d <;> simp [chainXs,Active,Fstop]

theorem internal_requests {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r]))
    (C : copied (P++[r])=some Q) {lo hi : ℕ} (L : cutLo r≤lo)
    (H : hi<cutHi r) :
    (inserted (P++[r]) lo hi).map (toCopy P r)=
      inserted Q (toCopy P r lo) (toCopy P r hi) := by
  unfold inserted
  have tail_eq (l : Row) : l.drop 1=l.tail := by cases l <;> rfl
  rw [tail_eq,tail_eq]
  have M := internal_chain V C L H hi (toCopy P r hi) le_rfl le_rfl
  simpa only [←List.tail_dropLast,List.map_tail] using congrArg List.tail M

private theorem ap_entry_at {s t v : Row} {l i : ℕ} (A : ap s t l=some v)
    (I : i<s.length) : apEntry t l (s.getD i 0)=some (v.getD i 0) := by
  have Z := ap_rel A
  have J := Z.get I (Z.length_eq ▸ I)
  rw [List.getD_eq_getElem _ _ I,List.getD_eq_getElem _ _ (Z.length_eq ▸ I)]
  exact J

/-- Stable, fully internal gaps do not open under any literal copy.
A newly opened gap must meet the moving/affine seam or leave the copied span. -/
theorem copied_internal_stable {P Q : Pat} {r s : Row×ℕ} {u : Row}
    (V : Valid (P++[r])) (C : copied (P++[r])=some Q)
    {i : ℕ} (U : RowAt i s)
    (A : ap s.1 r.1 r.2=some u)
    (L : cutLo r≤gapLo s) (H : gapHi s<cutHi r)
    (Z : inserted (P++[r]) (gapLo s) (gapHi s)=[]) :
    inserted Q (gapLo (u,s.2)) (gapHi (u,s.2))=[] := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  have Fits := U.step_fits
  have Pos := U.step_pos
  have I0 : s.2-1<s.1.length := by omega
  have I1 : s.2<s.1.length := by omega
  have I2 : s.2-1<s.2 := by omega
  have O : gapLo s≤gapHi s := by
    unfold gapLo gapHi
    rw [List.getD_eq_getElem _ _ I0,List.getD_eq_getElem _ _ I1]
    exact (List.pairwise_iff_getElem.mp U.increasing _ _ I0 I1 I2).le
  have A0 := ap_entry_at (i:=s.2-1) A (by omega)
  have A1 := ap_entry_at (i:=s.2) A (by omega)
  have E0 : gapLo (u,s.2)=toCopy P r (gapLo s) :=
    Option.some.inj (A0.symm.trans (translated_entry T L (O.trans H.le)))
  have E1 : gapHi (u,s.2)=toCopy P r (gapHi s) :=
    Option.some.inj (A1.symm.trans (translated_entry T (L.trans O) H.le))
  rw [E0,E1,←internal_requests V C L H,Z]
  rfl

private theorem gap_order {s : Row×ℕ} {i : ℕ} (U : RowAt i s) :
    gapLo s ≤ gapHi s := by
  have Fits := U.step_fits
  have Pos := U.step_pos
  have I0 : s.2-1<s.1.length := by omega
  have I1 : s.2<s.1.length := by omega
  have I2 : s.2-1<s.2 := by omega
  unfold gapLo gapHi
  rw [List.getD_eq_getElem _ _ I0,List.getD_eq_getElem _ _ I1]
  exact (List.pairwise_iff_getElem.mp U.increasing _ _ I0 I1 I2).le

theorem copied_fixed_gap {P Q : Pat} {r s : Row×ℕ} {u : Row}
    (V : Valid (P++[r])) (C : copied (P++[r])=some Q) {i : ℕ} (U : RowAt i s)
    (A : ap s.1 r.1 r.2=some u) (H : gapHi s < r.1.headD 0) :
    inserted Q (gapLo (u,s.2)) (gapHi (u,s.2)) =
      inserted (P++[r]) (gapLo s) (gapHi s) := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  have Head := head_le_cut T.increasing T.step_fits
  have Cut := cuts T
  have O := gap_order U
  have B : gapHi s≤P.length := by change r.1.headD 0≤cutLo r at Head; omega
  have Fits := U.step_fits
  have Fix (x : ℕ) (X : x<r.1.headD 0) : apEntry r.1 r.2 x=some x := by
    have J : x≤cutHi r := by change r.1.headD 0≤cutLo r at Head;omega
    change x≤fromEnd r.1 (r.2+1) at J
    unfold apEntry
    rw [if_neg (not_lt.mpr J),if_pos X]
  have G0 := ap_entry_at A (i:=s.2-1) (by omega)
  have G1 := ap_entry_at A (i:=s.2) (by omega)
  have L0 : gapLo (u,s.2)=gapLo s := Option.some.inj (G0.symm.trans (Fix _ (O.trans_lt H)))
  have L1 : gapHi (u,s.2)=gapHi s := Option.some.inj (G1.symm.trans (Fix _ H))
  have K : P<+:Q := by
    simpa only [List.dropLast_concat] using RawPersistentPrefix.copied_preserves C
  have VP : Valid (P++[r]).dropLast := V.dropLast (by
    have Pos := T.step_pos
    have F := T.step_fits
    have R := T.nontrivial
    have O := T.own
    have I := T.increasing
    have E : 2≤P.length := by
      by_contra! h
      have := V.base_len
      simp at this
      have S : P.length=1 := by omega
      simp [copied,S] at C
    simp;omega)
  simp only [List.dropLast_concat] at VP
  rw [L0,L1]
  exact (inserted_prefix VP K (l:=gapLo s) B).symm.trans
    (inserted_prefix VP (List.prefix_append P [r]) (l:=gapLo s) B)

/-- A copy of a stable row can open a gap only in the remaining seam region:
it is neither wholly below the critical point nor internal to the copied span. -/
theorem opening_at_seam {P Q : Pat} {r s : Row×ℕ} {u : Row}
    (V : Valid (P++[r])) (C : copied (P++[r])=some Q) {i : ℕ} (U : RowAt i s)
    (A : ap s.1 r.1 r.2=some u) (Z : inserted (P++[r]) (gapLo s) (gapHi s) = [])
    (N : inserted Q (gapLo (u,s.2)) (gapHi (u,s.2)) ≠ []) :
    r.1.headD 0≤gapHi s ∧ (gapLo s<cutLo r ∨ cutHi r≤gapHi s) := by
  constructor
  · by_contra! H
    exact N ((copied_fixed_gap V C U A H).trans Z)
  · by_contra! H
    exact N (copied_internal_stable V C U A H.1 H.2 Z)

/-- For an actual row in the copied span, its old upper gap endpoint is
strictly below the upper cut. Therefore an opened gap always starts
below the lower cut. If that endpoint is not fixed, it must be a name
in the copier's finite row, not an arbitrary old ordinal/address. -/
theorem copied_row_opening {P Q : Pat} {r s : Row×ℕ} {u : Row}
    (V : Valid (P++[r])) (C : copied (P++[r])=some Q) {i : ℕ} (U : RowAt i s)
    (I : i<cutHi r) (S : suitable s.1=true)
    (A : ap s.1 r.1 r.2=some u) (Z : inserted (P++[r]) (gapLo s) (gapHi s) = [])
    (N : inserted Q (gapLo (u,s.2)) (gapHi (u,s.2)) ≠ []) :
    r.1.headD 0≤gapHi s ∧ gapLo s<cutLo r ∧
      (gapLo s<r.1.headD 0 ∨ gapLo s∈r.1) := by
  have H := (gap_bounds U S).2.1.trans I
  obtain ⟨R,JJ⟩ := opening_at_seam V C U A Z N
  have J : gapLo s<cutLo r := JJ.resolve_right (not_le.mpr H)
  refine ⟨R,J,?_⟩
  rcases lt_or_ge (gapLo s) (r.1.headD 0) with F|F
  · exact .inl F
  · right
    by_contra Bad
    have W := U.step_fits
    have E := ap_entry_at (i:=s.2-1) A (by omega)
    change apEntry r.1 r.2 (gapLo s)=some (gapLo (u,s.2)) at E
    have Hi : gapLo s≤fromEnd r.1 (r.2+1) := (gap_order U).trans H.le
    change gapLo s<fromEnd r.1 (r.2+2) at J
    simp only [apEntry,if_neg (not_lt.mpr Hi),if_neg (not_lt.mpr F),
      if_pos J,if_neg Bad] at E
    contradiction

#print axioms copied_row_opening
#print axioms opening_at_seam
#print axioms copied_internal_stable
#print axioms internal_requests
#print axioms copied_predecessor
#print axioms copied_internal_edge

end LogicUnity.CrossRepo.DotRankWidthUpperAncestry
