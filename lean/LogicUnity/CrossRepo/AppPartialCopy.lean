import LogicUnity.CrossRepo.AppMixedSuffix
import LogicUnity.CrossRepo.RawValidCopy

/-! Semantic reconstruction of the successful partial read used by
Copied. Below the affine cut, the raw operation must read a named
image, not invent an interpolant. -/
namespace LogicUnity.CrossRepo.AppPartialCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open AppMixedSuffix AppRibbonCopy LaverFBridge
open RawBLPWellFormed RawOrderedCopy

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

/-- RowActs at a named positional read, with the actual step. -/
theorem row_image {θ : ℕ → α} {t : Row} {l : ℕ} {J : E.A}
    (act : RowActs E J (t.map θ) l) (i : ℕ) (hi : i+l<t.length) :
    E.act J (θ (t.getD i 0)) = θ (t.getD (i+l) 0) := by
  have h := act.2 i (by simpa using hi)
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hi]
  simpa only [List.getElem_map] using h

theorem cut_image {θ : ℕ → α} {t : Row} {l : ℕ} {J : E.A}
    (act : RowActs E J (t.map θ) l) (fit : l+2≤t.length) :
    E.act J (θ (fromEnd t (l+2))) = θ (fromEnd t 2) := by
  have h := row_image act (t.length-(l+2)) (by omega)
  unfold fromEnd
  rwa [show t.length-(l+2)+l=t.length-2 by omega] at h

theorem ceiling_image {θ : ℕ → α} {t : Row} {l : ℕ} {J : E.A}
    (act : RowActs E J (t.map θ) l) (fit : l+2≤t.length) :
    E.act J (θ (fromEnd t (l+1))) = θ (fromEnd t 1) := by
  have h := row_image act (t.length-(l+1)) (by omega)
  unfold fromEnd
  rwa [show t.length-(l+1)+l=t.length-1 by omega] at h

theorem apEntry_semantic {t : Row} {l x z N : ℕ} {θ : ℕ → α} {J : E.A}
    (tag : RowAt N (t,l)) (mono : StrictMono θ)
    (act : RowActs E J (t.map θ) l) (r : apEntry t l x = some z) :
    seam E θ J (fromEnd t (l+2)) N z = E.act J (θ x) := by
  let A := fromEnd t (l+2)
  let B := fromEnd t (l+1)
  let H := t.headD 0
  have fit := tag.step_fits
  have pos := tag.step_pos
  change l+2≤t.length at fit
  change 0<l at pos
  have ha : A≤N := by
    have h := fromEnd_antitone tag.increasing (show 0<2 by decide)
      (show 2≤l+2 by omega) fit
    exact h.trans tag.own.le
  have hHN : H≤N := by exact (head_le_cut tag.increasing fit).trans ha
  have join : E.act J (θ A) = θ N := (cut_image act fit).trans (congrArg θ tag.own)
  have hcrit : E.crit J = θ H := by
    obtain ⟨⟨_,h⟩,_⟩ := act
    have nz : 0<t.length := by omega
    simpa only [H,head_getD,List.getD_eq_getElem _ _ nz,List.getElem_map] using h
  change (if B<x then none else if x<H then some x else if x<A then
    (if x∈t then some (t.getD (t.idxOf x+l) 0) else none) else some (fromEnd t 2+x-A))=some z at r
  by_cases high : B<x
  · simp [high] at r
  rw [if_neg high] at r
  by_cases low : x<H
  · have e : x=z := by simpa only [if_pos low,Option.some.injEq] using r
    subst z
    rw [seam_old (by omega : x≤N)]
    exact (E.crit_fix J _ (hcrit ▸ mono low)).symm
  rw [if_neg low] at r
  by_cases mid : x<A
  · rw [if_pos mid] at r
    by_cases hx : x∈t
    · rw [if_pos hx] at r
      have it := List.idxOf_lt_length_iff.mpr hx
      have atA : t.length-(l+2)<t.length := by omega
      have ex : t[t.idxOf x]'it=x := List.getElem_idxOf it
      have eA : A=t[t.length-(l+2)]'atA := by dsimp only [A]; rw [fromEnd,List.getD_eq_getElem _ _ atA]
      have il : t.idxOf x < t.length-(l+2) := by
        by_contra! h
        rcases h.eq_or_lt with same | gt
        · have e : t.getD (t.idxOf x) 0 = t.getD (t.length-(l+2)) 0 :=
            congrArg (fun n => t.getD n 0) same.symm
          rw [List.getD_eq_getElem _ _ it,List.getD_eq_getElem _ _ atA,ex,← eA] at e
          exact (ne_of_lt mid) e
        · have o := List.pairwise_iff_getElem.mp tag.increasing _ _ atA it gt
          rw [ex,← eA] at o
          omega
      have nl : t.idxOf x+l < t.length-2 := by omega
      have hN : t.getD (t.idxOf x+l) 0 ≤ N := by
        have last : t.length-2<t.length := by omega
        have hh := List.pairwise_iff_getElem.mp tag.increasing _ _ (show t.idxOf x+l<t.length by omega) last nl
        rw [List.getD_eq_getElem _ _ (by omega : t.idxOf x+l<t.length)]
        have own := tag.own
        change fromEnd t 2=N at own
        rw [fromEnd,List.getD_eq_getElem _ _ last] at own
        exact hh.le.trans (le_of_eq own)
      rw [← Option.some.inj r,seam_old hN]
      have v := row_image act (t.idxOf x) (by omega)
      rw [List.getD_eq_getElem _ _ it,ex] at v
      exact v.symm
    · simp [hx] at r
  · rw [if_neg mid] at r
    have eq := Option.some.inj r
    rw [tag.own] at eq
    by_cases hx : x=A
    · subst x
      have n : z=N := by omega
      rw [n,seam_old le_rfl,join]
    · have hz : N<z := by omega
      rw [seam_after hz]
      congr 2
      omega

theorem semantic_ap {t s s' : Row} {l N l' : ℕ} {θ : ℕ → α} {J p : E.A}
    (tag : RowAt N (t,l)) (mono : StrictMono θ)
    (act : RowActs E J (t.map θ) l) (r : ap s t l = some s')
    (old : RowActs E p (s.map θ) l') :
    RowActs E (E.app J p) (s'.map (seam E θ J (fromEnd t (l+2)) N)) l' := by
  have rel := ap_rel r
  have eq : s'.map (seam E θ J (fromEnd t (l+2)) N) = (s.map θ).map (E.act J) := by
    clear r old
    induction rel with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,apEntry_semantic tag mono act h,ih]
  rw [eq]
  exact rowActs_app E old J

theorem take_rows {θ : ℕ → α} {P : Pat} {w : List E.A}
    (R : Rows E θ P w) {n : ℕ} (h : n≤P.length) : Rows E θ (P.take n) (w.take n) := by
  have R' : Rows E θ (P.take n++P.drop n) w := (List.take_append_drop ..).symm ▸ R
  have got := R'.split.1
  simpa only [List.length_take,min_eq_left h] using got

theorem drop_rows {θ : ℕ → α} {P : Pat} {w : List E.A}
    (R : Rows E θ P w) {n : ℕ} (h : n≤P.length) : Rows E θ (P.drop n) (w.drop n) := by
  have R' : Rows E θ (P.take n++P.drop n) w := (List.take_append_drop ..).symm ▸ R
  have got := R'.split.2
  simpa only [List.length_take,min_eq_left h] using got

theorem mapped_rows {tagRow : Row × ℕ} {N : ℕ} {θ : ℕ → α} {J : E.A}
    {P Q : Pat} {w : List E.A}
    (tag : RowAt N tagRow) (mono : StrictMono θ)
    (act : RowActs E J (tagRow.1.map θ) tagRow.2)
    (R : Rows E θ P w) (e : optMap (remap tagRow) P = some Q) :
    Rows E (seam E θ J (cutLo tagRow) N) Q (w.map (E.app J)) := by
  obtain ⟨t,l⟩ := tagRow
  have rel := optMap_rel _ e
  clear e
  induction rel generalizing w with
  | nil =>
    cases R
    exact .nil
  | @cons r r' P Q h _ ih =>
    cases R with
    | @cons _ u _ w hd tl =>
      unfold remap at h
      cases out : ap r.1 t l with
      | none => simp [out] at h
      | some im =>
        have eq : (im,r.2)=r' := by simpa [out] using h
        subst r'
        exact .cons (semantic_ap tag mono act out hd) (ih tl)

/-- Deterministic update on labels and their chart. It also works before
evaluation, with syntax for labels and a given action of each label. -/
def copyData {β : Type*} (app : β → β → β) (act : β → α → α)
    (P : Pat) (θ : ℕ → α) (ws : List β) : (ℕ → α) × List β :=
  match P.getLast?, ws.getLast? with
  | some r, some J =>
    let A := cutLo r
    let B := cutHi r
    let N := P.length
    (fun i => if i ≤ N then θ i else act J (θ (i-(N-A))),
      ws.take (N-1) ++ ((ws.drop (A-1)).take (B-A)).map (app J))
  | _, _ => (θ,ws)

theorem realize_copied_exact {P Q : Pat} {θ : ℕ → α} {words : List E.A} {J : E.A}
    (v : Valid P) (R : Rows E θ P words) (mono : StrictMono θ)
    (last : words.getLast? = some J) (copy : copied P = some Q) :
    let data := copyData E.app E.act P θ words
    let ψ := data.1
    let w := data.2
    ∃ (parent child : Capped E),
      StrictMono ψ ∧ Valid Q ∧ Rows E ψ Q w ∧ w.getLast? = some child.word ∧
      parent.word = J ∧ parent.top = θ (P.length+1) ∧
      child.top = parent.top ∧ child.top = ψ (Q.length+1) ∧
      Capped.Below child parent ∧ (∀ j≤P.length, ψ j = θ j) := by
  obtain ⟨r,hr,act⟩ := R.last last
  simp only [copyData,hr,last]
  have sz : 2<P.length := by
    have b := v.base_len
    by_contra! e
    have eq : P.length=2 := by omega
    simp [copied,eq] at copy
  obtain ⟨Y,eY⟩ := List.getLast?_eq_some_iff.mp hr
  have iy : Y.length<P.length := by rw [eY]; simp
  have ee : P[Y.length] = r := by
    obtain rfl := eY
    simp
  have tag := v.rows Y.length iy
  rw [ee,show Y.length+1=P.length by rw [eY]; simp] at tag
  have e := copy
  rw [copied,if_neg (by omega),hr] at e
  obtain ⟨vq,lenQ⟩ := copiedWith_valid v sz tag e
  let A := cutLo r
  let B := cutHi r
  let N := P.length
  let ψ := seam E θ J A N
  have cuts' := cuts tag
  have ltAB : A < B := cuts'.1
  have bN : B ≤ N := cuts'.2
  have aN := ltAB.le.trans bN
  have jA : E.act J (θ A) = θ N :=
    (cut_image act tag.step_fits).trans (congrArg θ tag.own)
  have jB : E.act J (θ B) = θ (N+1) :=
    (ceiling_image act tag.step_fits).trans (congrArg θ tag.next)
  have mp : StrictMono ψ := seam_mono mono aN jA
  have same : ∀ j≤N, ψ j = θ j := fun _ h => seam_old h
  change (if r.1.length<r.2+2 ∨ A<1 then none else
    (optMap (remap r) (spanRows P r)).map (P.dropLast++·)) = some Q at e
  split at e
  · contradiction
  rename_i ok
  cases hC : optMap (remap r) (spanRows P r) with
  | none => simp [hC] at e
  | some C =>
    have shape : P.dropLast++C=Q := by simpa [hC] using e
    let t := (words.drop (A-1)).take (B-A)
    have capA : 0<A := by by_contra! h; exact ok (Or.inr (by omega))
    have rs : Rows E θ (spanRows P r) t := by
      apply take_rows (drop_rows R (by omega : A-1 ≤ P.length))
      simp only [List.length_drop]
      omega
    have got := mapped_rows tag mono act rs hC
    have lenT : t.length=B-A := by
      have p := rs.length_eq
      change (spanRows P r).length=t.length at p
      exact p.symm.trans (span_length capA bN)
    obtain ⟨prev,tlast⟩ : ∃ prev, t.getLast?=some prev := by
      cases h : t.getLast? with
      | none =>
        have h' := List.getLast?_eq_none_iff.mp h
        rw [h',List.length_nil] at lenT
        omega
      | some prev => exact ⟨prev,rfl⟩
    let s := words.take (P.length-1)
    have rp : Rows E θ P.dropLast s := by
      have ld : P.dropLast=Y := by rw [eY,List.dropLast_concat]
      obtain ⟨rY,_⟩ := (show Rows E θ (Y++[r]) words from eY ▸ R).split
      rw [ld]
      simpa [s,show P.length-1=Y.length by rw [eY]; simp] using rY
    have rp' := rp.agree
      (fun a ha x hx => (valid_bounded (v.dropLast sz) a ha x hx).trans (by simp [List.length_dropLast]; omega)) same
    have allRows : Rows E ψ Q (s++t.map (E.app J)) := shape ▸ (rp'.append got)
    have endW : (s++t.map (E.app J)).getLast?=some (E.app J prev) := by
      have hne : t.map (E.app J) ≠ [] := by
        intro eq
        have h := congrArg List.getLast? eq
        simp [List.getLast?_map,tlast] at h
      rw [List.getLast?_append_of_ne_nil _ hne,List.getLast?_map,tlast]
      rfl
    have bound : N < Q.length+1 := by change Q.length=N-1+(B-A) at lenQ; omega
    have eqCap : ψ (Q.length+1) = θ (N+1) := by
      change seam E θ J A N (Q.length+1) = θ (N+1)
      rw [seam_after bound,← jB]
      congr 2
      change Q.length=N-1+(B-A) at lenQ
      omega
    have ch : E.crit (E.app J prev) < θ (N+1) := by
      rw [← eqCap]
      exact rows_last_crit_lt allRows vq mp endW
    exact ⟨⟨_,J,rows_last_crit_lt R v mono last⟩,⟨_,E.app J prev,ch⟩,mp,vq,allRows,endW,
      rfl,rfl,rfl,eqCap.symm,Or.inr ⟨rfl,prev,rfl⟩,same⟩

/-- One genuine same-cap step for the successful literal Copied
operation. This is the pre-completion part of M. -/
theorem realize_copied {P Q : Pat} {θ : ℕ → α} {words : List E.A} {J : E.A}
    (v : Valid P) (R : Rows E θ P words) (mono : StrictMono θ)
    (last : words.getLast? = some J) (copy : copied P = some Q) :
    ∃ (ψ : ℕ → α) (w : List E.A) (parent child : Capped E),
      StrictMono ψ ∧ Valid Q ∧ Rows E ψ Q w ∧ w.getLast? = some child.word ∧
      parent.word = J ∧ parent.top = θ (P.length+1) ∧
      child.top = parent.top ∧ child.top = ψ (Q.length+1) ∧
      Capped.Below child parent ∧ (∀ j≤P.length, ψ j = θ j) := by
  obtain ⟨p,c,h⟩ := realize_copied_exact v R mono last copy
  exact ⟨_,_,p,c,h⟩

end LogicUnity.CrossRepo.AppPartialCopy

#print axioms LogicUnity.CrossRepo.AppPartialCopy.apEntry_semantic
#print axioms LogicUnity.CrossRepo.AppPartialCopy.semantic_ap

#print axioms LogicUnity.CrossRepo.AppPartialCopy.realize_copied
