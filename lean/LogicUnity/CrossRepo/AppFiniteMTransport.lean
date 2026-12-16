import LogicUnity.CrossRepo.AppFiniteLimitTransport
import LogicUnity.CrossRepo.AppSemanticCompletion

namespace LogicUnity.CrossRepo.AppFiniteMTransport

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawBLPWellFormed RawOrderedCopy RawCallOrder ReflectionCompletion
open AppFiniteCriticalAction AppFiniteSourceSupply AppFiniteLimitTransport
open AppMixedSuffix (Bounded valid_bounded)

variable {K : ℕ}

theorem row_image {θ : ℕ → ℕ} {t : Row} {l : ℕ} {J : LTerm}
    (act : Row K J (t.map θ) l) (i : ℕ) (hi : i+l<t.length) :
    actN K J (θ (t.getD i 0)) = θ (t.getD (i+l) 0) := by
  have h := act.2 i (by simpa using hi)
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hi]
  simpa only [List.getElem_map] using h

theorem cut_image {θ : ℕ → ℕ} {t : Row} {l : ℕ} {J : LTerm}
    (act : Row K J (t.map θ) l) (fit : l+2≤t.length) :
    actN K J (θ (fromEnd t (l+2))) = θ (fromEnd t 2) := by
  have h := row_image act (t.length-(l+2)) (by omega)
  unfold fromEnd
  rwa [show t.length-(l+2)+l=t.length-2 by omega] at h

theorem ceiling_image {θ : ℕ → ℕ} {t : Row} {l : ℕ} {J : LTerm}
    (act : Row K J (t.map θ) l) (fit : l+2≤t.length) :
    actN K J (θ (fromEnd t (l+1))) = θ (fromEnd t 1) := by
  have h := row_image act (t.length-(l+1)) (by omega)
  unfold fromEnd
  rwa [show t.length-(l+1)+l=t.length-1 by omega] at h

theorem apEntry_semantic {t : Row} {l x z N : ℕ} {θ : ℕ → ℕ} {J : LTerm}
    (tag : RowAt N (t,l)) (mono : Good K θ (N+1))
    (act : Row K J (t.map θ) l) (r : apEntry t l x = some z) :
    seam K θ J (fromEnd t (l+2)) N z = actN K J (θ x) := by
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
  have join : actN K J (θ A) = θ N := (cut_image act fit).trans (congrArg θ tag.own)
  have hcrit : sigN K J = θ H := by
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
    exact (actN_fix (a:=J) (hcrit ▸ mono.mono low (hHN.trans (Nat.le_succ _)))).symm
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

theorem semantic_ap {t s s' : Row} {l N l' : ℕ} {θ : ℕ → ℕ} {J p : LTerm}
    (tag : RowAt N (t,l)) (mono : Good K θ (N+1))
    (act : Row K J (t.map θ) l) (r : ap s t l = some s')
    (old : Row K p (s.map θ) l') :
    Row K (LTerm.dot J p) (s'.map (seam K θ J (fromEnd t (l+2)) N)) l' := by
  have rel := ap_rel r
  have eq : s'.map (seam K θ J (fromEnd t (l+2)) N) = (s.map θ).map (actN K J) := by
    clear r old
    induction rel with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,apEntry_semantic tag mono act h,ih]
  rw [eq]
  exact old.transport J

theorem take_rows {θ : ℕ → ℕ} {P : Pat} {w : List LTerm}
    (R : Rows K θ P w) {n : ℕ} (h : n≤P.length) : Rows K θ (P.take n) (w.take n) := by
  have R' : Rows K θ (P.take n++P.drop n) w := (List.take_append_drop ..).symm ▸ R
  have got := R'.split.1
  simpa only [List.length_take,min_eq_left h] using got

theorem drop_rows {θ : ℕ → ℕ} {P : Pat} {w : List LTerm}
    (R : Rows K θ P w) {n : ℕ} (h : n≤P.length) : Rows K θ (P.drop n) (w.drop n) := by
  have R' : Rows K θ (P.take n++P.drop n) w := (List.take_append_drop ..).symm ▸ R
  have got := R'.split.2
  simpa only [List.length_take,min_eq_left h] using got

theorem mapped_rows {tagRow : Row × ℕ} {N : ℕ} {θ : ℕ → ℕ} {J : LTerm}
    {P Q : Pat} {w : List LTerm}
    (tag : RowAt N tagRow) (mono : Good K θ (N+1))
    (act : Row K J (tagRow.1.map θ) tagRow.2)
    (R : Rows K θ P w) (e : optMap (remap tagRow) P = some Q) :
    Rows K (seam K θ J (cutLo tagRow) N) Q (w.map (LTerm.dot J)) := by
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


theorem seam_window {K θ w a N B D} (g : Good K θ D) (aB : a ≤ B) (BN : B ≤ D)
    (aN : a ≤ N) (ND : N ≤ D) (join : actN K w (θ a) = θ N)
    (h : actN K w (θ B) < K) :
    Good K (seam K θ w a N) (N+(B-a)) := by
  constructor
  · intro i j ij jN
    by_cases hj : j ≤ N
    · rw [seam_old (ij.le.trans hj),seam_old hj]
      exact g.mono ij (hj.trans ND)
    · rw [seam_after (not_le.1 hj)]
      have cap : j-(N-a) ≤ B := by omega
      have act : actN K w (θ (j-(N-a))) < K :=
        (actN_mono K w (g.le cap BN)).trans_lt h
      by_cases hi : i ≤ N
      · rw [seam_old hi]
        have lt := actN_strict_active (g.mono (show a < j-(N-a) by omega) (cap.trans BN))
          (lt_of_le_of_lt (actN_mono K w (g.le (show a ≤ j-(N-a) by omega) (cap.trans BN))) act)
        rw [join] at lt
        exact (g.le hi ND).trans_lt lt
      · rw [seam_after (not_le.1 hi)]
        have lt := g.mono (show i-(N-a) < j-(N-a) by omega) (cap.trans BN)
        exact actN_strict_active lt ((actN_mono K w lt.le).trans_lt act)
  · by_cases eq : B-a = 0
    · simp only [eq,Nat.add_zero,seam_old le_rfl]
      exact (g.le ND le_rfl).trans_lt g.active
    · rw [seam_after (show N < N+(B-a) by omega),show N+(B-a)-(N-a)=B by omega]
      exact h


theorem realize_copied {P Q : Pat} {θ : ℕ → ℕ} {words : List LTerm} {J : LTerm}
    (v : Valid P) (R : Rows K θ P words) (mono : Good K θ (P.length+1))
    (last : words.getLast? = some J) (copy : copied P = some Q) :
    ∃ ψ w child,
      Good K ψ (Q.length+1) ∧ Valid Q ∧ Rows K ψ Q w ∧ w.getLast? = some child ∧
      ψ (Q.length+1) = θ (P.length+1) ∧
      depth (θ (P.length+1)) child < depth (θ (P.length+1)) J ∧
      (∀ j≤P.length, ψ j = θ j) := by
  obtain ⟨r,hr,act⟩ := R.last last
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
  let ψ := seam K θ J A N
  have cuts' := cuts tag
  have ltAB : A < B := cuts'.1
  have bN : B ≤ N := cuts'.2
  have aN := ltAB.le.trans bN
  have jA : actN K J (θ A) = θ N :=
    (cut_image act tag.step_fits).trans (congrArg θ tag.own)
  have jB : actN K J (θ B) = θ (N+1) :=
    (ceiling_image act tag.step_fits).trans (congrArg θ tag.next)
  have mp0 := seam_window mono ltAB.le (bN.trans (Nat.le_succ _)) aN
    (Nat.le_succ _) jA (by rw [jB]; exact mono.active)
  have mp : Good K ψ (Q.length+1) := by
    have ll : Q.length+1 = N+(B-A) := by change Q.length=N-1+(B-A) at lenQ; omega
    exact ll.symm ▸ mp0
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
    have rs : Rows K θ (spanRows P r) t := by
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
    have rp : Rows K θ P.dropLast s := by
      have ld : P.dropLast=Y := by rw [eY,List.dropLast_concat]
      obtain ⟨rY,_⟩ := (show Rows K θ (Y++[r]) words from eY ▸ R).split
      rw [ld]
      simpa [s,show P.length-1=Y.length by rw [eY]; simp] using rY
    have rp' := rp.agree
      (fun a ha x hx => (valid_bounded (v.dropLast sz) a ha x hx).trans (by simp [List.length_dropLast]; omega)) same
    have allRows : Rows K ψ Q (s++t.map (LTerm.dot J)) := shape ▸ (rp'.append got)
    have endW : (s++t.map (LTerm.dot J)).getLast?=some (LTerm.dot J prev) := by
      have hne : t.map (LTerm.dot J) ≠ [] := by
        intro eq
        have h := congrArg List.getLast? eq
        simp [List.getLast?_map,tlast] at h
      rw [List.getLast?_append_of_ne_nil _ hne,List.getLast?_map,tlast]
      rfl
    have bound : N < Q.length+1 := by change Q.length=N-1+(B-A) at lenQ; omega
    have eqCap : ψ (Q.length+1) = θ (N+1) := by
      change seam K θ J A N (Q.length+1) = θ (N+1)
      rw [seam_after bound,← jB]
      congr 2
      change Q.length=N-1+(B-A) at lenQ
      omega
    exact ⟨ψ,_,.dot J prev,mp,vq,allRows,endW,eqCap,
      depth_drop (last_active R v mono last) mono.active.le prev,same⟩

theorem even_rowActs {w : LTerm} (xs : List ℕ) (nz : 0 < xs.length)
    (crit : sigN K w = xs[0]'nz) : Row K w (xs ++ xs.map (actN K w)) xs.length := by
  refine ⟨⟨by simp; omega,?_⟩,?_⟩
  · rw [List.getElem_append_left nz]
    exact crit
  · intro i hi
    have fit : i<xs.length := by simp at hi; omega
    rw [List.getElem_append_left fit,List.getElem_append_right (by omega),List.getElem_map]
    congr 2
    omega

theorem odd_rowActs {w : LTerm} (xs : List ℕ) (nz : 0 < xs.length)
    (crit : sigN K w = xs[0]'nz) :
    Row K w (xs ++ xs.map (actN K w) ++ [actN K w (actN K w (xs[0]'nz))]) xs.length := by
  refine ⟨⟨by simp,?_⟩,?_⟩
  · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left nz]
    exact crit
  · intro i hi
    have le : i ≤ xs.length := by simp at hi; omega
    rcases le.lt_or_eq with lt | rfl
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left lt,
        List.getElem_append_left (by simp; omega),List.getElem_append_right (by omega),
        List.getElem_map]
      congr 2
      omega
    · have e : xs.length + xs.length = (xs++xs.map (actN K w)).length := by simp
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_right le_rfl,
        List.getElem_map,List.getElem_append_right (by omega)]
      simp

theorem image_head {w : LTerm} {xs : List ℕ} {l : ℕ}
    (h : Row K w xs l) (len : xs.length = 2*l+1) (pos : 0<l) :
    (xs.take l).map (actN K w) = (xs.drop l).dropLast := by
  apply List.ext_getElem
  · simp [len]; omega
  · intro i h1 h2
    have inx : i<l := by simp [len] at h1; omega
    rw [List.getElem_map,List.getElem_take,List.getElem_dropLast,List.getElem_drop]
    simpa only [Nat.add_comm l i] using h.2 i (by omega)

theorem image_last {w : LTerm} {xs : List ℕ} {l : ℕ}
    (h : Row K w xs l) (len : xs.length = 2*l+1) (pos : 0<l) :
    xs[2*l]'(by omega) = actN K w (actN K w (xs[0]'(by omega))) := by
  have e₀ := h.2 0 (by omega)
  have e₁ := h.2 l (by omega)
  simpa only [Nat.zero_add,two_mul,e₀] using e₁.symm

theorem compPts_good {θ : ℕ → ℕ} {i D : ℕ} {ys : List ℕ}
    (mono : Good K θ D) (cut : i+1 ≤ D) (ord : ys.Pairwise (· < ·))
    (bound : ∀ y ∈ ys, θ i < y ∧ y < θ (i+1)) :
    Good K (compPts θ i ys.length ys) (D+ys.length) := by
  refine ⟨?_,?_⟩
  · intro a b ab bD
    change a<b at ab
    by_cases bi : b ≤ i
    · rw [compPts_low (by omega),compPts_low bi]
      exact mono.mono ab (bi.trans (by omega))
    by_cases bm : b ≤ i + ys.length
    · rw [compPts_mid rfl (by omega) bm]
      by_cases ai : a ≤ i
      · rw [compPts_low ai]
        exact (mono.le ai (by omega)).trans_lt (bound _ (List.getElem_mem _)).1
      · rw [compPts_mid rfl (by omega) (by omega)]
        exact List.pairwise_iff_getElem.mp ord _ _ _ _ (by omega)
    · rw [compPts_high (y := b) (by omega)]
      have up : θ (i+1) ≤ θ (b-ys.length) := mono.le (by omega) (by omega)
      by_cases ai : a ≤ i
      · rw [compPts_low ai]
        exact ((mono.le ai (by omega)).trans_lt (mono.mono (show i < i+1 by omega) cut)).trans_le up
      by_cases am : a ≤ i+ys.length
      · rw [compPts_mid rfl (by omega) am]
        exact (bound _ (List.getElem_mem _)).2.trans_le up
      · rw [compPts_high (y := a) (by omega)]
        exact mono.mono (by omega) (by omega)
  · rw [compPts_high (by omega)]
    simpa using mono.active

theorem rows_repeat {θ : ℕ → ℕ} {P : Pat} {w : LTerm}
    (H : ∀ r∈P, Row K w (r.1.map θ) r.2) :
    Rows K θ P (List.replicate P.length w) := by
  induction P with
  | nil => exact .nil
  | cons a P ih =>
    exact .cons (H a (by simp)) (ih (fun r hr => H r (by simp [hr])))

theorem rows_rename {θ ψ : ℕ → ℕ} {P : Pat} {ws : List LTerm} {i u : ℕ}
    (R : Rows K θ P ws) (eq : ∀ x, ψ (bump i u x) = θ x) :
    Rows K ψ (P.map (laterRow i u)) ws := by
  induction R with
  | nil => exact .nil
  | @cons r w P ws hr _ ih =>
    have e : (r.1.map (bump i u)).map ψ = r.1.map θ := by
      simp only [List.map_map]
      exact List.map_congr_left (fun x _ => eq x)
    refine .cons ?_ ih
    change Row K w ((r.1.map (bump i u)).map ψ) r.2
    rwa [e]

theorem comp_preserves_last {w : List LTerm} {i u : ℕ}
    (h0 : 0 < i) (hi : i≤w.length) :
    (w.take (i-1) ++ List.replicate (u+1) (w[i-1]'(by omega)) ++ w.drop i).getLast? =
      w.getLast? := by
  by_cases ht : i<w.length
  · have nd : w.drop i ≠ [] := by
      intro e
      have d := congrArg List.length e
      simp at d
      omega
    rw [List.getLast?_append_of_ne_nil _ nd]
    conv_rhs => rw [← List.take_append_drop i w,List.getLast?_append_of_ne_nil _ nd]
  · have eq : i=w.length := by omega
    have ed : w.drop i=[] := by simp [eq]
    rw [ed,List.append_nil,List.getLast?_append_of_ne_nil _ (by simp)]
    simp [eq,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : w.length-1<w.length)]

theorem realize_comp {P : Pat} {θ : ℕ → ℕ} {words : List LTerm}
    (v : Valid P) (R : Rows K θ P words) (mono : Good K θ (P.length+1))
    {i : ℕ} (pos : 0 < i) (inP : i≤P.length)
    {r : Row×ℕ} (er : P[i-1]'(by omega)=r) (suit : suitable r.1=true)
    (T : Row) (ord : Increasing (T.insertionSort (·≤·)))
    (bin : ∀ x∈T.insertionSort (·≤·), gapLo r<x ∧ x<gapHi r) :
    ∃ ψ ws, Good K ψ ((comp P i T).length+1) ∧ Valid (comp P i T) ∧ Rows K ψ (comp P i T) ws ∧
      ws.getLast? = words.getLast? ∧ ψ ((comp P i T).length+1) = θ (P.length+1) ∧
      (∀ j≤ i, ψ j=θ j) := by
  let U := T.insertionSort (·≤·)
  let u := U.length
  have valid' := (comp_post v pos inP er suit T ord bin).1
  by_cases empty : u=0
  · have simpC : comp P i T=P := by unfold comp; rw [if_pos empty]
    exact ⟨θ,words,simpC.symm ▸ mono,simpC.symm ▸ v,simpC.symm ▸ R,rfl,by rw [simpC],fun _ _=>rfl⟩
  have hit : P[i-1]?=some r :=
    (List.getElem?_eq_getElem (by omega)).trans (congrArg some er)
  have shape : comp P i T=(P.take (i-1)++compBlock r i U)++(P.drop i).map (laterRow i u) := by
    unfold comp
    rw [if_neg empty,hit]
    simp only [compBlock,completedCore,List.append_assoc]
    rfl
  have eqLen : (comp P i T).length = P.length+u := by
    rw [shape]
    simp only [List.length_append,List.length_take,comp_block_length,List.length_map,List.length_drop]
    change min (i-1) P.length+(u+1)+(P.length-i)=P.length+u
    omega
  have lw := R.length_eq
  have wi : i-1<words.length := by omega
  let J := words[i-1]'wi
  have row : RowAt i r := by
    have e := v.rows (i-1) (by omega)
    rwa [er,show i-1+1=i by omega] at e
  have act : Row K J (r.1.map θ) r.2 := by
    have e := R.get (i := i-1) (by omega) wi
    change Row K J ((P[i-1]'(by omega)).1.map θ) (P[i-1]'(by omega)).2 at e
    rwa [er] at e
  obtain ⟨sz,l2⟩ := suitable_size row suit
  let l := r.2
  let xs := r.1.map θ
  let ys := (U.map θ).map (actN K J)
  let ψ := compPts θ i u ys
  have lenY : ys.length=u := by simp [ys,u]
  have lpos : 0<l := by omega
  have lenXs : xs.length=2*l+1 := by simpa [xs,l] using sz
  have hiEq : gapHi r = r.1[r.2]'(by omega) := List.getD_eq_getElem _ _ _
  have ownEq : r.1[r.1.length-2]'(by omega) = i := by
    have h := row.own
    unfold fromEnd at h
    rwa [List.getD_eq_getElem _ _ (by omega)] at h
  have nextEq : r.1[2*r.2]'(by omega) = i+1 := by
    have h := row.next
    unfold fromEnd at h
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    rw [← h]
    congr 1
    omega
  have lowImg : actN K J (θ (gapLo r)) = θ i := by
    have e := row_image act (r.2-1) (by omega)
    change actN K J (θ (gapLo r)) = _ at e
    rw [show r.2-1+r.2=r.1.length-2 by omega,List.getD_eq_getElem _ _ (by omega),ownEq] at e
    exact e
  have highImg : actN K J (θ (gapHi r)) = θ (i+1) := by
    have e := row_image act r.2 (by omega)
    change actN K J (θ (gapHi r)) = _ at e
    rw [← two_mul,List.getD_eq_getElem _ _ (by omega),nextEq] at e
    exact e
  have cut : i+1 ≤ P.length+1 := by omega
  have maxr : gapHi r ≤ P.length+1 := by
    rw [hiEq]
    exact (row.entry_le (List.getElem_mem _)).trans cut
  have hiActive : actN K J (θ (gapHi r)) < K :=
    highImg.symm ▸ ((mono.le cut le_rfl).trans_lt mono.active)
  have ybound : ∀ y∈ys, θ i<y ∧ y<θ (i+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hb,hc⟩ := bin t ht
    have tActive := (actN_mono K J (mono.mono hc maxr).le).trans_lt hiActive
    have upper := actN_strict_active (mono.mono hc maxr) tActive
    have lowOrd := mono.mono hb (hc.le.trans maxr)
    have lower := actN_strict_active lowOrd
      ( (actN_mono K J lowOrd.le).trans_lt tActive)
    exact ⟨lowImg ▸ lower,highImg ▸ upper⟩
  have yord : ys.Pairwise (· < ·) := by
    simp only [ys,List.pairwise_map]
    apply ord.imp_of_mem
    intro x y hx hy lt
    have yb := (bin y hy).2
    have xy := mono.mono lt (yb.le.trans maxr)
    exact actN_strict_active xy
      ((actN_mono K J (xy.le.trans (mono.mono yb maxr).le)).trans_lt hiActive)
  have mp : Good K ψ ((comp P i T).length+1) := by
    have h := compPts_good mono cut yord ybound
    rw [eqLen]
    simpa [ψ,lenY,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have before : Rows K ψ (P.take (i-1)) (words.take (i-1)) := by
    apply (take_rows R (by omega)).agree (N := i) _ (fun _ h => compPts_low h)
    intro r' hr x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_take] at hx
    have lt : k< i-1 := by simp only [List.length_take] at hk; omega
    exact ((v.rows k (by omega)).entry_le hx).trans (by omega)
  have after := rows_rename (drop_rows R inP) (compPts_bump θ i u ys)
  have coreMap (W : Row) (bd : ∀ x∈completedCore r W, x≤ i) :
      (completedCore r W).map ψ = xs.take l ++ W.map θ ++ (xs.drop l).dropLast := by
    rw [List.map_congr_left (fun x hx => compPts_low (bd x hx))]
    simp only [completedCore,xs,l,List.map_append,List.map_take,List.map_drop,List.map_dropLast]
  have HH := image_head act lenXs lpos
  have hh : 0<xs.length := by omega
  have lastImg : actN K J (actN K J (xs[0]'hh)) = θ (i+1) := by
    rw [← image_last act lenXs lpos]
    simp only [List.getElem_map,nextEq]
  have ep (W : Row) : 0<(xs.take l ++ W.map θ).length := by simp [lenXs]; omega
  have ec (W : Row) : sigN K J = (xs.take l ++ W.map θ)[0]'(ep W) := by
    rw [List.getElem_append_left (by simp [lenXs]; omega),List.getElem_take]
    exact act.1.2
  have mid : Rows K ψ (compBlock r i U) (List.replicate (u+1) J) := by
    rw [← comp_block_length r i U]
    apply rows_repeat
    intro q hq
    unfold compBlock at hq
    rcases List.mem_append.mp hq with even | odd
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp even
      have ku : k< u := by simpa [u] using hk
      let W := U.take (k+1)
      have b : ∀ x∈W, gapLo r<x ∧ x<gapHi r :=
        fun x hx => bin x ((List.take_sublist ..).subset hx)
      have core := (core_order row suit ord.take b).2.1
      change Row K J ((completedCore r W ++ List.range' (i+1) (k+1)).map ψ) (l+k+1)
      rw [List.map_append,coreMap W core,compPts_range lenY _ (by omega),← HH]
      have e : ys.take (k+1) = (W.map θ).map (actN K J) := by simp [ys,W,List.map_take]
      rw [e]
      have len : (xs.take l ++ W.map θ).length = l+k+1 := by simp [W,lenXs]; omega
      simpa only [List.map_append,List.append_assoc,len] using
        even_rowActs (xs.take l ++ W.map θ) (ep W) (ec W)
    · obtain rfl := List.mem_singleton.mp odd
      have core := (core_order row suit ord bin).2.1
      change Row K J ((completedCore r U ++ List.range' (i+1) (u+1)).map ψ) (l+u)
      rw [List.map_append,coreMap _ core,← HH,List.range'_concat,List.map_append,
        compPts_range lenY _ le_rfl,List.take_of_length_le (l:=ys) lenY.le]
      have finalPt : ψ (i+1+1*u)=θ (i+1) := by
        change compPts θ i u ys (i+1+1*u)=θ (i+1)
        rw [compPts_high (by omega)]
        congr 1
        omega
      simp only [List.map_cons,List.map_nil,finalPt]
      have len : (xs.take l ++ U.map θ).length = l+u := by simp [lenXs,u]; omega
      have head : (xs.take l ++ U.map θ)[0]'(ep U) = xs[0]'hh := by
        rw [List.getElem_append_left (by simp [lenXs]; omega),List.getElem_take]
      simpa only [List.map_append,List.append_assoc,len,ys,head,lastImg] using
        odd_rowActs (xs.take l ++ U.map θ) (ep U) (ec U)
  refine ⟨ψ,words.take (i-1)++List.replicate (u+1) J++words.drop i,mp,valid',?_,
    comp_preserves_last pos (by omega),?_,fun _ h=>compPts_low h⟩
  · rw [shape]
    exact (before.append mid).append after
  · rw [eqLen]
    change compPts θ i u ys (P.length+u+1) = _
    rw [compPts_high (by omega)]
    congr 1
    omega

theorem realize_fullcomp {P : Pat} {θ : ℕ → ℕ} {words : List LTerm}
    (v : Valid P) (R : Rows K θ P words) (mono : Good K θ (P.length+1))
    {k : ℕ} (idx : k<P.length) (suit : suitable P[k].1=true) :
    ∃ ψ ws, Good K ψ ((fullcomp P (k+1)).length+1) ∧ Valid (fullcomp P (k+1)) ∧ Rows K ψ (fullcomp P (k+1)) ws ∧
      ws.getLast? = words.getLast? ∧ ψ ((fullcomp P (k+1)).length+1) = θ (P.length+1) ∧
      (∀ j≤2, ψ j=θ j) := by
  let r := P[k]
  let T := inserted P (gapLo r) (gapHi r)
  have row : RowAt (k+1) r := v.rows k idx
  have bound : gapHi r≤P.length := by have := (gap_bounds row suit).2.1; omega
  have defn : fullcomp P (k+1)=comp P (k+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem idx]
    rfl
  have h := inserted_sort v (lo := gapLo r) bound
  rw [defn]
  obtain ⟨ψ,ws,mp,vc,rc,wc,top,lo⟩ :=
    realize_comp v R mono (i:=k+1) (by omega) (by omega) (r:=r) (by simp [r]) suit T h.1 h.2
  have hk := suitable_after_base v idx suit
  exact ⟨ψ,ws,mp,vc,rc,wc,top,fun j hj => lo j (by omega)⟩

theorem realize_completion_fold {Q : Pat} :
    ∀ is : List ℕ, ∀ {P : Pat} {θ : ℕ → ℕ} {words : List LTerm},
      Valid P → Rows K θ P words → Good K θ (P.length+1) → List.Pairwise (· > ·) is →
      (∀ k∈is,∃ h : k<P.length,∃ g : k<Q.length,P[k]=Q[k] ∧ suitable Q[k].1=true) →
      ∃ ψ ws, Good K ψ ((is.foldl (fun X k=>fullcomp X (k+1)) P).length+1) ∧ Valid (is.foldl (fun X k=>fullcomp X (k+1)) P) ∧
        Rows K ψ (is.foldl (fun X k=>fullcomp X (k+1)) P) ws ∧
        ws.getLast? = words.getLast? ∧
        ψ ((is.foldl (fun X k=>fullcomp X (k+1)) P).length+1)=θ (P.length+1) ∧
        (∀ j≤2,ψ j=θ j) := by
  intro is
  induction is with
  | nil =>
    intro P θ words v R mono _ _
    exact ⟨θ,words,mono,v,R,rfl,rfl,fun _ _=>rfl⟩
  | cons k K ih =>
    intro P θ words v R mono order items
    obtain ⟨hk,hq,eq,suit⟩ := items k (List.mem_cons_self ..)
    have good : suitable P[k].1=true := by rwa [eq]
    obtain ⟨_,kept,len⟩ := fullcomp_post v hk good
    obtain ⟨φ,us,mp,vp,rp,wp,tp,lp⟩ := realize_fullcomp v R mono hk good
    have items' : ∀ j∈K, ∃ h : j<(fullcomp P (k+1)).length,
        ∃ g : j<Q.length,(fullcomp P (k+1))[j]=Q[j] ∧ suitable Q[j].1=true := by
      intro j hj
      obtain ⟨jp,jq,same,fit⟩ := items j (List.mem_cons_of_mem _ hj)
      have earlier := (List.pairwise_cons.mp order).1 j hj
      have jl : j<(P.take k).length := by rw [List.length_take]; omega
      have eq' := kept.getElem jl
      rw [List.getElem_take] at eq'
      exact ⟨jp.trans_le len,jq,eq'.symm.trans same,fit⟩
    obtain ⟨ψ,ws,mq,vq,rq,wq,tq,lq⟩ := ih vp rp mp (List.pairwise_cons.mp order).2 items'
    exact ⟨ψ,ws,mq,vq,rq,wq.trans wp,tq.trans tp,fun j h=>(lq j h).trans (lp j h)⟩


/-- The literal M call is one active application followed by a
completion fold that only renames or reuses its words. -/
theorem realize_M {K P Q θ words J m} (v : Valid P) (R : Rows K θ P words)
    (g : Good K θ (P.length+1)) (lastP : words.getLast? = some J) (run : M P = some Q)
    (lining : Lined K (θ 0) m (θ 1) (θ 2)) :
    ∃ ψ ws child, Good K ψ (Q.length+1) ∧ Valid Q ∧ Rows K ψ Q ws ∧
      ws.getLast? = some child ∧ ψ (Q.length+1) = θ (P.length+1) ∧
      depth (θ (P.length+1)) child < depth (θ (P.length+1)) J ∧
      (∀ j≤2, ψ j=θ j) ∧ Lined K (ψ 0) m (ψ 1) (ψ 2) := by
  unfold M at run
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨φ,us,child,mp,vc,rc,wc,top,drop,keep⟩ :=
    realize_copied v R g lastP cp
  let is := (List.range C.length).reverse.filter (fun k => suitable (C.getD k ([],0)).1)
  have order : List.Pairwise (· > ·) is :=
    List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse
  have items : ∀ k∈is,∃ h : k<C.length,∃ g : k<C.length,C[k]=C[k] ∧ suitable C[k].1=true := by
    intro k hk
    have mem := List.mem_filter.mp hk
    have b := List.mem_range.mp (List.mem_reverse.mp mem.1)
    exact ⟨b,b,rfl,by simpa only [List.getD_eq_getElem _ _ b] using mem.2⟩
  obtain ⟨ψ,ws,mq,vq,rq,wq,tq,lq⟩ := realize_completion_fold is vc rc mp order items
  have low : ∀ j≤2,ψ j=θ j := fun j h => (lq j h).trans (keep j (h.trans v.base_len))
  refine ⟨ψ,ws,child,mq,vq,rq,wq.trans wc,tq.trans top,drop,low,?_⟩
  rwa [low 0 (by decide),low 1 (by decide),low 2 (by decide)]

end LogicUnity.CrossRepo.AppFiniteMTransport

#print axioms LogicUnity.CrossRepo.AppFiniteMTransport.apEntry_semantic
#print axioms LogicUnity.CrossRepo.AppFiniteMTransport.realize_copied
#print axioms LogicUnity.CrossRepo.AppFiniteMTransport.realize_comp
#print axioms LogicUnity.CrossRepo.AppFiniteMTransport.realize_completion_fold
#print axioms LogicUnity.CrossRepo.AppFiniteMTransport.realize_M
