import LogicUnity.Lanes.AstraC4.ThreeComponentMixedDigits
import LogicUnity.Lanes.AstraC4.RegularFiniteTritSharing
import LogicUnity.Lanes.AstraC4.FinitePairSharedPadding

/-! The equal action of chosen digits on finite
pair difference words preserves anchored full affine coefficients
in both literal end-pair orders. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev F (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev D (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin
private abbrev mask (w : List Bool) : List MixedDigitFactor := (blockMask w).map Sum.inl
private abbrev digitDiff (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q') : MixedDigitFactor :=
  Sum.inr (⟨q,hq⟩,⟨q',hq'⟩)

private theorem diff_lin (I : MatrixInterp 4) :
    D I=(leading I .t).mulVecLin-F I := LinearMap.ext fun y=>Matrix.sub_mulVec (leading I .t) (leading I .f) y

private theorem zero_singleton {I : MatrixInterp 4} {mid : Fin 1 ↪ Fin 4}
    {p : Sym} (zp : leading I p (mid 0) (mid 0)=0) : componentMinor I mid p=0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact zp

abbrev DigitWordSharing (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) (q q' : Sym) : Prop :=
  let Q := fun a => (componentMinor I pair a).mulVecLin
  let F := Q .f
  let E := Q .t-F
  ∀ w, 1≤w.count true →
    Q q*word F E w=Q q'*word F E w ∧
    word F E w*Q q=word F E w*Q q'

theorem nonpersistent_actual_pair_binary_sharing (I : MatrixInterp 4)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    DigitWordSharing I pair .f .t := by
  intro w h
  let Q := fun a => (componentMinor I pair a).mulVecLin
  let F := Q .f
  let E := Q .t-F
  change Q .f*word F E w=Q .t*word F E w ∧ word F E w*Q .f=word F E w*Q .t
  have L := two_state_minor_word_zero_of_nonpersistent I o pair actual finite (true::w) (by simp only [List.count_cons_self]; omega)
  have R := two_state_minor_word_zero_of_nonpersistent I o pair actual finite (w++[true]) (by simp only [List.count_append,List.count_cons_self,List.count_nil]; omega)
  change word F E (true::w)=0 at L
  change word F E (w++[true])=0 at R
  rw [word_cons,if_pos rfl] at L
  rw [word_append,word_cons,if_pos rfl,word_nil,mul_one] at R
  change (Q .t-Q .f)*word F E w=0 at L
  change word F E w*(Q .t-Q .f)=0 at R
  have left : Q .t*word F E w=Q .f*word F E w := sub_eq_zero.mp (by simpa only [sub_mul] using L)
  have right : word F E w*Q .t=word F E w*Q .f := sub_eq_zero.mp (by simpa only [mul_sub] using R)
  exact ⟨left.symm,right.symm⟩

theorem qpn_finite_digit_pad_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q')
    (share : DigitWordSharing I pair q q') (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I p *ᵥ leading I q *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l (leading I p *ᵥ leading I q' *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  have H := three_component_mixed_product_zero I pair mid last ord
    ((digitDiff q q' hq hq')::mask r) [Sum.inl A] (mask l)
    (fun y=>by
      have W := LinearMap.congr_fun (share r hr).1 y
      simp only [Module.End.mul_apply] at W
      change (((componentMinor I pair q).mulVecLin-
        (componentMinor I pair q').mulVecLin) *
        mixedDigitAction (fun a=>(componentMinor I pair a).mulVecLin) (mask r)) y=0
      rw [mixedDigitAction_original,blockMask_action,Module.End.mul_apply,LinearMap.sub_apply,W,sub_self])
    (fun y=>by simp [A,mixedDigitAction,zero_singleton zp])
    (fun y=>by
      rw [mixedDigitAction_original,blockMask_action]
      exact matching_singleton_word_zero I last matching y l hl) x
  have Z : word (F I) ((leading I .t).mulVecLin-F I) l
      (leading I p *ᵥ (((leading I q).mulVecLin-(leading I q').mulVecLin)
        (word (F I) ((leading I .t).mulVecLin-F I) r x)))=0 := by
    rw [show (mask l++[Sum.inl A])++digitDiff q q' hq hq'::mask r=
      (mask l++[Sum.inl A,digitDiff q q' hq hq'])++mask r by simp [List.append_assoc]] at H
    have E : ∀ (w : List Bool), mixedDigitAction (fun a=>(leading I a).mulVecLin) (mask w)=
        word (F I) ((leading I .t).mulVecLin-F I) w := by
      intro w
      rw [mixedDigitAction_original,blockMask_action]
    rw [mixedDigitAction_append,mixedDigitAction_append,E,E] at H
    simpa only [mixedDigitAction,Module.End.mul_apply,
      A,digitDiff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Sum.elim_inl,Sum.elim_inr,
      Option.elim_some,mul_one,Matrix.mulVecLin_apply] using H
  apply sub_eq_zero.mp
  simpa only [diff_lin,LinearMap.sub_apply,Matrix.mulVecLin_apply,
    show ∀ u v : V4, leading I p *ᵥ (u-v)=leading I p *ᵥ u-leading I p *ᵥ v from
      fun u v=>(leading I p).mulVecLin.map_sub u v,map_sub] using Z

theorem npq_finite_digit_pad_share (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q')
    (share : DigitWordSharing I pair q q') (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I q *ᵥ leading I p *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l (leading I q' *ᵥ leading I p *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  have H := three_component_mixed_product_zero I first mid pair ord
    (mask r) [Sum.inl A] (mask l++[digitDiff q q' hq hq'])
    (fun y=>by
      rw [mixedDigitAction_original,blockMask_action]
      exact matching_singleton_word_zero I first matching y r hr)
    (fun y=>by simp [A,mixedDigitAction,zero_singleton zp])
    (fun y=>by
      have W := LinearMap.congr_fun (share l hl).2 y
      simp only [Module.End.mul_apply] at W
      simp only [mixedDigitAction,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one,digitDiff,Sum.elim_inr,Module.End.mul_apply]
      change mixedDigitAction (fun a=>(componentMinor I pair a).mulVecLin) (mask l)
        (((componentMinor I pair q).mulVecLin-(componentMinor I pair q').mulVecLin) y)=0
      rw [mixedDigitAction_original,blockMask_action,LinearMap.sub_apply,map_sub,W,sub_self]) x
  have Z : word (F I) ((leading I .t).mulVecLin-F I) l
      (((leading I q).mulVecLin-(leading I q').mulVecLin)
        (leading I p *ᵥ word (F I) ((leading I .t).mulVecLin-F I) r x))=0 := by
    have E : ∀ (w : List Bool), mixedDigitAction (fun a=>(leading I a).mulVecLin) (mask w)=
        word (F I) ((leading I .t).mulVecLin-F I) w := by
      intro w
      rw [mixedDigitAction_original,blockMask_action]
    rw [show ((mask l++[digitDiff q q' hq hq'])++[Sum.inl A])++mask r=
      (mask l++[digitDiff q q' hq hq',Sum.inl A])++mask r by simp [List.append_assoc],
      mixedDigitAction_append,mixedDigitAction_append,E,E] at H
    simpa only [mixedDigitAction,Module.End.mul_apply,
      A,digitDiff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Sum.elim_inl,Sum.elim_inr,
      Option.elim_some,mul_one,Matrix.mulVecLin_apply] using H
  apply sub_eq_zero.mp
  simpa only [diff_lin,LinearMap.sub_apply,Matrix.mulVecLin_apply,map_sub] using Z

theorem qpn_finite_digit_pad_full_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
   
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q')
    (share : DigitWordSharing I pair q q') (l r : List Bool) (hl : 1≤l.count true) :
    (1≤r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [p,q] u l r-fullSplitCoefficient I [p,q] v l r=
      fullSplitCoefficient I [p,q'] u l r-fullSplitCoefficient I [p,q'] v l r) ∧
    (2≤r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [p,q] u l r=fullSplitCoefficient I [p,q'] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1≤r.count true) :
      word (F I) (D I) l ((I.eval [p,q]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l ((I.eval [p,q']).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←Matrix.mulVec_mulVec]
    exact qpn_finite_digit_pad_share I pair mid last ord matching digit zp q q' hq hq' share l r hl hr x
  exact ⟨fun hr u v=>fullSplitCoefficient_gap_agrees_of_leading I [p,q] [p,q'] l r
      (fun x=>H r x hr) u v,
    fun hr u=>full_coefficient_agrees_of_leading I [p,q] [p,q'] l H r hr u⟩

theorem npq_finite_digit_pad_full_share (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
   
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Sym) (hq : IsDigit q) (hq' : IsDigit q')
    (share : DigitWordSharing I pair q q') (l r : List Bool) (hl : 1≤l.count true) :
    (1≤r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [q,p] u l r-fullSplitCoefficient I [q,p] v l r=
      fullSplitCoefficient I [q',p] u l r-fullSplitCoefficient I [q',p] v l r) ∧
    (2≤r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [q,p] u l r=fullSplitCoefficient I [q',p] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1≤r.count true) :
      word (F I) (D I) l ((I.eval [q,p]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l ((I.eval [q',p]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←Matrix.mulVec_mulVec]
    exact npq_finite_digit_pad_share I first mid pair ord matching digit zp q q' hq hq' share l r hl hr x
  exact ⟨fun hr u v=>fullSplitCoefficient_gap_agrees_of_leading I [q,p] [q',p] l r
      (fun x=>H r x hr) u v,
    fun hr u=>full_coefficient_agrees_of_leading I [q,p] [q',p] l H r hr u⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.nonpersistent_actual_pair_binary_sharing
#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_digit_pad_full_share
#print axioms LogicUnity.Lanes.AstraC4.npq_finite_digit_pad_full_share
