import LogicUnity.Lanes.AstraC4.ThreeComponentMixedDigits
import LogicUnity.Lanes.AstraC4.RegularFiniteTritSharing
import LogicUnity.Lanes.AstraC4.FinitePairSharedPadding

/-! The equal action of all three ternary pads on finite regular
pair difference words preserves anchored full affine coefficients
in both literal end-pair orders. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev F (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev D (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin
private abbrev mask (w : List Bool) : List MixedDigitFactor := (blockMask w).map Sum.inl
private theorem tritSym_digit (q : Fin 3) : IsDigit (tritSym q) := by
  fin_cases q <;> trivial
private abbrev tritDiff (q q' : Fin 3) : MixedDigitFactor :=
  Sum.inr (⟨tritSym q,tritSym_digit q⟩,⟨tritSym q',tritSym_digit q'⟩)

private theorem diff_lin (I : MatrixInterp 4) :
    D I=(leading I .t).mulVecLin-F I := LinearMap.ext fun y=>Matrix.sub_mulVec (leading I .t) (leading I .f) y

private theorem zero_singleton {I : MatrixInterp 4} {mid : Fin 1 ↪ Fin 4}
    {p : Sym} (zp : leading I p (mid 0) (mid 0)=0) : componentMinor I mid p=0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact zp

abbrev TritWordSharing (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4) : Prop :=
  let Q := fun a => (componentMinor I pair a).mulVecLin
  let F := Q .f
  let E := Q .t-F
  ∀ w, 1≤w.count true → ∀ a b : Fin 3,
    Q (tritSym a)*word F E w=Q (tritSym b)*word F E w ∧
    word F E w*Q (tritSym a)=word F E w*Q (tritSym b)

theorem qpn_finite_trit_pad_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (share : TritWordSharing I pair)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Fin 3) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I p *ᵥ leading I (tritSym q) *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l (leading I p *ᵥ leading I (tritSym q') *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  have H := three_component_mixed_product_zero I pair mid last ord
    ((tritDiff q q')::mask r) [Sum.inl A] (mask l)
    (fun y=>by
      have W := LinearMap.congr_fun (share r hr q q').1 y
      simp only [Module.End.mul_apply] at W
      change (((componentMinor I pair (tritSym q)).mulVecLin-
        (componentMinor I pair (tritSym q')).mulVecLin) *
        mixedDigitAction (fun a=>(componentMinor I pair a).mulVecLin) (mask r)) y=0
      rw [mixedDigitAction_original,blockMask_action,Module.End.mul_apply,LinearMap.sub_apply,W,sub_self])
    (fun y=>by simp [A,mixedDigitAction,zero_singleton zp])
    (fun y=>by
      rw [mixedDigitAction_original,blockMask_action]
      exact matching_singleton_word_zero I last matching y l hl) x
  have Z : word (F I) ((leading I .t).mulVecLin-F I) l
      (leading I p *ᵥ (((leading I (tritSym q)).mulVecLin-(leading I (tritSym q')).mulVecLin)
        (word (F I) ((leading I .t).mulVecLin-F I) r x)))=0 := by
    rw [show (mask l++[Sum.inl A])++tritDiff q q'::mask r=
      (mask l++[Sum.inl A,tritDiff q q'])++mask r by simp [List.append_assoc]] at H
    have E : ∀ (w : List Bool), mixedDigitAction (fun a=>(leading I a).mulVecLin) (mask w)=
        word (F I) ((leading I .t).mulVecLin-F I) w := by
      intro w
      rw [mixedDigitAction_original,blockMask_action]
    rw [mixedDigitAction_append,mixedDigitAction_append,E,E] at H
    simpa only [mixedDigitAction,Module.End.mul_apply,
      A,tritDiff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Sum.elim_inl,Sum.elim_inr,
      Option.elim_some,mul_one,Matrix.mulVecLin_apply] using H
  apply sub_eq_zero.mp
  simpa only [diff_lin,LinearMap.sub_apply,Matrix.mulVecLin_apply,
    show ∀ u v : V4, leading I p *ᵥ (u-v)=leading I p *ᵥ u-leading I p *ᵥ v from
      fun u v=>(leading I p).mulVecLin.map_sub u v,map_sub] using Z

theorem npq_finite_trit_pad_share (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair) (share : TritWordSharing I pair)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Fin 3) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I (tritSym q) *ᵥ leading I p *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l (leading I (tritSym q') *ᵥ leading I p *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  have H := three_component_mixed_product_zero I first mid pair ord
    (mask r) [Sum.inl A] (mask l++[tritDiff q q'])
    (fun y=>by
      rw [mixedDigitAction_original,blockMask_action]
      exact matching_singleton_word_zero I first matching y r hr)
    (fun y=>by simp [A,mixedDigitAction,zero_singleton zp])
    (fun y=>by
      have W := LinearMap.congr_fun (share l hl q q').2 y
      simp only [Module.End.mul_apply] at W
      simp only [mixedDigitAction,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one,tritDiff,Sum.elim_inr,Module.End.mul_apply]
      change mixedDigitAction (fun a=>(componentMinor I pair a).mulVecLin) (mask l)
        (((componentMinor I pair (tritSym q)).mulVecLin-(componentMinor I pair (tritSym q')).mulVecLin) y)=0
      rw [mixedDigitAction_original,blockMask_action,LinearMap.sub_apply,map_sub,W,sub_self]) x
  have Z : word (F I) ((leading I .t).mulVecLin-F I) l
      (((leading I (tritSym q)).mulVecLin-(leading I (tritSym q')).mulVecLin)
        (leading I p *ᵥ word (F I) ((leading I .t).mulVecLin-F I) r x))=0 := by
    have E : ∀ (w : List Bool), mixedDigitAction (fun a=>(leading I a).mulVecLin) (mask w)=
        word (F I) ((leading I .t).mulVecLin-F I) w := by
      intro w
      rw [mixedDigitAction_original,blockMask_action]
    rw [show ((mask l++[tritDiff q q'])++[Sum.inl A])++mask r=
      (mask l++[tritDiff q q',Sum.inl A])++mask r by simp [List.append_assoc],
      mixedDigitAction_append,mixedDigitAction_append,E,E] at H
    simpa only [mixedDigitAction,Module.End.mul_apply,
      A,tritDiff,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Sum.elim_inl,Sum.elim_inr,
      Option.elim_some,mul_one,Matrix.mulVecLin_apply] using H
  apply sub_eq_zero.mp
  simpa only [diff_lin,LinearMap.sub_apply,Matrix.mulVecLin_apply,map_sub] using Z

theorem qpn_finite_trit_pad_full_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (share : TritWordSharing I pair)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Fin 3) (l r : List Bool) (hl : 1≤l.count true) :
    (1≤r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [p,tritSym q] u l r-fullSplitCoefficient I [p,tritSym q] v l r=
      fullSplitCoefficient I [p,tritSym q'] u l r-fullSplitCoefficient I [p,tritSym q'] v l r) ∧
    (2≤r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [p,tritSym q] u l r=fullSplitCoefficient I [p,tritSym q'] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1≤r.count true) :
      word (F I) (D I) l ((I.eval [p,tritSym q]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l ((I.eval [p,tritSym q']).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←Matrix.mulVec_mulVec]
    exact qpn_finite_trit_pad_share I pair mid last ord share matching digit zp q q' l r hl hr x
  exact ⟨fun hr u v=>fullSplitCoefficient_gap_agrees_of_leading I [p,tritSym q] [p,tritSym q'] l r
      (fun x=>H r x hr) u v,
    fun hr u=>full_coefficient_agrees_of_leading I [p,tritSym q] [p,tritSym q'] l H r hr u⟩

theorem npq_finite_trit_pad_full_share (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (share : TritWordSharing I pair)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q q' : Fin 3) (l r : List Bool) (hl : 1≤l.count true) :
    (1≤r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [tritSym q,p] u l r-fullSplitCoefficient I [tritSym q,p] v l r=
      fullSplitCoefficient I [tritSym q',p] u l r-fullSplitCoefficient I [tritSym q',p] v l r) ∧
    (2≤r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [tritSym q,p] u l r=fullSplitCoefficient I [tritSym q',p] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1≤r.count true) :
      word (F I) (D I) l ((I.eval [tritSym q,p]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l ((I.eval [tritSym q',p]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←Matrix.mulVec_mulVec]
    exact npq_finite_trit_pad_share I first mid pair ord share matching digit zp q q' l r hl hr x
  exact ⟨fun hr u v=>fullSplitCoefficient_gap_agrees_of_leading I [tritSym q,p] [tritSym q',p] l r
      (fun x=>H r x hr) u v,
    fun hr u=>full_coefficient_agrees_of_leading I [tritSym q,p] [tritSym q',p] l H r hr u⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_trit_pad_share
#print axioms LogicUnity.Lanes.AstraC4.npq_finite_trit_pad_share
#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_trit_pad_full_share
#print axioms LogicUnity.Lanes.AstraC4.npq_finite_trit_pad_full_share
