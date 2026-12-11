import LogicUnity.Lanes.AstraC4.SingletonAffineModel
import LogicUnity.Lanes.AstraC4.SingletonFiltration

/-! For an isolated unequal singleton, a suitable fixed trit plus an
adjacent varying trit can remove a matching layer by subtraction.
Only the anchored coefficients are shared. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private theorem ordered_pair_end_drop (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hi : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (x : V4) (r : List Bool) (hr : 1≤r.count true) :
    SupportedBefore e 3 (word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x) := by
  exact ordered_digit_word_enters ht r (lo:=3) (n:=1) (SupportedBefore.all e x)
    (fun i _ _=>by
      have E : i=3 := Fin.ext (by have := i.isLt; omega)
      exact E ▸ hi) hr

private theorem ordered_pair_front_drop (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (lo : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (x : V4) (hx : SupportedBefore e 1 x) (l : List Bool) (hl : 1≤l.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l x=0 := by
  apply SupportedBefore.eq_zero (e:=e)
  exact ordered_digit_word_enters ht l (lo:=0) (n:=1) hx
    (fun i _ hi=>by
      have E : i=0 := Fin.ext (by omega)
      exact E ▸ lo) hl

/-- NPNN: the restricted difference of the second pad letters clears the
upper matching neighbor, then the fixed first letter clears the unequal one. -/
theorem npnn_leading_pad_sharing (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (lo : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hi : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    {p q z : Sym} (dp : IsDigit p) (dq : IsDigit q) (dz : IsDigit z)
    (zp : leading I p (e 1) (e 1)=0)
    (same : leading I q (e 2) (e 2)=leading I z (e 2) (e 2))
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true)
    (x : V4) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      (leading I p *ᵥ leading I q *ᵥ word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      (leading I p *ᵥ leading I z *ᵥ word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x) := by
  let F := (leading I .f).mulVecLin
  let E := (leading I .t-leading I .f).mulVecLin
  let y := word F E r x
  have right : SupportedBefore e 3 y := ordered_pair_end_drop I e ht hi x r hr
  let D := leading I q-leading I z
  have upper (i j : Fin 4) (h : j < i) : D (e i) (e j)=0 := by
    simp [D,Matrix.sub_apply,ht q dq i j h,ht z dz i j h]
  have mid : SupportedBefore e 2 (D *ᵥ y) := right.mulVec_drop upper (fun i h=>by
    have eq : i=2 := Fin.ext h
    rw [eq]
    simp [D,Matrix.sub_apply,same])
  have fin : SupportedBefore e 1 (leading I p *ᵥ (D *ᵥ y)) := mid.mulVec_drop (ht p dp)
    (fun i h=>(show i=1 from Fin.ext h) ▸ zp)
  have W := ordered_pair_front_drop I e ht lo _ fin l hl
  apply sub_eq_zero.mp
  have lin (a : Sym) (u v : V4) :
      leading I a *ᵥ (u-v)=leading I a *ᵥ u-leading I a *ᵥ v :=
    (leading I a).mulVecLin.map_sub u v
  simpa only [F,E,D,y,Matrix.sub_mulVec,lin,map_sub] using W

/-- NPNN: the restricted difference of the second pad letters clears the
upper matching neighbor, then the fixed first letter clears the unequal one. -/
theorem npnn_anchored_pad_sharing (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (lo : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hi : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    {p q z : Sym} (dp : IsDigit p) (dq : IsDigit q) (dz : IsDigit z)
    (zp : leading I p (e 1) (e 1)=0)
    (same : leading I q (e 2) (e 2)=leading I z (e 2) (e 2))
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true)
    (u v : List Sym) :
    fullSplitCoefficient I [p,q] u l r - fullSplitCoefficient I [p,q] v l r =
      fullSplitCoefficient I [p,z] u l r - fullSplitCoefficient I [p,z] v l r := by
  apply fullSplitCoefficient_gap_agrees_of_leading I [p,q] [p,z] l r _ u v
  intro x
  let F := (leading I .f).mulVecLin
  let E := (leading I .t-leading I .f).mulVecLin
  let y := word F E r x
  change word F E l ((I.eval [p,q]).submatrix Fin.castSucc Fin.castSucc *ᵥ y)=
    word F E l ((I.eval [p,z]).submatrix Fin.castSucc Fin.castSucc *ᵥ y)
  simpa only [F,E,y,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ←Matrix.mulVec_mulVec] using npnn_leading_pad_sharing I e ht lo hi dp dq dz zp same l r hl hr x

/-- NNPN: the fixed second pad letter clears the unequal singleton,
then subtraction of the first letters clears its matching neighbor. -/
theorem nnpn_leading_pad_sharing (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (lo : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hi : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    {p q z : Sym} (dp : IsDigit p) (dq : IsDigit q) (dz : IsDigit z)
    (zp : leading I p (e 2) (e 2)=0)
    (same : leading I q (e 1) (e 1)=leading I z (e 1) (e 1))
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true)
    (x : V4) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      (leading I q *ᵥ leading I p *ᵥ word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      (leading I z *ᵥ leading I p *ᵥ word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x) := by
  let F := (leading I .f).mulVecLin
  let E := (leading I .t-leading I .f).mulVecLin
  let y := word F E r x
  have right : SupportedBefore e 3 y := ordered_pair_end_drop I e ht hi x r hr
  have mid : SupportedBefore e 2 (leading I p *ᵥ y) := right.mulVec_drop (ht p dp)
    (fun i h=>(show i=2 from Fin.ext h) ▸ zp)
  let D := leading I q-leading I z
  have upper (i j : Fin 4) (h : j < i) : D (e i) (e j)=0 := by
    simp [D,Matrix.sub_apply,ht q dq i j h,ht z dz i j h]
  have fin : SupportedBefore e 1 (D *ᵥ (leading I p *ᵥ y)) := mid.mulVec_drop upper (fun i h=>by
    have eq : i=1 := Fin.ext h
    rw [eq]
    simp [D,Matrix.sub_apply,same])
  have W := ordered_pair_front_drop I e ht lo _ fin l hl
  apply sub_eq_zero.mp
  simpa only [F,E,D,y,Matrix.sub_mulVec,map_sub] using W

/-- NNPN: the fixed second pad letter clears the unequal singleton,
then subtraction of the first letters clears its matching neighbor. -/
theorem nnpn_anchored_pad_sharing (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (lo : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hi : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    {p q z : Sym} (dp : IsDigit p) (dq : IsDigit q) (dz : IsDigit z)
    (zp : leading I p (e 2) (e 2)=0)
    (same : leading I q (e 1) (e 1)=leading I z (e 1) (e 1))
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true)
    (u v : List Sym) :
    fullSplitCoefficient I [q,p] u l r - fullSplitCoefficient I [q,p] v l r =
      fullSplitCoefficient I [z,p] u l r - fullSplitCoefficient I [z,p] v l r := by
  apply fullSplitCoefficient_gap_agrees_of_leading I [q,p] [z,p] l r _ u v
  intro x
  let F := (leading I .f).mulVecLin
  let E := (leading I .t-leading I .f).mulVecLin
  let y := word F E r x
  change word F E l ((I.eval [q,p]).submatrix Fin.castSucc Fin.castSucc *ᵥ y)=
    word F E l ((I.eval [z,p]).submatrix Fin.castSucc Fin.castSucc *ᵥ y)
  simpa only [F,E,y,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ←Matrix.mulVec_mulVec] using nnpn_leading_pad_sharing I e ht lo hi dp dq dz zp same l r hl hr x

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.npnn_anchored_pad_sharing
#print axioms LogicUnity.Lanes.AstraC4.nnpn_anchored_pad_sharing
