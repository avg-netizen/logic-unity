import LogicUnity.Lanes.AstraC4.SingletonAffineWords
import LogicUnity.Lanes.AstraC4.SingletonFiltration

/-! Interleaved pads for NPNP. The anchored coefficients have a mixed
vanishing bound, but the offset need not have it: the right pad
can inject into its top unequal row through its affine column. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev H := Fin 5→ℝ
private abbrev head (x : H) : V4 := fun i=>x i.castSucc
private abbrev hF (I : MatrixInterp 4) := (I.mat .f).mulVecLin
private abbrev hE (I : MatrixInterp 4) := (I.mat .t-I.mat .f).mulVecLin
private abbrev lF (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev lE (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin

private theorem pad_on_leading (I : MatrixInterp 4) (s : Sym) (x : H)
    (last : x (Fin.last 4)=0) :
    (I.mat s *ᵥ x) (Fin.last 4)=0 ∧ head (I.mat s *ᵥ x)=leading I s *ᵥ head x := by
  constructor
  · simpa only [Matrix.mulVec,dotProduct,I.bottom_row,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using last
  · funext i
    change (I.mat s *ᵥ x) i.castSucc=_
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,last,mul_zero,add_zero]
    rfl

private theorem word_as_mat {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ)
    (w : List Bool) (v : Fin n→ℝ) :
    word F.mulVecLin E.mulVecLin w v=bitTerm F E w *ᵥ v := by
  induction w with
  | nil=>simp [DifferenceSpace.word,bitTerm]
  | cons b w ih=>
    cases b <;> simp [DifferenceSpace.word_cons,bitTerm,Module.End.mul_apply,ih,Matrix.mulVec_mulVec]

theorem singleton_alternating_leading_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (low : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (high : leading I .t (e 2) (e 2)=leading I .f (e 2) (e 2))
    {p q : Sym} (dp : IsDigit p) (dq : IsDigit q)
    (zp : leading I p (e 1) (e 1)=0) (zq : leading I q (e 3) (e 3)=0)
    (x : V4) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) :
    word (lF I) (lE I) l (leading I p *ᵥ word (lF I) (lE I) r (leading I q *ᵥ x))=0 := by
  have upper : SupportedBefore e 3 (leading I q *ᵥ x) :=
    (SupportedBefore.all e x).mulVec_drop (ht q dq) (fun i hi=>(show i=3 from Fin.ext hi) ▸ zq)
  have inside : SupportedBefore e 2 (word (lF I) (lE I) r (leading I q *ᵥ x)) :=
    ordered_digit_word_enters ht r (lo:=2) (n:=1) upper
      (fun i lo hi=>(show i=2 from Fin.ext (by omega)) ▸ high) hr
  have below : SupportedBefore e 1 (leading I p *ᵥ word (lF I) (lE I) r (leading I q *ᵥ x)) :=
    inside.mulVec_drop (ht p dp) (fun i hi=>(show i=1 from Fin.ext hi) ▸ zp)
  exact SupportedBefore.eq_zero (ordered_digit_word_enters ht l (lo:=0) (n:=1) below
    (fun i lo hi=>(show i=0 from Fin.ext (by omega)) ▸ low) hl)

/-- The original marked affine coefficients have a common empty-tail
anchor after the fixed right pad. No vanishing of the anchor is asserted. -/
theorem singleton_alternating_anchored_bound (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (low : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (high : leading I .t (e 2) (e 2)=leading I .f (e 2) (e 2))
    {p q : Sym} (dp : IsDigit p) (dq : IsDigit q)
    (zp : leading I p (e 1) (e 1)=0) (zq : leading I q (e 3) (e 3)=0)
    (u v : List Sym) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) :
    fullSplitCoefficient I [p] (.cons q u) l r=
      fullSplitCoefficient I [p] (.cons q v) l r := by
  let x : H := fun i=>I.eval u i (Fin.last 4)-I.eval v i (Fin.last 4)
  have hx : x (Fin.last 4)=0 := by
    change I.eval u (Fin.last 4) (Fin.last 4)-I.eval v (Fin.last 4) (Fin.last 4)=0
    rw [I.eval_bottom,I.eval_bottom]
    simp
  have qx := pad_on_leading I q x hx
  have rr := homogeneous_difference_on_leading I r (I.mat q *ᵥ x) qx.1
  have rrHead := rr.2
  change head (word (hF I) (hE I) r (I.mat q *ᵥ x))=
    word (lF I) (lE I) r (head (I.mat q *ᵥ x)) at rrHead
  have pp := pad_on_leading I p _ rr.1
  have ll := homogeneous_difference_on_leading I l _ pp.1
  have L := ll.2
  change head (word (hF I) (hE I) l (I.mat p *ᵥ word (hF I) (hE I) r (I.mat q *ᵥ x)))=
    word (lF I) (lE I) l (head (I.mat p *ᵥ word (hF I) (hE I) r (I.mat q *ᵥ x))) at L
  rw [pp.2,rrHead,qx.2,singleton_alternating_leading_zero I e ht low high dp dq zp zq _ l r hl hr] at L
  have vanish : word (hF I) (hE I) l (I.mat p *ᵥ word (hF I) (hE I) r (I.mat q *ᵥ x))=0 := by
    funext i
    refine Fin.lastCases ?_ (fun j=>congrFun L j) i
    exact ll.1
  have V := congrArg (fun y : H=>(I.mat .lmark *ᵥ y) 0) vanish
  rw [word_as_mat,word_as_mat] at V
  simp only [Matrix.mulVec_zero,Pi.zero_apply] at V
  let W := I.mat .lmark*bitTerm (I.mat .f) (I.mat .t-I.mat .f) l*I.mat p*
    bitTerm (I.mat .f) (I.mat .t-I.mat .f) r*I.mat q
  have V' : (W *ᵥ x) 0=0 := by simpa only [W,Matrix.mulVec_mulVec,Matrix.mul_assoc] using V
  apply sub_eq_zero.mp
  have read (tail : List Sym) : fullSplitCoefficient I [p] (q::tail) l r=
      (W*I.eval tail) 0 (Fin.last 4) := by
    simp [fullSplitCoefficient,W,MatrixInterp.eval,Matrix.mul_assoc]
  rw [read,read]
  simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,x,mul_sub,Finset.sum_sub_distrib] using V'

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_alternating_anchored_bound
