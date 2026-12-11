import LogicUnity.Lanes.AstraC4.SingletonPadProfile

/-! A matching singleton whose common binary diagonal is zero can
be cleared by a literal binary pad. The neighboring unequal singleton
uses its own vanishing-letter triple. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Matrix DifferenceSpace

inductive ZeroNeighborSide where | npnn | nnpn
  deriving DecidableEq

def ZeroNeighborSide.leftBits : ZeroNeighborSide→ℕ
  | .npnn=>2
  | .nnpn=>3

def ZeroNeighborSide.rightBits : ZeroNeighborSide→ℕ
  | .npnn=>3
  | .nnpn=>2

private def zeroBinary (i : Fin 3) : Sym := if i=0 then .f else .t

private theorem zero_binary_digit (i : Fin 3) : IsDigit (zeroBinary i) := by
  unfold zeroBinary
  split <;> trivial

def ZeroNeighborSide.pad (side : ZeroNeighborSide) (a : PadZeroProfile) (p q : Fin 3) : List Sym :=
  match side with
  | .npnn=>[a.letter p,zeroBinary q]
  | .nnpn=>[zeroBinary p,a.letter q]

abbrev ZeroNeighborKey := List (Fin 3) × SingletonAffineKey

def zeroNeighborFeatures (side : ZeroNeighborSide) (e : PadPoint) : List (ZeroNeighborKey × ℕ) :=
  (singletonJointAffineTerms side.leftBits side.rightBits [(1,1)] e).map
    (fun ⟨key,w⟩=>((e.trits,key),w))

def zeroNeighborWord (side : ZeroNeighborSide) (a : PadZeroProfile) (e : PadPoint) : List Sym :=
  singletonAffineWord side.leftBits (side.pad a (e.trits.getD 0 0) (e.trits.getD 1 0)) e

private theorem zero_neighbor_leading_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    {p q : Sym} (dp : IsDigit p) (dq : IsDigit q)
    (z1 : leading I p (e 1) (e 1)=0)
    (z2 : leading I q (e 2) (e 2)=0)
    (x : V4) (l r : List Bool) (l1 : 1≤l.count true) (r1 : 1≤r.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((leading I p*leading I q) *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  let y := word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x
  have right : SupportedBefore e 3 y :=
    ordered_digit_word_enters ht r (lo:=3) (n:=1) (SupportedBefore.all e x)
      (fun i h _=>by
        have E : i=3 := Fin.ext (by have := i.isLt; omega)
        exact E ▸ hr) r1
  have inner : SupportedBefore e 2 (leading I q *ᵥ y) :=
    SupportedBefore.mulVec_drop (ht _ dq) (fun i hi=>by
      have E : i=2 := Fin.ext hi
      exact E ▸ z2) right
  have outer : SupportedBefore e 1 (leading I p *ᵥ (leading I q *ᵥ y)) :=
    SupportedBefore.mulVec_drop (ht _ dp) (fun i hi=>by
      have E : i=1 := Fin.ext hi
      exact E ▸ z1) inner
  rw [←Matrix.mulVec_mulVec]
  apply SupportedBefore.eq_zero (e:=e)
  exact ordered_digit_word_enters ht l (lo:=0) (n:=1) outer
    (fun i _ hi=>by
      have E : i=0 := Fin.ext (by omega)
      exact E ▸ hl) l1

theorem zero_neighbor_pad_model (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (side : ZeroNeighborSide) (a : PadZeroProfile)
    (zP : ∀ i, leading I (a.letter i) (e (if side=.npnn then 1 else 2))
        (e (if side=.npnn then 1 else 2))=0)
    (zF : leading I .f (e (if side=.npnn then 2 else 1))
        (e (if side=.npnn then 2 else 1))=0)
    (zT : leading I .t (e (if side=.npnn then 2 else 1))
        (e (if side=.npnn then 2 else 1))=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures side) (zeroNeighborWord side a) := by
  refine ⟨fun k=>singletonAffineCoeff I (side.pad a (k.1.getD 0 0) (k.1.getD 1 0)) k.2,?_⟩
  intro x hx _ _
  let i := x.trits.getD 0 0
  let j := x.trits.getD 1 0
  have bits : x.prefixBits.length=side.leftBits+side.rightBits := by cases side <;> exact hx
  have Z (r : Fin 3) : leading I (zeroBinary r) (e (if side=.npnn then 2 else 1))
      (e (if side=.npnn then 2 else 1))=0 := by
    unfold zeroBinary
    split
    · exact zF
    · exact zT
  have eval := singleton_affine_eval_of_leading_splits I (side.pad a i j)
    side.leftBits side.rightBits [(1,1)]
    (fun c d mem v l r cl cr=>by
      have eq : (c,d)=(1,1) := List.mem_singleton.mp mem
      injection eq with hc hd
      subst c
      subst d
      cases side with
      | npnn=>
        simp only [ZeroNeighborSide.pad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          mul_one]
        exact zero_neighbor_leading_zero I e ht hl hr (a.letter_digit i) (zero_binary_digit j)
          (zP i) (Z j) v l r cl cr
      | nnpn=>
        simp only [ZeroNeighborSide.pad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          mul_one]
        exact zero_neighbor_leading_zero I e ht hl hr (zero_binary_digit i) (a.letter_digit j)
          (Z i) (zP j) v l r cl cr) x bits
  simpa only [zeroNeighborFeatures,zeroNeighborWord,valueOfTerms,List.map_map,Function.comp_def,i,j] using eval

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.zero_neighbor_pad_model
