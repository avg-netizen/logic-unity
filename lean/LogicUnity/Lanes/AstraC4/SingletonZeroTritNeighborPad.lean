import LogicUnity.Lanes.AstraC4.SingletonZeroNeighborPad
import LogicUnity.Lanes.AstraC4.MatchingPositiveTritDiagonal

/-! An alternative adjacent pad: all three matching-neighbor trit
diagonals vanish, while its binary diagonal need not vanish. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Matrix DifferenceSpace

def ZeroNeighborSide.tritPad (side : ZeroNeighborSide) (a : PadZeroProfile) (p q : Fin 3) : List Sym :=
  match side with
  | .npnn=>[a.letter p,PadZeroProfile.regular.letter q]
  | .nnpn=>[PadZeroProfile.regular.letter p,a.letter q]

def zeroTritNeighborWordAt (side shape : ZeroNeighborSide) (a : PadZeroProfile) (e : PadPoint) : List Sym :=
  singletonAffineWord shape.leftBits (side.tritPad a (e.trits.getD 0 0) (e.trits.getD 1 0)) e

def zeroTritNeighborWord (side : ZeroNeighborSide) (a : PadZeroProfile) (e : PadPoint) : List Sym :=
  zeroTritNeighborWordAt side side a e

theorem matching_nonzero_binary_trits_vanish (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    (matching : leading I .t (e i) (e i)=leading I .f (e i) (e i))
    (nonzero : leading I .f (e i) (e i)≠0)
    (zero : leading I .d1 (e i) (e i)=0) :
    ∀ j, leading I (PadZeroProfile.regular.letter j) (e i) (e i)=0 := by
  obtain ⟨p,r⟩ := matching_nonzero_binary_trits_same I e ht hw i matching nonzero
  intro j
  fin_cases j <;> first | exact p.trans zero | exact zero | exact r.trans zero

theorem zero_trit_neighbor_pad_model_at (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (side shape : ZeroNeighborSide) (a : PadZeroProfile)
    (zP : ∀ i, leading I (a.letter i) (e (if side=.npnn then 1 else 2))
        (e (if side=.npnn then 1 else 2))=0)
    (zTrit : ∀ i, leading I (PadZeroProfile.regular.letter i) (e (if side=.npnn then 2 else 1))
        (e (if side=.npnn then 2 else 1))=0) :
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures shape) (zeroTritNeighborWordAt side shape a) := by
  refine ⟨fun k=>singletonAffineCoeff I (side.tritPad a (k.1.getD 0 0) (k.1.getD 1 0)) k.2,?_⟩
  intro x hx _ _
  let i := x.trits.getD 0 0
  let j := x.trits.getD 1 0
  have bits : x.prefixBits.length=shape.leftBits+shape.rightBits := by cases shape <;> exact hx
  have eval := singleton_affine_eval_of_leading_splits I (side.tritPad a i j)
    shape.leftBits shape.rightBits [(1,1)]
    (fun c d mem v l r cl cr=>by
      have eq : (c,d)=(1,1) := List.mem_singleton.mp mem
      injection eq with hc hd
      subst c
      subst d
      cases side with
      | npnn=>
        simp only [ZeroNeighborSide.tritPad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          mul_one]
        exact zero_neighbor_leading_zero I e ht hl hr (a.letter_digit i) (PadZeroProfile.regular.letter_digit j)
          (zP i) (zTrit j) v l r cl cr
      | nnpn=>
        simp only [ZeroNeighborSide.tritPad,leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
          mul_one]
        exact zero_neighbor_leading_zero I e ht hl hr (PadZeroProfile.regular.letter_digit i) (a.letter_digit j)
          (zTrit i) (zP j) v l r cl cr) x bits
  simpa only [zeroNeighborFeatures,zeroTritNeighborWordAt,valueOfTerms,List.map_map,Function.comp_def,i,j] using eval

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.zero_trit_neighbor_pad_model_at
