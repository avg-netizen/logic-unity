import LogicUnity.Lanes.AstraC4.SingletonAffineModel
import LogicUnity.Lanes.AstraC4.SingletonLinkResidual

/-! With zero diagonal entries for all trits at both unequal states,
each ordered pair of middle trits clears the two interior levels.
Keep the pad label on every affine key: no equality of coefficients
between different middle words is used. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Matrix DifferenceSpace

abbrev SingletonTwoPadKey := List (Fin 3) × SingletonAffineKey

def singletonTwoPadFeatures (e : PadPoint) : List (SingletonTwoPadKey × ℕ) :=
  (singletonJointAffineTerms 3 4 [(1,1)] e).map
    (fun ⟨key,w⟩=>((e.trits,key),w))

def singletonTwoPadWord (e : PadPoint) : List Sym :=
  singletonAffineWord 3 (e.trits.map tritSym) e

private theorem singleton_two_pad_leading_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (z1 : ∀ c : Fin 3, leading I (tritSym c) (e 1) (e 1)=0)
    (z2 : ∀ c : Fin 3, leading I (tritSym c) (e 2) (e 2)=0)
    (p q : Fin 3) (x : V4) (l r : List Bool) (l1 : 1≤l.count true) (r1 : 1≤r.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((leading I (tritSym p)*leading I (tritSym q)) *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  let y := word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x
  have right : SupportedBefore e 3 y :=
    ordered_digit_word_enters ht r (lo:=3) (n:=1) (SupportedBefore.all e x)
      (fun i h _=>by
        have E : i=3 := Fin.ext (by have := i.isLt; omega)
        exact E ▸ hr) r1
  have digit (c : Fin 3) : IsDigit (tritSym c) := by fin_cases c <;> trivial
  have inner : SupportedBefore e 2 (leading I (tritSym q) *ᵥ y) :=
    SupportedBefore.mulVec_drop (ht _ (digit q)) (fun i hi=>by
      have E : i=2 := Fin.ext hi
      exact E ▸ z2 q) right
  have outer : SupportedBefore e 1 (leading I (tritSym p) *ᵥ (leading I (tritSym q) *ᵥ y)) :=
    SupportedBefore.mulVec_drop (ht _ (digit p)) (fun i hi=>by
      have E : i=1 := Fin.ext hi
      exact E ▸ z1 p) inner
  rw [←Matrix.mulVec_mulVec]
  apply SupportedBefore.eq_zero (e:=e)
  exact ordered_digit_word_enters ht l (lo:=0) (n:=1) outer
    (fun i _ hi=>by
      have E : i=0 := Fin.ext (by omega)
      exact E ▸ hl) l1

theorem singleton_two_pad_model (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (z1 : ∀ c : Fin 3, leading I (tritSym c) (e 1) (e 1)=0)
    (z2 : ∀ c : Fin 3, leading I (tritSym c) (e 2) (e 2)=0) :
    PadModelFor I 7 2 (fun _=>true) singletonTwoPadFeatures singletonTwoPadWord := by
  refine ⟨fun k=>singletonAffineCoeff I (k.1.map tritSym) k.2,fun a hp ht2 _=>?_⟩
  have trits : ∃ p q, a.trits=[p,q] := by
    cases he : a.trits with
    | nil=>simp [he] at ht2
    | cons p l=>cases l with
      | nil=>simp [he] at ht2
      | cons q r=>
        have empty : r=[] := by simpa [he] using ht2
        obtain rfl := empty
        exact ⟨p,q,rfl⟩
  obtain ⟨p,q,T⟩ := trits
  have eval := singleton_affine_eval_of_leading_splits I [tritSym p,tritSym q] 3 4 [(1,1)]
    (fun c d mem x l r cl cr=>by
      have eq : (c,d)=(1,1) := List.mem_singleton.mp mem
      injection eq with hc hd
      subst c
      subst d
      simpa only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
        singleton_two_pad_leading_zero I e ht hl hr z1 z2 p q x l r cl cr) a hp
  simpa only [singletonTwoPadWord,singletonTwoPadFeatures,valueOfTerms,List.map_map,Function.comp_def,
    T,List.map_cons,List.map_nil] using eval

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_two_pad_model
