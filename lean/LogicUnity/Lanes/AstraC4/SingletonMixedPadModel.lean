import LogicUnity.Lanes.AstraC4.SingletonAffineModel
import LogicUnity.Lanes.AstraC4.SingletonLinkResidual

/-! Each two-letter pad uses a trit on the left and an appropriate
vanishing letter on the right. The right letter need not be a trit.
The pad code labels its own affine coefficients, with no sharing
between different middle words. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Matrix DifferenceSpace

abbrev SingletonMixedPadKey := List (Fin 3) × SingletonAffineKey

/-- Branch false is the vanishing upper f; true is the vanishing upper t. -/
def mixedPadRight (tZero : Bool) (q : Fin 3) : Sym :=
  if tZero then (if q=0 then .d1 else if q=1 then .d2 else .t)
  else (if q=0 then .d0 else if q=1 then .d1 else .f)

def mixedPadSymbols (tZero : Bool) : List (Fin 3)→List Sym
  | [p,q] => [tritSym p,mixedPadRight tZero q]
  | _ => []

def singletonMixedPadFeatures (e : PadPoint) : List (SingletonMixedPadKey × ℕ) :=
  (singletonJointAffineTerms 2 3 [(1,1)] e).map
    (fun ⟨key,w⟩=>((e.trits,key),w))

def singletonMixedPadWord (tZero : Bool) (e : PadPoint) : List Sym :=
  singletonAffineWord 2 (mixedPadSymbols tZero e.trits) e

private theorem mixedPadRight_digit (tZero : Bool) (q : Fin 3) : IsDigit (mixedPadRight tZero q) := by
  cases tZero <;> fin_cases q <;> simp [mixedPadRight,IsDigit]

private theorem singleton_mixed_pad_leading_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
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

theorem singleton_mixed_pad_model (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (z1 : ∀ c : Fin 3, leading I (tritSym c) (e 1) (e 1)=0)
    (tZero : Bool) (z2 : ∀ c : Fin 3, leading I (mixedPadRight tZero c) (e 2) (e 2)=0) :
    PadModelFor I 5 2 (fun _=>true) singletonMixedPadFeatures (singletonMixedPadWord tZero) := by
  refine ⟨fun k=>singletonAffineCoeff I (mixedPadSymbols tZero k.1) k.2,fun a hp ht2 _=>?_⟩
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
  have digit : IsDigit (tritSym p) := by fin_cases p <;> trivial
  have eval := singleton_affine_eval_of_leading_splits I [tritSym p,mixedPadRight tZero q] 2 3 [(1,1)]
    (fun c d mem x l r cl cr=>by
      have eq : (c,d)=(1,1) := List.mem_singleton.mp mem
      injection eq with hc hd
      subst c
      subst d
      simpa only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
        singleton_mixed_pad_leading_zero I e ht hl hr digit (mixedPadRight_digit tZero q)
          (z1 p) (z2 q) x l r cl cr) a hp
  simpa only [singletonMixedPadWord,singletonMixedPadFeatures,valueOfTerms,List.map_map,Function.comp_def,
    T,mixedPadSymbols,List.map_cons,List.map_nil] using eval

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_mixed_pad_model
