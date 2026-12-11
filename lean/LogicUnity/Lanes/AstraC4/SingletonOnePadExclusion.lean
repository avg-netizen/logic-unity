import LogicUnity.Lanes.AstraC4.SingletonFiltration
import LogicUnity.Lanes.AstraC4.SingletonOnePadCertificate

/-! In an ordered matching/unequal/unequal/matching singleton layout,
one middle trit suffices if the two unequal coordinates have no direct
middle-trit link. The exact affine route balance excludes that case. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Matrix DifferenceSpace

private theorem leading_singleton_one_pad_zero (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (hl : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (hr : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (z1 : leading I .d1 (e 1) (e 1)=0)
    (z2 : leading I .d1 (e 2) (e 2)=0)
    (z12 : leading I .d1 (e 1) (e 2)=0)
    (x : V4) (l r : List Bool) (l1 : 1≤l.count true) (r1 : 1≤r.count true) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      (leading I .d1 *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  let y := word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x
  have hR : SupportedBefore e 3 y :=
    ordered_digit_word_enters ht r (lo:=3) (n:=1) (SupportedBefore.all e x)
      (fun i h _=>by
        have eq : i=3 := Fin.ext (by have := i.isLt; omega)
        exact eq ▸ hr) r1
  have hPad : SupportedBefore e 1 (leading I .d1 *ᵥ y) := by
    intro i hi
    change ∑ j, leading I .d1 (e i) j * y j=0
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨j,rfl⟩ := e.surjective j
    by_cases upper : 3≤j.val
    · rw [hR j upper,mul_zero]
    by_cases lower : j < i
    · rw [ht .d1 trivial i j lower,zero_mul]
    have h : leading I .d1 (e i) (e j)=0 := by
      fin_cases i <;> fin_cases j <;> first
        | exact z1
        | exact z2
        | exact z12
        | exfalso; revert hi upper lower; decide
    rw [h,zero_mul]
  apply SupportedBefore.eq_zero (e:=e)
  exact ordered_digit_word_enters ht l (lo:=0) (n:=1) hPad
    (fun i _ hi=>by
      have eq : i=0 := Fin.ext (by omega)
      exact eq ▸ hl) l1

theorem no_strict_of_singletons_one_pad_unlinked (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    (unlinked : leading I .d1 (e 1) (e 2)=0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_singleton_one_pad_model I hw h00
  apply singleton_affine_model_of_leading_splits I [.d1] 3 3 [(1,1)]
  intro a b hab x l r l1 r1
  have ab : (a,b)=(1,1) := List.mem_singleton.mp hab
  injection ab with a1 b1
  subst a
  subst b
  simpa only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using leading_singleton_one_pad_zero I e ht first last
      (ordered_unequal_diagonal_trits ht hw 1 one).1
      (ordered_unequal_diagonal_trits ht hw 2 two).1 unlinked x l r l1 r1

/-- If an NPPN all-singleton candidate is strict, the direct ternary-one
entry between its two unequal coordinates must be positive. -/
theorem strict_singletons_middle_trit_link (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    {r : Rule} (hs : I.StrictlyOrients r) : 0 < leading I .d1 (e 1) (e 2) := by
  by_contra! neg
  have z := le_antisymm neg (I.nonneg .d1 (e 1).castSucc (e 2).castSucc)
  exact no_strict_of_singletons_one_pad_unlinked I e ht hw h00 first last one two z r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_singletons_middle_trit_link
