import LogicUnity.Lanes.AstraC4.SingletonAlternatingPadModel

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem profile_diag_product {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) (i : Fin 4) :
    (leading I a * leading I b) (e i) (e i) =
      leading I a (e i) (e i) * leading I b (e i) (e i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases lt_trichotomy j i with h | rfl | h
    · rw [ht a ha _ _ h, zero_mul]
    · exact (hj rfl).elim
    · rw [ht b hb _ _ h, mul_zero]
  · simp

private theorem profile_diag_equality {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    {a b c d : Sym} (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d)
    {r : Rule} (dr : DigitRule r) (lhs : r.lhs = [a,b]) (rhs : r.rhs = [c,d]) :
    leading I a (e i) (e i) * leading I b (e i) (e i) =
      leading I c (e i) (e i) * leading I d (e i) (e i) := by
  have p := digit_eq_diagonal I hw dr (e i).castSucc
  rw [lhs, rhs] at p
  have side (u v : Sym) :
      (leading I u * leading I v) (e i) (e i) = I.eval [u,v] (e i).castSucc (e i).castSucc := by
    have h := congrFun (congrFun (leading_eval I [u,v]) (e i)) (e i)
    simpa [Matrix.submatrix_apply] using h.symm
  rw [← profile_diag_product ht ha hb, ← profile_diag_product ht hc hd, side, side]
  exact p

theorem PadZeroProfile.of_unequal (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    (ne : leading I .t (e i) (e i)≠leading I .f (e i) (e i)) :
    ∃ a : PadZeroProfile, ∀ j, leading I (a.letter j) (e i) (e i)=0 := by
  have H := ordered_unequal_diagonal_trits ht hw i ne
  have d1 : leading I .d1 (e i) (e i)=0 := H.1
  by_cases f : leading I .f (e i) (e i)=0
  · have t : leading I .t (e i) (e i)≠0 := by simpa only [f] using ne
    have Eq := profile_diag_equality ht hw i (r:=.t0) (a:=.t) (b:=.d0) (c:=.d1) (d:=.t)
      trivial trivial trivial trivial trivial rfl rfl
    rw [d1,zero_mul] at Eq
    have d0 := (mul_eq_zero.mp Eq).resolve_left t
    refine ⟨.fZero,fun j=>?_⟩
    fin_cases j <;> first | exact d0 | exact d1 | exact f
  by_cases t : leading I .t (e i) (e i)=0
  · have Eq := profile_diag_equality ht hw i (r:=.f2) (a:=.f) (b:=.d2) (c:=.d1) (d:=.f)
      trivial trivial trivial trivial trivial rfl rfl
    rw [d1,zero_mul] at Eq
    have d2 := (mul_eq_zero.mp Eq).resolve_left f
    refine ⟨.tZero,fun j=>?_⟩
    fin_cases j <;> first | exact d1 | exact d2 | exact t
  · exact ⟨.regular,H.2 f t⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.PadZeroProfile.of_unequal
