import LogicUnity.Lanes.AstraC4.SingletonPadProfile

/-! At a matching coordinate with nonzero binary diagonal the
three trit diagonals agree, by just the two digit rules t0 and f2. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem diag2 {I : MatrixInterp 4} {e : Fin 4 ≃ Fin 4}
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) (i : Fin 4) :
    I.eval [a,b] (e i).castSucc (e i).castSucc =
      leading I a (e i) (e i) * leading I b (e i) (e i) := by
  have h := congrFun (congrFun (leading_eval I [a,b]) (e i)) (e i)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Matrix.submatrix_apply] at h
  rw [h,Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · intro j _ hj
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases lt_trichotomy j i with h|rfl|h
    · rw [ht a ha _ _ h,zero_mul]
    · exact (hj rfl).elim
    · rw [ht b hb _ _ h,mul_zero]
  · simp

theorem matching_nonzero_binary_trits_same (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    (matching : leading I .t (e i) (e i)=leading I .f (e i) (e i))
    (nonzero : leading I .f (e i) (e i)≠0) :
    leading I .d0 (e i) (e i)=leading I .d1 (e i) (e i) ∧
    leading I .d2 (e i) (e i)=leading I .d1 (e i) (e i) := by
  have A := digit_eq_diagonal I hw (r:=.t0) (by trivial) (e i).castSucc
  have B := digit_eq_diagonal I hw (r:=.f2) (by trivial) (e i).castSucc
  change I.eval [.t,.d0] _ _=I.eval [.d1,.t] _ _ at A
  change I.eval [.f,.d2] _ _=I.eval [.d1,.f] _ _ at B
  rw [diag2 ht (a:=.t) (b:=.d0) trivial trivial i,
    diag2 ht (a:=.d1) (b:=.t) trivial trivial i,matching,mul_comm (leading I .d1 _ _)] at A
  rw [diag2 ht (a:=.f) (b:=.d2) trivial trivial i,
    diag2 ht (a:=.d1) (b:=.f) trivial trivial i,mul_comm (leading I .d1 _ _)] at B
  exact ⟨mul_left_cancel₀ nonzero A,mul_left_cancel₀ nonzero B⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.matching_nonzero_binary_trits_same
