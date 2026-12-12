import LogicUnity.Lanes.AstraC4.SingletonFiltration

/-! Local weak inequalities at the two adjacent unequal singleton
coordinates. No off-component digit equality is presumed. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem adjacent_prod (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) :
    (leading I a*leading I b) (e 1) (e 2)=
      leading I a (e 1) (e 1)*leading I b (e 1) (e 2)+
      leading I a (e 1) (e 2)*leading I b (e 2) (e 2) := by
  rw [Matrix.mul_apply,←Equiv.sum_comp e]
  simp only [Fin.sum_univ_four, ht a ha 1 0 (by decide),zero_mul,
    ht b hb 3 2 (by decide),mul_zero,zero_add,add_zero]

private theorem diagonal_prod (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) (i : Fin 4) :
    (leading I a*leading I b) (e i) (e i)=leading I a (e i) (e i)*leading I b (e i) (e i) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · intro j _ hj
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases lt_trichotomy j i with h|rfl|h
    · rw [ht a ha _ _ h,zero_mul]
    · exact (hj rfl).elim
    · rw [ht b hb _ _ h,mul_zero]
  · simp

private theorem leading_two_apply (I : MatrixInterp 4) (a b : Sym) (i j : Fin 4) :
    (leading I a*leading I b) i j=I.eval [a,b] i.castSucc j.castSucc := by
  have h := congrFun (congrFun (leading_eval I [a,b]) i) j
  simpa only [Matrix.submatrix_apply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using h.symm

private theorem adjacent_rule (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients)
    {r : Rule} {a b c d : Sym}
    (hl : r.lhs=[a,b]) (hr : r.rhs=[c,d])
    (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d) :
    leading I c (e 1) (e 1)*leading I d (e 1) (e 2) +
      leading I c (e 1) (e 2)*leading I d (e 2) (e 2) ≤
    leading I a (e 1) (e 1)*leading I b (e 1) (e 2) +
      leading I a (e 1) (e 2)*leading I b (e 2) (e 2) := by
  rw [←adjacent_prod I e ht ha hb,←adjacent_prod I e ht hc hd,
    leading_two_apply,leading_two_apply,←hl,←hr]
  exact hw r _ _

private theorem diagonal_rule (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (i : Fin 4)
    {r : Rule} {a b c d : Sym} (digit : DigitRule r)
    (hl : r.lhs=[a,b]) (hr : r.rhs=[c,d])
    (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d) :
    leading I a (e i) (e i)*leading I b (e i) (e i)=
      leading I c (e i) (e i)*leading I d (e i) (e i) := by
  rw [←diagonal_prod I e ht ha hb,←diagonal_prod I e ht hc hd,
    leading_two_apply,leading_two_apply,←hl,←hr]
  exact digit_eq_diagonal I hw digit (e i).castSucc

/-- A positive middle-trit connector forces both binary diagonals of
the lower-index unequal coordinate to be positive, even when one
binary diagonal at the other coordinate vanishes. -/
theorem adjacent_d1_link_forces_first_binary_positive (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients)
    (p1 : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (p2 : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    (edge : 0 < leading I .d1 (e 1) (e 2)) :
    0 < leading I .f (e 1) (e 1) ∧ 0 < leading I .t (e 1) (e 1) := by
  have z1 : leading I .d1 (e 1) (e 1)=0 := (ordered_unequal_diagonal_trits ht hw 1 p1).1
  have z2 : leading I .d1 (e 2) (e 2)=0 := (ordered_unequal_diagonal_trits ht hw 2 p2).1
  have f1 := adjacent_rule I e ht hw (r:=.f1) rfl rfl trivial trivial trivial trivial
  have f2 := adjacent_rule I e ht hw (r:=.f2) rfl rfl trivial trivial trivial trivial
  have t0 := adjacent_rule I e ht hw (r:=.t0) rfl rfl trivial trivial trivial trivial
  have t1 := adjacent_rule I e ht hw (r:=.t1) rfl rfl trivial trivial trivial trivial
  have d0 := diagonal_rule I e ht hw 2 (r:=.t0) trivial rfl rfl trivial trivial trivial trivial
  have d2 := diagonal_rule I e ht hw 2 (r:=.f2) trivial rfl rfl trivial trivial trivial trivial
  rw [z2,zero_mul] at d0
  rw [z2,zero_mul] at d2
  simp only [z1,z2,mul_zero,zero_mul,add_zero,zero_add] at f1 f2 t0 t1
  have nn (a : Sym) (i j : Fin 4) : 0≤leading I a (e i) (e j) :=
    I.nonneg a (e i).castSucc (e j).castSucc
  constructor
  · by_contra! neg
    have q1 := le_antisymm neg (nn .f 1 1)
    rw [q1,zero_mul] at f1
    by_cases fq : leading I .f (e 2) (e 2)=0
    · have tp : 0<leading I .t (e 2) (e 2) :=
        lt_of_le_of_ne (nn .t 2 2) (by simpa [fq] using Ne.symm p2)
      have zz := (mul_eq_zero.mp d0).resolve_left tp.ne'
      rw [zz,mul_zero,add_zero] at t0
      have positive := (mul_pos edge tp).trans_le t0
      have gp : 0<leading I .d0 (e 1) (e 2) := by
        by_contra! no
        rw [le_antisymm no (nn .d0 1 2),mul_zero] at positive
        exact (lt_irrefl _ positive)
      have C : 0 < leading I .d0 (e 1) (e 1)*leading I .t (e 1) (e 2) +
          leading I .d0 (e 1) (e 2)*leading I .t (e 2) (e 2) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (nn .d0 1 1) (nn .t 1 2)) (mul_pos gp tp)
      exact (not_le_of_gt C) f1
    · have pf : 0<leading I .f (e 2) (e 2) := lt_of_le_of_ne (nn .f 2 2) (Ne.symm fq)
      have zz := (mul_eq_zero.mp d2).resolve_left fq
      rw [q1,zz,zero_mul,mul_zero,add_zero] at f2
      exact (not_le_of_gt (mul_pos edge pf)) f2
  · by_contra! neg
    have q1 := le_antisymm neg (nn .t 1 1)
    rw [q1,zero_mul] at t1
    by_cases tq : leading I .t (e 2) (e 2)=0
    · have pf : 0<leading I .f (e 2) (e 2) :=
        lt_of_le_of_ne (nn .f 2 2) (by simpa [tq] using p2)
      have zz := (mul_eq_zero.mp d2).resolve_left pf.ne'
      rw [zz,mul_zero,add_zero] at f2
      have positive := (mul_pos edge pf).trans_le f2
      have gp : 0<leading I .d2 (e 1) (e 2) := by
        by_contra! no
        rw [le_antisymm no (nn .d2 1 2),mul_zero] at positive
        exact (lt_irrefl _ positive)
      have C : 0 < leading I .d2 (e 1) (e 1)*leading I .f (e 1) (e 2) +
          leading I .d2 (e 1) (e 2)*leading I .f (e 2) (e 2) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (nn .d2 1 1) (nn .f 1 2)) (mul_pos gp pf)
      exact (not_le_of_gt C) t1
    · have tp : 0<leading I .t (e 2) (e 2) := lt_of_le_of_ne (nn .t 2 2) (Ne.symm tq)
      have zz := (mul_eq_zero.mp d0).resolve_left tq
      rw [q1,zz,zero_mul,mul_zero,add_zero] at t0
      exact (not_le_of_gt (mul_pos edge tp)) t0

private theorem product_bounds_square {A B x y z : ℝ} (hA : 0≤A)
    (hx : 0<x) (hy : 0<y) (hz : 0≤z) (one : y*z≤A*x) (two : x*z≤B*y) :
    z^2≤A*B := by
  have H : z^2*(x*y)≤(A*B)*(x*y) := calc
    z^2*(x*y) = (y*z)*(x*z) := by ring
    _ ≤ (A*x)*(B*y) := mul_le_mul one two (mul_nonneg hx.le hz) (mul_nonneg hA hx.le)
    _ = (A*B)*(x*y) := by ring
  exact le_of_mul_le_mul_right H (mul_pos hx hy)

/-- With both binary diagonals positive at the second coordinate, all
three trit links are positive, and the first binary product bounds
both squares at the second coordinate. -/
theorem adjacent_positive_trit_product_bounds (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients)
    (p1 : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (p2 : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    (edge : 0 < leading I .d1 (e 1) (e 2))
    (f2p : 0 < leading I .f (e 2) (e 2)) (t2p : 0 < leading I .t (e 2) (e 2)) :
    let f₁ := leading I .f (e 1) (e 1)
    let t₁ := leading I .t (e 1) (e 1)
    let f₂ := leading I .f (e 2) (e 2)
    let t₂ := leading I .t (e 2) (e 2)
    (∀ c : Fin 3, 0 < leading I (tritSym c) (e 1) (e 2)) ∧
      f₂≤f₁ ∧ t₂≤t₁ ∧ f₂^2≤f₁*t₁ ∧ t₂^2≤f₁*t₁ := by
  dsimp only
  obtain ⟨f1p,t1p⟩ := adjacent_d1_link_forces_first_binary_positive I e ht hw p1 p2 edge
  have Z (c : Fin 3) (i : Fin 2) : leading I (tritSym c) (e i.succ.castSucc) (e i.succ.castSucc)=0 := by
    fin_cases i
    · exact (ordered_unequal_diagonal_trits ht hw 1 p1).2 f1p.ne' t1p.ne' c
    · exact (ordered_unequal_diagonal_trits ht hw 2 p2).2 f2p.ne' t2p.ne' c
  have Z0 (i : Fin 2) : leading I .d0 (e i.succ.castSucc) (e i.succ.castSucc)=0 := Z 0 i
  have Z1 (i : Fin 2) : leading I .d1 (e i.succ.castSucc) (e i.succ.castSucc)=0 := Z 1 i
  have Z2 (i : Fin 2) : leading I .d2 (e i.succ.castSucc) (e i.succ.castSucc)=0 := Z 2 i
  have F0 := adjacent_rule I e ht hw (r:=.f0) rfl rfl trivial trivial trivial trivial
  have F1 := adjacent_rule I e ht hw (r:=.f1) rfl rfl trivial trivial trivial trivial
  have F2 := adjacent_rule I e ht hw (r:=.f2) rfl rfl trivial trivial trivial trivial
  have T0 := adjacent_rule I e ht hw (r:=.t0) rfl rfl trivial trivial trivial trivial
  have T1 := adjacent_rule I e ht hw (r:=.t1) rfl rfl trivial trivial trivial trivial
  have T2 := adjacent_rule I e ht hw (r:=.t2) rfl rfl trivial trivial trivial trivial
  have z01 : leading I .d0 (e 1) (e 1)=0 := Z0 0
  have z02 : leading I .d0 (e 2) (e 2)=0 := Z0 1
  have z11 : leading I .d1 (e 1) (e 1)=0 := Z1 0
  have z12 : leading I .d1 (e 2) (e 2)=0 := Z1 1
  have z21 : leading I .d2 (e 1) (e 1)=0 := Z2 0
  have z22 : leading I .d2 (e 2) (e 2)=0 := Z2 1
  simp only [z01,z02,z11,z12,z21,z22,mul_zero,zero_mul,add_zero,zero_add] at F0 F1 F2 T0 T1 T2
  have p0 : 0 < leading I .d0 (e 1) (e 2) := by
    by_contra! le
    have eq := le_antisymm le (I.nonneg .d0 (e 1).castSucc (e 2).castSucc)
    rw [eq,mul_zero] at T0
    exact (not_le_of_gt (mul_pos edge t2p)) T0
  have p2' : 0 < leading I .d2 (e 1) (e 2) := by
    by_contra! le
    have eq := le_antisymm le (I.nonneg .d2 (e 1).castSucc (e 2).castSucc)
    rw [eq,mul_zero] at F2
    exact (not_le_of_gt (mul_pos edge f2p)) F2
  refine ⟨fun c=>by fin_cases c <;> assumption,?_,?_,?_,?_⟩
  · rw [mul_comm] at F0
    exact le_of_mul_le_mul_right F0 p0
  · rw [mul_comm] at T2
    exact le_of_mul_le_mul_right T2 p2'
  · exact product_bounds_square f1p.le p2' edge f2p.le F2 T1
  · exact product_bounds_square f1p.le edge p0 t2p.le F1 T0

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.adjacent_d1_link_forces_first_binary_positive

#print axioms LogicUnity.Lanes.AstraC4.adjacent_positive_trit_product_bounds
