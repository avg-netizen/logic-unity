import LogicUnity.Lanes.AstraC4.SingletonLinkedPositiveExclusion

/-! Ratios at the actual linked singular upper profile. The nonzero
upper binary diagonal is strictly below the larger lower diagonal
even when the upper trit is nonzero. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private theorem inner_pair_eval (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) :
    I.eval [a,b] (e 1).castSucc (e 2).castSucc =
      leading I a (e 1) (e 1)*leading I b (e 1) (e 2)+
      leading I a (e 1) (e 2)*leading I b (e 2) (e 2) := by
  have h := congrFun (congrFun (leading_eval I [a,b]) (e 1)) (e 2)
  simp only [Matrix.submatrix_apply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  rw [h,Matrix.mul_apply,←Equiv.sum_comp e]
  simp only [Fin.sum_univ_four,ht a ha 1 0 (by decide),zero_mul,
    ht b hb 3 2 (by decide),mul_zero,zero_add,add_zero]

private theorem inner_pair_rule (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) {r : Rule} {a b c d : Sym}
    (lhs : r.lhs=[a,b]) (rhs : r.rhs=[c,d])
    (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d) :
    leading I c (e 1) (e 1)*leading I d (e 1) (e 2)+
      leading I c (e 1) (e 2)*leading I d (e 2) (e 2) ≤
    leading I a (e 1) (e 1)*leading I b (e 1) (e 2)+
      leading I a (e 1) (e 2)*leading I b (e 2) (e 2) := by
  have h := hw r (e 1).castSucc (e 2).castSucc
  rwa [lhs,rhs,inner_pair_eval I e ht ha hb,inner_pair_eval I e ht hc hd] at h

/-- Two digit inequalities bound the surviving upper scalar by
the geometric mean of the lower pair. A positive middle link also
forces its surviving neighboring trit link to be positive. -/
private theorem inner_interval {A B x y z : ℝ} (ha : 0<A) (hb : 0<B)
    (unequal : A≠B) (hy : 0<y) (hz : 0<z)
    (one : x*z≤A*y) (two : y*z≤B*x) :
    0<x ∧ z^2≤A*B ∧ z<max A B ∧ z/B≤x/y ∧ x/y≤A/z := by
  have hx : 0<x := by
    by_contra! h
    exact (not_le_of_gt (mul_pos hy hz)) (two.trans (mul_nonpos_of_nonneg_of_nonpos hb.le h))
  have square : z^2≤A*B := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    calc z^2*(x*y) = (x*z)*(y*z) := by ring
      _ ≤(A*y)*(B*x) := mul_le_mul one two (mul_nonneg hy.le hz.le) (mul_nonneg ha.le hy.le)
      _ =(A*B)*(x*y) := by ring
  have mm : A*B < (max A B)^2 := by
    rcases lt_or_gt_of_ne unequal with h|h
    · rw [max_eq_right h.le,pow_two]
      exact mul_lt_mul_of_pos_right h hb
    · rw [max_eq_left h.le,pow_two,mul_comm A B]
      exact mul_lt_mul_of_pos_right h ha
  have maxp : 0<max A B := ha.trans_le (le_max_left _ _)
  have zlt : z<max A B := by
    by_contra! h
    have hh := pow_le_pow_left₀ maxp.le h 2
    exact (not_le_of_gt (square.trans_lt mm)) hh
  refine ⟨hx,square,zlt,?_,?_⟩
  · exact (div_le_div_iff₀ hb hy).mpr (by simpa only [mul_comm] using two)
  · exact (div_le_div_iff₀ hy hz).mpr (by simpa only [mul_comm] using one)

/-- Every strict NPPN candidate lies in one of the two adjacent
link intervals. This is a necessary bound, not an exclusion. -/
theorem strict_singleton_singular_link_bounds (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    {r : Rule} (strict : I.StrictlyOrients r) :
    let A (c : Sym) := leading I c (e 1) (e 1)
    let B (c : Sym) := leading I c (e 2) (e 2)
    let L (c : Sym) := leading I c (e 1) (e 2)
    let good (a b c d : Sym) :=
      0<L d ∧ B c^2≤A a*A b ∧ B c<max (A a) (A b) ∧
      B c/A b≤L d/L .d1 ∧ L d/L .d1≤A a/B c
    (B .f=0 ∧ good .f .t .t .d0) ∨ (B .t=0 ∧ good .t .f .f .d2) := by
  dsimp only
  obtain ⟨edge,fp,tp⟩ := strict_singleton_pair_positive_profile I e ht hw h00 first last one two strict
  obtain ⟨Z,upper⟩ := strict_singleton_upper_profile_two_alternatives I e ht hw h00 first last one two strict
  have ZL := (ordered_unequal_diagonal_trits ht hw 1 one).2 fp.ne' tp.ne'
  have D0 : leading I .d0 (e 1) (e 1)=0 := ZL 0
  have D1 : leading I .d1 (e 1) (e 1)=0 := ZL 1
  have D2 : leading I .d2 (e 1) (e 1)=0 := ZL 2
  dsimp only at Z upper
  rcases upper with ⟨fz,tt,z0,_⟩|⟨ff,tz,_,z2⟩
  · left
    refine ⟨fz,?_⟩
    have f1 := inner_pair_rule I e ht hw (r:=.f1) rfl rfl trivial trivial trivial trivial
    have t0 := inner_pair_rule I e ht hw (r:=.t0) rfl rfl trivial trivial trivial trivial
    simp only [D0,D1,Z,z0,zero_mul,mul_zero,add_zero,zero_add] at f1 t0
    exact inner_interval fp tp one.symm edge tt f1 t0
  · right
    refine ⟨tz,?_⟩
    have t1 := inner_pair_rule I e ht hw (r:=.t1) rfl rfl trivial trivial trivial trivial
    have f2 := inner_pair_rule I e ht hw (r:=.f2) rfl rfl trivial trivial trivial trivial
    simp only [D1,D2,Z,z2,zero_mul,mul_zero,add_zero,zero_add] at t1 f2
    exact inner_interval tp fp one edge ff t1 f2

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_singleton_singular_link_bounds
