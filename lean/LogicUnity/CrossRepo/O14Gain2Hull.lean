import LogicUnity.CrossRepo.O13Gain2Bounds

/-! The first uncountable is itself an epsilon index fixed point. Supported
cuts can be pulled back through a right extension by a pure power. -/
namespace LogicUnity.CrossRepo.O14Gain2
open Ordinal Order O6Gain2 O13Gain2
open O11Gain2 (pre)
open scoped Ordinal
variable {a i t z : O}

theorem bandZero : band 0 = Ω := by
  have small {x : O} (h : x < Ω) : nfp (fun y => ω^y) x < Ω := by
    apply lt_of_le_of_lt (nfp_le (fun n => Ordinal.le_iSup (fun j : ℕ =>
      (fun y : O => ω^y)^[j] x) n))
    apply Ordinal.iSup_lt_omega_one; intro n
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact omegaPow ih
  have n : Order.IsNormal epsilon := isNormal_veblen _
  have count (j : O) (l : j < Ω) : ε_ j < Ω := by
    induction j using Ordinal.limitRecOn with
    | zero => rw [epsilon_eq_deriv,deriv_zero_right]; exact small (omega_pos 1)
    | add_one j ih =>
      rw [epsilon_eq_deriv,deriv_add_one,←epsilon_eq_deriv]
      exact small (omegaSucc (ih ((lt_add_one _).trans l)))
    | limit j lj ih =>
      haveI : Countable (Set.Iio j) := by
        apply Cardinal.mk_le_aleph0_iff.mp
        rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp l)
      rw [n.apply_of_isSuccLimit lj]
      exact Ordinal.iSup_lt_omega_one fun k => ih k k.2 (k.2.trans l)
  refine le_antisymm ?_ (bandHigh _)
  rw [band,add_zero]; apply le_of_not_gt; intro l
  obtain ⟨y,h,k⟩ := pre n (omega_pos 1) l
  exact (k _ (lt_add_one y)).not_ge (count _ (omegaSucc h)).le

theorem bandSucc (i : O) : band (i+1) = nfp (fun y => ω^y) (band i+1) := by
  rw [band,←add_assoc,epsilon_eq_deriv,deriv_add_one,←epsilon_eq_deriv,band]

theorem oldHull (e : E a) (d : Hull a z) (l : z < Ω) : z < a := by
  induction d with
  | old b => exact b
  | top => exact False.elim l.false
  | new b => exact False.elim (l.not_ge (bandHigh _))
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))

theorem boundedHull (e : E a) (h : a < Ω) (d : Hull a z) : ∃ i < a, z < band i := by
  induction d with
  | old l => exact ⟨0,ep e,(l.trans h).trans_le (bandHigh _)⟩
  | top => exact ⟨1,big e,(bandHigh 0).trans_lt (bandNormal.strictMono one_pos)⟩
  | new l => exact ⟨_,plus e l (big e),bandNormal.strictMono (lt_add_one _)⟩
  | add _ _ r s =>
    obtain ⟨i,u,l⟩ := r; obtain ⟨j,v,k⟩ := s
    exact ⟨_,max_lt u v,plus (bandE _) (l.trans_le (bandNormal.monotone (le_max_left ..)))
      (k.trans_le (bandNormal.monotone (le_max_right ..)))⟩
  | exp _ r => obtain ⟨i,u,l⟩ := r; exact ⟨i,u,pow (bandE _) l⟩

/-- The exponent bound is supported even if the leading summand is not. -/
theorem interpolate (e : E a) (d : Hull a z) (p : 0 < t) (v : O) (l : z < v+ω^t) :
    ∃ y < t, Hull a y ∧ z < v+ω^(y+1) := by
  have atom {w : O} (c : Hull a w) {u : O} (h : ω^w < u+ω^t) :
      ∃ y < t, Hull a y ∧ ω^w < u+ω^(y+1) := by
    rcases le_or_gt (ω^w) u with b|b
    · exact ⟨0,p,.old (ep e),b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k)).trans_eq (add_omega0_opow b))
    exact ⟨w,m,c,((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction d generalizing v with
  | @old z b =>
    rcases lt_or_ge z t with k|k
    · exact ⟨z,k,.old b,((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    obtain ⟨y,u,m⟩ := pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) p l
    exact ⟨y,u,.old (u.trans (k.trans_lt b)),m _ (lt_add_one _)⟩
  | top =>
    have h : ω^Ω = Ω := bandZero ▸ bandE 0
    simpa only [h] using atom .top (u := v) (by rwa [h])
  | @new i b =>
    simpa only [show ω^band i = band i from bandE i] using atom (.new b) (u := v) (by rwa [show ω^band i = band i from bandE i])
  | exp c _ => exact atom c l
  | @add x y _ _ r s =>
    rcases le_total x v with b|b
    · have k : y < v-x+ω^t := by
        apply (add_lt_add_iff_left x).mp
        rwa [←add_assoc,Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w,m,c,g⟩ := s _ k
      exact ⟨w,m,c,by simpa only [←add_assoc,Ordinal.add_sub_cancel_of_le b] using
        (add_lt_add_iff_left x).mpr g⟩
    have k : y < 0+ω^t := by
      rw [zero_add]; exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt l)
    obtain ⟨i,u,c,f⟩ := r v (le_self_add.trans_lt l)
    obtain ⟨j,w,g,m⟩ := s _ k
    rw [zero_add] at m
    have inc {b d : O} (h : b ≤ d) : ω^(b+1) ≤ ω^(d+1) := opow_le_opow_right omega0_pos (add_le_add h le_rfl)
    refine ⟨max i j,max_lt u w,by rcases le_total i j with a|a; rw [max_eq_right a]; exact g; rw [max_eq_left a]; exact c,?_⟩
    have f' : x < v+ω^(max i j+1) := f.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
    have q : x-v < ω^(max i j+1) := (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
    simpa only [←add_assoc,Ordinal.add_sub_cancel_of_le b] using (add_lt_add_iff_left v).mpr
      (isPrincipal_add_omega0_opow _ q (m.trans_le (inc (le_max_right ..))))

#print axioms bandZero
#print axioms bandSucc
#print axioms oldHull
#print axioms boundedHull
#print axioms interpolate
end LogicUnity.CrossRepo.O14Gain2
