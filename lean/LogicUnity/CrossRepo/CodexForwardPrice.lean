import LogicUnity.CrossRepo.RealizeTapePointwiseSharpPrice
import LogicUnity.CrossRepo.RealizeTapePointwisePositiveCut

/-!
# Sharp triple bounds without an alignment hypothesis

Let B be the largest power of two at most the positive anchor c,
and let D be any 2^(2^k). A middle point strictly above BD costs at
least BD^4 at the last point. Equality requires BD² in the middle.
At an unaligned binary exponent the inequality is strict.

A low bit below 2^k gives an earlier triple by transport. Apply
the older price bound at this earlier anchor and propagate the
remaining doublings. A low bit equal to 2^k moves the whole test
to a smaller anchor at the next scale.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {p a b x y k j : ℕ}

private theorem aligned_zero (t : Triple (2^b) x y) (v : x < y)
    (d : 2^(0+1) ∣ b) (l : 2^(b+2^0) < x) :
    2^(b+2^(0+2)) ≤ y ∧ (y = 2^(b+2^(0+2)) → x = 2^(b+2^(0+1))) := by
  rcases lt_or_ge x (2^(b+2)) with u|u
  · let N := y+1
    have yn : y < N := Nat.lt_succ_self _
    have a := (pow_lt (show b < b+2^0 by rw [pow_zero];omega)).trans l
    obtain ⟨f,c,r,e⟩ := (triple_iff (a.trans (v.trans yn)) (v.trans yn) yn).mp t
    have z := actN_fix ((Nat.two_pow_pos _).trans_eq c.symm)
    have bv := (actN_mono N f l.le).trans_lt (e.trans_lt yn)
    have tr := (jump_pow b).transport (Nat.two_pow_pos _) (pow_lt (Nat.lt_succ_self b))
      (l.trans (v.trans yn)) bv
    rw [z,r] at tr
    have w := actN_strict_active (a:=f) (pow_lt (Nat.lt_succ_self b)) (r.trans_lt (v.trans yn))
    rw [r] at w
    have h := tr.over w (Scale.divides d).returns u (by
      change 2^(b+2) < 2*x
      exact (pow_succ 2 (b+1)).trans_lt
        ((Nat.mul_lt_mul_of_pos_right l (by decide : 0 < 2)).trans_eq (Nat.mul_comm x 2)))
    have s : 2^(b+2^(0+2)) < y :=
      h.trans ((actN_strict_active l bv).trans_eq e)
    exact ⟨s.le,fun eq => (s.ne eq.symm).elim⟩
  exact t.power_price v u

private theorem low_bit_cost (t : Triple (2^(p+2^j)) x y) (v : x < y)
    (d : 2^(j+1) ∣ p) (small : j < k) (l : 2^(p+2^j+2^k) < x) :
    2^(p+2^j+2^(k+2)) < y := by
  let N := y+1
  have yn : y < N := Nat.lt_succ_self _
  have jp := Nat.two_pow_pos j
  have jk := pow_le small
  rw [pow_succ] at jk
  have a := (pow_lt (show p+2^j < p+2^j+2^k by omega)).trans l
  obtain ⟨f,c,r,e⟩ := (triple_iff (a.trans (v.trans yn)) (v.trans yn) yn).mp t
  have z := actN_fix ((Nat.two_pow_pos _).trans_eq c.symm)
  have fix := actN_fix ((pow_lt (show p < p+2^j by omega)).trans_eq c.symm)
  have v' := (actN_mono N f l.le).trans_lt (e.trans_lt yn)
  have h : p+2^(j+1) ≤ p+2^j+2^k := by rw [pow_succ];omega
  have b := (actN_mono N f (pow_le h)).trans_lt v'
  have tr := (Scale.divides d).jump.transport (pow_lt (show p < p+2^j by omega))
    (pow_lt (by rw [pow_succ];omega)) ((pow_le h).trans_lt (l.trans (v.trans yn))) b
  rw [fix,r] at tr
  have w : x < actN N f (2^(p+2^(j+1))) :=
    r.symm.trans_lt (actN_strict_active (pow_lt (by rw [pow_succ];omega)) (r.trans_lt (v.trans yn)))
  have price := (tr.power_price (k:=k) w ((pow_le (by omega)).trans l.le)).1
  have grow := growth_across z h price v'
  have hi := (actN_strict_active l v').trans_eq e
  exact (pow_le (by rw [pow_succ _ j];omega)).trans_lt (grow.trans_lt hi)

theorem Triple.price_unaligned {b k : ℕ} (t : Triple (2^b) x y) (v : x < y)
    (bad : ¬ 2^(k+1) ∣ b) (l : 2^(b+2^k) < x) : 2^(b+2^(k+2)) < y := by
  obtain ⟨p,j,e,d⟩ := low_part (s:=b) (Nat.pos_of_ne_zero (by
    rintro rfl
    exact bad (dvd_zero _)))
  have js : j ≤ k := by
    by_contra! h
    exact bad (e.symm ▸ dvd_add ((pow_dvd_pow 2 (Nat.le_succ_of_le h)).trans d)
      (pow_dvd_pow 2 h))
  rcases js.lt_or_eq with lt|rfl
  · rw [e] at t l ⊢
    exact low_bit_cost t v d lt l
  have bp : p < b := by have := Nat.two_pow_pos j;omega
  have h : p+2^(j+1) = b+2^j := by rw [pow_succ];omega
  have t' := t.back_exp d bp.le (by have := Nat.two_pow_pos j;omega)
    (by rw [h];exact l.le) v
  have l' : 2^(p+2^(j+1)) < x := by rwa [h]
  have q : 2^(p+2^(j+1+2)) ≤ y := by
    by_cases dv : 2^(j+1+1) ∣ p
    · exact (t'.sharp_price v dv (Nat.zero_lt_succ _) l').1
    exact (Triple.price_unaligned t' v dv l').le
  exact (pow_lt (by simp only [pow_succ];omega)).trans_le q
termination_by b

theorem Triple.price_sharp (t : Triple a x y) (v : x < y)
    (u : 2^b ≤ a) (d : a < 2^(b+1)) (l : 2^(b+2^k) < x) :
    2^(b+2^(k+2)) ≤ y ∧ (y = 2^(b+2^(k+2)) →
      x = 2^(b+2^(k+1)) ∧ 2^(k+2) ∣ b) := by
  have w : 2^b+2^b ≤ x := by
    rw [←Nat.mul_two,←pow_succ]
    exact (pow_le (by have := Nat.two_pow_pos k;omega)).trans l.le
  have t' := t.back_interval (dvd_refl _) u (by rw [←Nat.mul_two,←pow_succ];exact d) w v
  by_cases dv : 2^(k+1) ∣ b
  · have price : 2^(b+2^(k+2)) ≤ y ∧ (y = 2^(b+2^(k+2)) → x = 2^(b+2^(k+1))) := by
      rcases Nat.eq_zero_or_pos k with rfl|kp
      · exact aligned_zero t' v dv l
      exact t'.sharp_price v dv kp l
    refine ⟨price.1,fun eq => ⟨price.2 eq,?_⟩⟩
    rw [price.2 eq,eq,pow_succ _ (k+1),Nat.mul_comm (2^(k+1))] at t'
    obtain ⟨n,hn,hd⟩ := (geometric_iff (Nat.two_pow_pos (k+1))).mp t'
    have h' : k+1 = n := le_antisymm (exp_le hn.le) (exp_le hn.ge)
    rwa [←h'] at hd
  have h := t'.price_unaligned v dv l
  exact ⟨h.le,fun eq => (h.ne eq.symm).elim⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.price_sharp

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)

/-- The additive counterpart works at every origin, including zero.
Crossing c + 2^k by one costs another full doubling at the next point. -/
theorem Triple.gap_sharp {c x y k : ℕ} (h : Triple c x y) (v : x < y)
    (l : c+2^k < x) :
    c+2^(k+2) ≤ y ∧ (y = c+2^(k+2) → x = c+2^(k+1) ∧ 2^(k+2) ∣ c) := by
  by_cases dv : 2^(k+1) ∣ c
  · rcases lt_or_ge x (c+2^(k+1)) with u|u
    · have r := (Slide.divides dv).round l u v h
      exact ⟨r.le,fun e => (r.ne e.symm).elim⟩
    have r := RealizeTapeGaps.triple (show c < x by omega) h
    have e : 2^(k+2) = 2^(k+1)*2 := pow_succ ..
    refine ⟨by omega,fun eq => ?_⟩
    have mid : x = c + 2^(k+1) := by omega
    exact ⟨mid,h.aligned v (by have := Nat.two_pow_pos (k+1);omega) mid.ge⟩
  obtain ⟨p,j,e,d⟩ := low_part (s:=c) (Nat.pos_of_ne_zero (by
    rintro rfl
    exact dv (dvd_zero _)))
  have jp := Nat.two_pow_pos j
  have pc : p < c := by omega
  have js : j ≤ k := by
    by_contra! b
    exact dv (e.symm ▸ dvd_add ((pow_dvd_pow 2 (Nat.le_succ_of_le b)).trans d)
      (pow_dvd_pow 2 b))
  suffices w : c + 2^(k+2) < y from ⟨w.le,fun eq => (w.ne eq.symm).elim⟩
  have eq : p+2^(j+1) = c+2^j := by rw [pow_succ];omega
  rcases js.lt_or_eq with lt|rfl
  · have jk := pow_le lt
    rw [pow_succ] at jk
    let N := y+1
    have yn : y < N := Nat.lt_succ_self _
    obtain ⟨f,c',r,z⟩ := (triple_iff (by omega : c < N) (v.trans yn) yn).mp h
    have jump := (Slide.divides d).jump
    rw [←e] at jump
    have b : p+2^(j+1) ≤ x := by omega
    have tr := jump.transport pc (by omega) (by omega) ((actN_mono N f b).trans_lt (z.trans_lt yn))
    rw [actN_fix (pc.trans_eq c'.symm),r] at tr
    have w := (Triple.gap_sharp tr (r.symm.trans_lt
      (actN_strict_active (by omega) (r.trans_lt (v.trans yn)))) (by omega : p+2^k < x)).1
    have g := finite_gap f b (z.trans_lt yn)
    omega
  have h' := h.back_interval d pc.le (by omega) (by omega) v
  have w := (Triple.gap_sharp h' v (by omega : p+2^(j+1) < x)).1
  simp only [pow_succ] at *
  omega
termination_by c

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.gap_sharp
