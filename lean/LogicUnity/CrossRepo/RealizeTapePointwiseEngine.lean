import LogicUnity.CrossRepo.RealizeTapePointwiseLower

/-!
# The rounded square bound on every binary chart

If 2^k < e ≤ 2^(k+1), the next exponent forced by anchor 1
is 2^(k+2). This holds for arbitrary starting addresses. When
the old top is below the intermediate threshold we either use
a translated crossing, or use the transformed last edge with
its larger first gap.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open AppFiniteCriticalAction RealizeFiniteOrbits
open AppSingleLevelQiEvaluator (finite_gap)
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart

variable {p a b c x y k n : ℕ}

theorem Slide.scaled_cost (s : Slide p (2^(b+2^(k+1)))) (d : 2^(k+1) ∣ b)
    (l : p < c) (u : c < p+2^(b+2^(k+1))) (w : p+2^(b+2^(k+1)) ≤ x)
    (v : x < y) (h : Triple c x y) : 2^(b+2^(k+2)) + x ≤ y + 2^(b+2^(k+1)) := by
  obtain ⟨f,g,_,e⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp h
  have j := e.trans_lt (Nat.lt_succ_self _)
  have r := s.band (Scale.divides d).returns f (actN_fix (l.trans_eq g.symm))
    (g.trans_lt u) ((actN_mono _ _ w).trans_lt j)
  rw [show b+2^(k+1)+2^(k+1) = b+2^(k+2) by rw [pow_succ _ (k+1)];omega] at r
  have t := finite_gap f w j
  omega

namespace Binary

variable {P : Pat} {xs : List ℕ} {e : ℕ}

theorem Engine.large_first (s : Engine P e) (l : 2^k < e) (u : e ≤ 2^(k+1))
    (h : Admitted P xs) (d : 2^(k+1) ∣ b)
    (m : read xs 0 + 2^(b+2^k) ≤ read xs 1) :
    read xs 0 + 2^(b+2^(k+1)) < last xs := by
  have dv : 2^k ∣ b+2^k := dvd_add ((pow_dvd_pow 2 (Nat.le_succ k)).trans d) (dvd_refl _)
  have j := s.lower xs h (divisible dv u) m
  exact (Nat.add_lt_add_left (pow_lt (by rw [pow_succ];omega)) _).trans_le j

theorem Engine.interval (s : Engine P e) (l : 2^k < e) (u : e ≤ 2^(k+1))
    (h : Admitted P xs) (v : last xs < y) (a : Triple (read xs 1) (last xs) y)
    (d : 2^(k+1) ∣ b) (w : read xs 0 + 2^b ≤ read xs 1)
    (z : read xs 1 < read xs 0 + 2^(b+2^(k+1))) :
    read xs 0 + 2^(b+2^(k+2)) ≤ y := by
  let c := read xs 0
  let M := 2^(b+2^(k+1))
  let p := c/M*M
  have m : 0 < M := Nat.two_pow_pos _
  have lo : p ≤ c := Nat.div_mul_le_self _ _
  have hi : c < p+M := by
    have t := Nat.mod_lt c m
    have e : c % M + p = c := by unfold p;rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    omega
  have r : Slide p (2^(b+2^(k+1))) := Slide.divides (dvd_mul_left ..)
  have j := s.lower xs h (divisible ((pow_dvd_pow 2 (Nat.le_succ _)).trans d) u) w
  have small : read xs 1 < p+M → last xs < p+M → c = p → read xs 0 + 2^(b+2^(k+2)) ≤ y := by
    intro _ i t
    have g : read xs 1 < p+2^(b+2^k) := by
      by_contra! o
      have := s.large_first l u h d (by change c+_ ≤ _; rw [t];exact o)
      change c+M < last xs at this
      omega
    have t₀ : p+2^b ≤ read xs 1 := by rw [←t];exact w
    have t₁ : p+2^(b+2^k+1) ≤ last xs := by
      rw [←t]
      exact (Nat.add_le_add_left (pow_le (by omega)) _).trans j
    exact (show read xs 0 = p from t).symm ▸ (r.below d t₀ g t₁ i v a).le
  change c+2^(b+2^(k+2)) ≤ y
  rcases lt_or_ge (read xs 1) (p+M) with t|t
  · have pos := lo.trans_lt (first_lt h)
    rcases le_or_gt (c+M) (last xs) with g|g
    · have z' := r.scaled_cost d pos t ((Nat.add_le_add_right lo _).trans g) v a
      change _ ≤ y+M at z'
      omega
    rcases lo.eq_or_lt with w'|w'
    · exact small t (by omega) w'.symm
    have q : e < 2^(k+1) := by
      rcases u.eq_or_lt with rfl|r'
      · exact (g.not_ge j).elim
      exact r'
    obtain ⟨i,r₀,r₁,r₂⟩ := s.image_edge l q h v a d j
    change c + M ≤ i at r₀
    have z' := r.scaled_cost d w' hi ((Nat.add_le_add_right lo _).trans r₀) r₁ r₂
    change _ ≤ y+M at z'
    omega
  have t' : p < c := by change read xs 1 < c+M at z;omega
  obtain ⟨i,r₀,r₁,r₂⟩ := first_triple h
  have z' := r.scaled_cost d t' hi t r₀ r₁
  have q : 2*M ≤ 2^(b+2^(k+2)) := by
    unfold M
    rw [Nat.mul_comm,←pow_succ]
    exact pow_le (Nat.add_le_add_left (pow_lt (Nat.lt_succ_self (k+1))) b)
  change _ ≤ i+M at z'
  change 2*i ≤ c+last xs at r₂
  omega

theorem enough (d : 2^(k+1) ∣ b) (l : c+2^b ≤ a) :
    ∃ n, b ≤ n ∧ 2^(k+1) ∣ n ∧ c+2^n ≤ a ∧ a < c+2^(n+2^(k+1)) := by
  let z := (a-c).log2
  let r := 2^(k+1)
  let n := z/r*r
  have pos := Nat.two_pow_pos b
  have p : b ≤ z := (Nat.le_log2 (by omega : a-c ≠ 0)).mpr (by omega)
  have q : b ≤ n := (Nat.div_mul_cancel d).symm.trans_le
    (Nat.mul_le_mul_right _ (Nat.div_le_div_right p))
  have u : n ≤ z := Nat.div_mul_le_self _ _
  have t : z < n+r := by
    have l' := Nat.mod_lt z (Nat.two_pow_pos (k+1))
    have m : z % r + n = z := by unfold n;rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    unfold r at *
    omega
  have s := (pow_le u).trans (show 2^z ≤ a-c from Nat.log2_self_le (by omega))
  have h : a-c < 2^(n+r) := (show a-c < 2^(z+1) from Nat.lt_log2_self).trans_le (pow_le t)
  exact ⟨n,q,dvd_mul_left ..,by omega,by unfold r at h;omega⟩

theorem Engine.square (s : Engine P e) (l : 2^k < e) (u : e ≤ 2^(k+1)) :
    Engine (attach P 1) (2^(k+2)) := by
  have m := le_trans (show 1 ≤ 2 by decide) s.valid.base_len
  refine ⟨attach_valid s.valid m,pow_le (show 1 ≤ k+2 by omega),?_,?_⟩
  · intro ys h b d w
    obtain ⟨xs,y,rfl,v,t,a⟩ := attach_cases s.valid m h
    have g := v.length
    rw [read_attach (by omega : 0 < xs.length),read_attach (by omega : 1 < xs.length)] at w
    rw [read_attach (by omega : 0 < xs.length),last_attach]
    obtain ⟨n,q,r,z,j⟩ := enough (d (k+1) (pow_lt (Nat.lt_succ_self _))) w
    exact (Nat.add_le_add_left (pow_le (Nat.add_le_add_right q _)) _).trans
      (s.interval l u v t a r z j)
  intro i a w
  have := exp_lt a
  have := exp_lt w
  omega

theorem Engine.square_eq (s : Engine P e) (l : 2^k < e) (u : e ≤ 2^(k+1))
    (h : Admitted P xs) (v : last xs < 2^(2^(k+2)))
    (a : Triple (read xs 1) (last xs) (2^(2^(k+2)))) :
    read xs 0 = 0 ∧ last xs = 2^(2^(k+1)) := by
  have m := le_trans (show 1 ≤ 2 by decide) s.valid.base_len
  have a' := (attach_iff s.valid m).mpr ⟨h,v,a⟩
  have j := (s.square l u).lower.absolute a'
  have len := h.length
  rw [read_attach (by omega : 0 < xs.length),last_attach] at j
  have z : read xs 0 = 0 := by omega
  have g : read xs 1 < 2^(2^(k+1)) := by
    by_contra! w
    have q := (s.square l u).lower _ a' (b:=2^(k+1)) (divisible (dvd_refl _) le_rfl) (by
      rw [read_attach (by omega : 0 < xs.length),read_attach (by omega : 1 < xs.length),z,
        Nat.zero_add]
      exact w)
    rw [last_attach] at q
    have := pow_lt (show 2^(k+2) < 2^(k+1)+2^(k+2) by have := Nat.two_pow_pos (k+1);omega)
    omega
  have r := first_lt h
  have t := s.lower.absolute h
  have ne := Nat.two_pow_pos k
  have e' : 2^(2^k+1) ≤ last xs := (pow_le l).trans ((Nat.le_add_left ..).trans t)
  have p : Triple 1 (last xs) (2^(2^(k+2))) := by
    rcases lt_or_ge (read xs 1) (2^(2^k)) with w|w
    · have q := (Slide.zero (2^(0+2^k))).back_to (dvd_zero _) (by simp;omega)
        (by simp;exact w) (by simp;exact (pow_le (Nat.le_succ _)).trans e') v a
      simpa using q
    have u' := s.large_first l u h (b:=0) (dvd_zero _) (by simp [z];exact w)
    simp only [Nat.zero_add,z] at u'
    have d := (Slide.zero (2^(0+2^(k+1)))).scaled_cost (dvd_zero _) (by omega)
      (by simp;exact g) (by simp;exact u'.le) v a
    simp only [Nat.zero_add] at d
    omega
  have r' := p.power_price (b:=0) v (by simpa using e')
  simp only [Nat.zero_add] at r'
  exact ⟨z,r'.2 True.intro⟩

end Binary

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Engine.interval
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Engine.square
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Engine.square_eq
