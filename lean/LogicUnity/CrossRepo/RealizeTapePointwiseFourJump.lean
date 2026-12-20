import LogicUnity.CrossRepo.RealizeTapePointwiseFour

/-!
# The small triple 1 ↦ 4 ↦ 16

Follow the row numbered 14 for fifteen steps. The binary digits
of each column number expand to blocks of four equal digits in
the cell value. At a carry, the needed block of a higher row is
given by the period bounds, with no table-sized calculation.

This is the N = 4 instance of Dougherty, *Critical points in an algebra
of elementary embeddings, II*, Theorem 7.2(c),
https://arxiv.org/pdf/math/9503204#page=21.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Four

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction

variable {b d i j k x : ℕ}

private abbrev Scope (b d : ℕ) : Prop :=
  (d = 1 ∨ d = 16 ∨ d = 256 ∨ d = 4096) ∧ 16*d ∣ b ∧ b+16*d ≤ 65536

private theorem anchor (s : Scope b d) (p : 0 < j) (l : j < 15) (bp : 0 < b) :
    value 131072 (b+d*j) (16*d) = 131072 := by
  rcases s with ⟨rfl|rfl|rfl|rfl,a,u⟩
  · exact small_period (by omega) (by omega) (by omega) (by omega)
  · exact medium_period (by omega) (by omega) (by omega)
  · exact large_period (by omega) (by omega) (by omega)
  · omega

private theorem inside (s : Scope b d) (p : 0 < j) (l : j < 15) (kp : 0 < k) (kl : k < d) :
    value 131072 (b+d*j+k) d = 131072 := by
  rcases s with ⟨rfl|rfl|rfl|rfl,a,u⟩
  · omega
  · by_cases e : k = 15
    · exact shifted_period (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact small_period (by omega) (by omega) (by omega) (by omega)
  · exact medium_period (by omega) (by omega) (by omega)
  · exact large_period (by omega) (by omega) (by omega)

private theorem reduce (s : Scope b d) (p : 0 < j) (l : j < 15) :
    value 131072 (b+d*j) (b+d) = value 131072 (b+d*j) d := by
  by_cases h : b = 0
  · rw [h,Nat.zero_add,Nat.zero_add]
  have ⟨_,_,u⟩ := s
  have dp : 0 < d := by rcases s.1 with rfl|rfl|rfl|rfl <;> decide
  have t := Nat.mul_le_mul_left d (show j ≤ 15 by omega)
  have xp : 0 < b+d*j := by omega
  have xn : b+d*j < 131072 := by omega
  obtain ⟨r,_,e⟩ := exists_first_hit xp xn
  have v := (hit_iff_dvd xp xn.le e (by omega : 0 < 16*d) (by omega)).mp
    (anchor s p l (by omega))
  have rd := v.trans s.2.1
  rw [(value_source _).period_mod xp xn e.1 e.2.2.1 (by omega : 0 < b+d) (by omega),
    (value_source _).period_mod xp xn e.1 e.2.2.1 dp (by omega)]
  rw [Nat.add_sub_assoc dp,Nat.add_mod,Nat.mod_eq_zero_of_dvd rd,Nat.zero_add,Nat.mod_mod]

private theorem carry (s : Scope b d) (a : 1 < b+d) (p : 0 < i) (u : i ≤ 15) :
    value 131072 (b+d-1) i = b+d*i := by
  have w := s.2.2
  have dp : 0 < d := by rcases s.1 with rfl|rfl|rfl|rfl <;> decide
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i
      rw [(value_source _).first (by omega) (by omega),Nat.sub_add_cancel (by omega),
        Nat.mul_one]
    have v := Nat.mul_le_mul_left d u
    rw [Nat.mul_succ] at v
    rw [(value_source _).next (by omega) (by omega) (by omega) (by omega),
      ih (by omega) (by omega),Nat.sub_add_cancel (by omega),reduce s (by omega) u,
      Nat.mul_succ,←Nat.add_assoc]
    have dx : d ∣ b + d*i := dvd_add ((dvd_mul_left _ _).trans s.2.1) (dvd_mul_right _ _)
    have ij : 0 < d*i := Nat.mul_pos dp (by omega)
    exact run (by omega) dp (by omega) dx dp (by omega) (fun _ h k => inside s (by omega) u h k)

private theorem next (b d : ℕ) (s : Scope b d) (a : 1 < b+d) {i : ℕ}
    (p : 0 < i) (l : i < 15) (e : value 131072 14 i = b+d-1) :
    value 131072 14 (i+1) = b+d*15 := by
  rw [(value_source _).next (by decide) (by decide) p (by omega),e]
  exact carry s a (by decide) le_rfl

theorem cell : value 131072 14 15 = 65535 := by
  have a : value 131072 14 1 = 15 := (value_source _).first (by decide) (by decide)
  have b : value 131072 14 2 = 240 := next 0 16 (by decide) (by decide) (by decide) (by decide) a
  have c : value 131072 14 3 = 255 := next 240 1 (by decide) (by decide) (by decide) (by decide) b
  have d : value 131072 14 4 = 3840 := next 0 256 (by decide) (by decide) (by decide) (by decide) c
  have e : value 131072 14 5 = 3855 := next 3840 1 (by decide) (by decide) (by decide) (by decide) d
  have f : value 131072 14 6 = 4080 := next 3840 16 (by decide) (by decide) (by decide) (by decide) e
  have g : value 131072 14 7 = 4095 := next 4080 1 (by decide) (by decide) (by decide) (by decide) f
  have h : value 131072 14 8 = 61440 := next 0 4096 (by decide) (by decide) (by decide) (by decide) g
  have i : value 131072 14 9 = 61455 := next 61440 1 (by decide) (by decide) (by decide) (by decide) h
  have j : value 131072 14 10 = 61680 := next 61440 16 (by decide) (by decide) (by decide) (by decide) i
  have k : value 131072 14 11 = 61695 := next 61680 1 (by decide) (by decide) (by decide) (by decide) j
  have l : value 131072 14 12 = 65280 := next 61440 256 (by decide) (by decide) (by decide) (by decide) k
  have m : value 131072 14 13 = 65295 := next 65280 1 (by decide) (by decide) (by decide) (by decide) l
  have n : value 131072 14 14 = 65520 := next 65280 16 (by decide) (by decide) (by decide) (by decide) m
  exact next 65520 1 (by decide) (by decide) (by decide) (by decide) n

theorem actions :
    let f := shiftWord 13
    sigN 17 f = 1 ∧ actN 17 f 1 = 4 ∧ actN 17 f 4 = 16 := by
  let f := shiftWord 13
  let g := jumpWord 4
  have fe : evalL 17 f = 14 := numeral_at (x:=14) (N:=17) (by decide) (by decide)
  have ge : evalL 17 g = 15 := numeral_at (x:=15) (N:=17) (by decide) (by decide)
  have fc : sigN 17 f = 1 := by
    have a : 1 ≤ sigN 17 f := (sigN_at_table f (by decide : 1 ≤ 17)).mpr (by rw [fe];decide)
    have b : ¬ 2 ≤ sigN 17 f := mt (sigN_at_table f (by decide : 2 ≤ 17)).mp (by rw [fe];decide)
    omega
  have fx : actN 17 f 0 = 0 := actN_fix (by rw [fc];decide)
  have gx : actN 17 g 0 = 4 := by
    apply power_image (by decide) (by decide)
    rw [ge,pow_zero]
    exact (value_source _).first (by decide) (by decide)
  have r : evalL 17 (.dot f g) = 65535 := by
    change value 131072 (evalL 17 f) (evalL 17 g) = _
    rw [fe,ge,cell]
  have u : actN 17 (.dot f g) 0 = 16 := by
    apply power_image (by decide) (by decide)
    rw [r,pow_zero]
    exact (value_source _).first (by decide) (by decide)
  have j : actN 17 .gen 0 = 1 := (generator_small (by decide : 9 ≤ 17)).2.1
  have p := actN_app 17 f .gen 0
  have q := actN_app 17 f g 0
  rw [fx,j] at p
  rw [fx,gx,u] at q
  exact ⟨fc,p.symm.trans gx,q.symm⟩

theorem jump : Triple 1 4 16 :=
  (triple_iff (N:=17) (by decide) (by decide) (by decide)).mpr ⟨_,actions⟩

end LogicUnity.CrossRepo.RealizeTapePointwise.Four

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.cell
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.actions
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.jump

