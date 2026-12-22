import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide

/-!
# Rows of sixteen numerals from one saturated orbit

Fix a table height N, a base level b (zero, or a positive multiple
of four with a return chain from b−4), and a numeral k divisible by
2^(b+4). Put y_z = k + z·2^b. If the fourth point of the critical
orbit of y_15 is the cap N and its second point is at least b+4,
then the row of k + 2^b − 1 runs through y_1, …, y_15.

The proof goes down from z = 15. A saturated orbit of y_(z+1) gives
the period of y_(z+1) − 1, hence the run of length 2^b in the row of
y_z, hence the first three orbit points of y_(z+1) as images under
y_z, hence a saturated orbit of y_z. Only the critical indices of
the numerals y_z are read from the numerals themselves.

This is the finite form of the expansion in Dougherty, *Critical
points in an algebra of elementary embeddings, II*, Lemma 8.2,
https://arxiv.org/pdf/math/9503204#page=23, with the periods
obtained from above instead of from ordinary restrictions.
-/

namespace LogicUnity.CrossRepo.RoadStem256

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open Proofs.III25 (value value_source)
open AppFiniteSourceSupply RealizeTapePointwise RealizeTapePointwise.Width

variable {N b k n y y' a g c u x x' z v : ℕ} {w w' : LTerm}

/-- The word of a positive numeral. -/
abbrev W (n : ℕ) : LTerm := shiftWord (n-1)

theorem act_congr (e : evalL N w = evalL N w') : actN N w = actN N w' := by
  funext i
  apply RealizeRowSolver.sig_eq
  change value (2^N) (evalL N w) _ = value (2^N) (evalL N w') _
  rw [e]

theorem sat (h : actN N w x = N) (l : x ≤ x') : actN N w x' = N :=
  le_antisymm (sigN_le _ _) (h.symm.trans_le (actN_mono N w l))

theorem succ_act (hn : 0 < n) (u : ℕ) :
    actN N (W (n+1)) (actN N (W n) u) = actN N (W n) (actN N .gen u) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  change actN N (shiftWord (m+1)) (actN N (shiftWord m) u) = _
  rw [shiftWord,actN_app]
  rfl

theorem succ_sig (hn : 0 < n) : sigN N (W (n+1)) = actN N (W n) (sigN N .gen) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  change sigN N (shiftWord (m+1)) = _
  rw [shiftWord,sigN_app]
  rfl

/-- The image of 4 under n is the fourth point of the critical orbit of n+1. -/
theorem top_form (hn : 0 < n) (N9 : 9 ≤ N) :
    actN N (W n) 4 = actN N (W (n+1)) (actN N (W (n+1)) (actN N (W (n+1))
      (sigN N (W (n+1))))) := by
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small N9
  have e₀ := succ_act (N:=N) hn 0
  have e₁ := succ_act (N:=N) hn 1
  have e₂ := succ_act (N:=N) hn 2
  rw [g₀] at e₀
  rw [g₁] at e₁
  rw [g₂] at e₂
  rw [succ_sig hn,c,e₀,e₁,e₂]

/-- A product of numerals read as an application of words. -/
theorem prod_act (ha : In N a) (hg : In N g) (hc : In N c) (e : cell N a g = c) :
    sigN N (W c) = actN N (W a) (sigN N (W g)) ∧
      ∀ u, actN N (W c) (actN N (W a) u) = actN N (W a) (actN N (W g) u) := by
  have t : evalL N (W c) = evalL N (.dot (W a) (W g)) := by
    change _ = value (2^N) (evalL N (W a)) (evalL N (W g))
    rw [numeral_at hc.1 hc.2,numeral_at ha.1 ha.2,numeral_at hg.1 hg.2]
    exact e.symm
  refine ⟨(RealizeRowSolver.sig_eq t).trans (sigN_app N _ _),fun u => ?_⟩
  rw [act_congr t]
  exact actN_app N _ _ u

theorem sig_num (hy : In N y) (l : v < N) (d : 2^v ∣ y) (nd : ¬ 2^(v+1) ∣ y) :
    sigN N (W y) = v := by
  have e : evalL N (W y) = y := numeral_at hy.1 hy.2
  have lo := (sigN_at_table (W y) l.le).mpr (by rwa [e])
  have hi := mt (sigN_at_table (W y) (Nat.succ_le_of_lt l)).mp (by rwa [e])
  omega

/-- The critical index of k + z·2^b from the two-adic value of z. -/
theorem sig_y (hk : 2^(b+4) ∣ k) (hv : v ≤ 3) (hz : z % 2^(v+1) = 2^v)
    (sz : k + z*2^b ≤ 2^N) (bv : b+v < N) : sigN N (W (k + z*2^b)) = b+v := by
  obtain ⟨t,rfl⟩ := hk
  have e : 2^(b+4)*t + z*2^b = 2^b*(16*t+z) := by rw [pow_add]; ring
  have key : 2^v ∣ 16*t+z ∧ ¬ 2^(v+1) ∣ 16*t+z := by
    interval_cases v <;> norm_num at hz ⊢ <;> omega
  have p : 0 < 16*t+z := by
    rcases Nat.eq_zero_or_pos (16*t+z) with q|q
    · rw [q] at key; exact (key.2 (dvd_zero _)).elim
    · exact q
  rw [e] at sz ⊢
  refine sig_num ⟨Nat.mul_pos (Nat.two_pow_pos _) p,sz⟩ bv ?_ ?_
  · rw [pow_add]; exact Nat.mul_dvd_mul_left _ key.1
  · rw [pow_add,pow_add] at *
    intro h
    rw [Nat.mul_assoc] at h
    exact key.2 (by
      have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos b) h
      rwa [← pow_add] at this)

/-- The data of a base level. -/
structure Ctx (N b : ℕ) : Prop where
  high : 17 ≤ N
  room : b+4 < N
  ret : b = 0 ∨ (4 ≤ b ∧ Returns b (b-4))
  gsig : sigN N (W (2^b)) = b
  g₀ : actN N (W (2^b)) b = b+1
  g₁ : actN N (W (2^b)) (b+1) = b+2
  g₂ : actN N (W (2^b)) (b+2) = b+4

/-- A run of length 2^b from the period of the right endpoint. -/
theorem row_run (b4 : 4 ≤ b) (r : Returns b (b-4)) (bN : b ≤ N) (hy : 0 < y)
    (d : 2^b ∣ y) (lt : y + 2^b < 2^N) (h : Hit N (y+2^b-1) 4) :
    cell N y (2^b) = y + 2^b := by
  have p := Nat.two_pow_pos b
  have s : Start N b 4 (y+2^b-1) :=
    ⟨bN,b4,by decide,⟨by omega,by omega⟩,by omega,by
      rw [Nat.sub_add_cancel (by omega)]
      exact dvd_add d (dvd_refl _),h⟩
  have i := (s.both r).1
  refine Width.run ⟨hy,by omega⟩ d lt.le (fun j j₀ j₁ => ?_) (In.pow le_rfl)
  have q := i j ⟨j₀,j₁.le⟩ j₁
  unfold off at q
  rwa [Nat.sub_add_cancel (by omega),Nat.add_sub_cancel] at q

/-- One step down. A saturated orbit of y' = y + 2^b gives the run in the row of y,
the first three orbit points of y' as images under y, and the cap at b+4. -/
theorem down (C : Ctx N b) (e : y' = y + 2^b) (hy : 0 < y) (d : 2^b ∣ y) (lt : y' < 2^N)
    (q : actN N (W y') (actN N (W y') (actN N (W y') (sigN N (W y')))) = N) :
    cell N y (2^b) = y' ∧ actN N (W y) b = sigN N (W y') ∧
      actN N (W y) (b+1) = actN N (W y') (sigN N (W y')) ∧
      actN N (W y) (b+2) = actN N (W y') (actN N (W y') (sigN N (W y'))) ∧
      actN N (W y) (b+4) = N := by
  have p := Nat.two_pow_pos b
  have N9 : 9 ≤ N := by have := C.high; omega
  have ym : 0 < y'-1 := by omega
  have t := top_form (N:=N) ym N9
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y')] at t
  have h4 : actN N (W (y'-1)) 4 = N := t.trans q
  have hit : Hit N (y'-1) 4 :=
    (hit_iff (by have := C.high; omega) ⟨ym,(Nat.sub_le _ _).trans lt.le⟩).mpr h4
  have run : cell N y (2^b) = y' := by
    rcases C.ret with rfl|⟨b4,r⟩
    · rw [e]
      exact (value_source _).first hy (by omega)
    · rw [e]
      exact row_run b4 r (by have := C.room; omega) hy d (e ▸ lt) (e ▸ hit)
  obtain ⟨s,f⟩ := prod_act (N:=N) (a:=y) (g:=2^b) (c:=y') ⟨hy,by omega⟩
    (In.pow (by have := C.room; omega)) ⟨by omega,lt.le⟩ run
  rw [C.gsig] at s
  have f₀ := f b
  have f₁ := f (b+1)
  have f₂ := f (b+2)
  rw [C.g₀] at f₀
  rw [C.g₁] at f₁
  rw [C.g₂] at f₂
  refine ⟨run,s.symm,?_,?_,?_⟩
  · rw [← f₀,← s]
  · rw [← f₁,← f₀,← s]
  · rw [← f₂,← f₁,← f₀,← s]
    exact q

/-- One step of the row of k + 2^b − 1 at a numeral whose period divides 2^(b+4). -/
theorem period_step (hk : 2^(b+4) ∣ k) (bN : b+4 ≤ N) (hy : In N y)
    (hx : k + 2^b ≤ 2^N) (h : actN N (W y) (b+4) = N) :
    cell N y (k + 2^b) = cell N y (2^b) := by
  have p := Nat.two_pow_pos b
  have hit : Hit N y (b+4) := (hit_iff bN hy).mpr h
  have m : k + 2^b ≡ 2^b [MOD 2^(b+4)] := by
    have := (Nat.modEq_zero_iff_dvd.mpr hk).add_right (2^b)
    simpa using this
  rw [hit.period hy ⟨by omega,hx⟩,red_eq (by omega) p m,
    (In.pow (Nat.le_add_right b 4)).fix]


set_option maxHeartbeats 1600000 in
/-- The descent from y_14 to y_1. The input is the orbit of y_14 after its critical index
b+1: a second point O1 at or above b+4, a third point O2, and the cap at the fourth. -/
theorem chase (C : Ctx N b) (hk : 2^(b+4) ∣ k) (size : k + 14*2^b < 2^N) {O1 O2 : ℕ}
    (h1 : actN N (W (k+14*2^b)) (b+1) = O1) (hO : b+4 ≤ O1)
    (h2 : actN N (W (k+14*2^b)) O1 = O2) (h3 : actN N (W (k+14*2^b)) O2 = N) :
    ∀ z, 1 ≤ z → z ≤ 13 →
      Width.cell N (k+z*2^b) (2^b) = k+(z+1)*2^b ∧ actN N (W (k+z*2^b)) (b+4) = N := by
  have p := Nat.two_pow_pos b
  have bN := C.room
  have dv : ∀ z, 2^b ∣ k + z*2^b := fun z =>
    dvd_add ((pow_dvd_pow 2 (Nat.le_add_right b 4)).trans hk) (dvd_mul_left _ _)
  have sz : ∀ z, z ≤ 14 → k + z*2^b < 2^N := fun z h =>
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) k) size
  have ps : ∀ z, 1 ≤ z → 0 < k + z*2^b := fun z h => by
    have := Nat.mul_le_mul_right (2^b) h
    omega
  have sg : ∀ v z, v ≤ 3 → z % 2^(v+1) = 2^v → z ≤ 14 → sigN N (W (k+z*2^b)) = b+v :=
    fun v z hv hz l => sig_y hk hv hz (sz z l).le (by omega)
  have s14 : sigN N (W (k+14*2^b)) = b+1 := sg 1 14 (by decide) (by decide) (by decide)
  have s13 : sigN N (W (k+13*2^b)) = b := sg 0 13 (by decide) (by decide) (by decide)
  have s12 : sigN N (W (k+12*2^b)) = b+2 := sg 2 12 (by decide) (by decide) (by decide)
  have s11 : sigN N (W (k+11*2^b)) = b := sg 0 11 (by decide) (by decide) (by decide)
  have s10 : sigN N (W (k+10*2^b)) = b+1 := sg 1 10 (by decide) (by decide) (by decide)
  have s9 : sigN N (W (k+9*2^b)) = b := sg 0 9 (by decide) (by decide) (by decide)
  have s8 : sigN N (W (k+8*2^b)) = b+3 := sg 3 8 (by decide) (by decide) (by decide)
  have s7 : sigN N (W (k+7*2^b)) = b := sg 0 7 (by decide) (by decide) (by decide)
  have s6 : sigN N (W (k+6*2^b)) = b+1 := sg 1 6 (by decide) (by decide) (by decide)
  have s5 : sigN N (W (k+5*2^b)) = b := sg 0 5 (by decide) (by decide) (by decide)
  have s4 : sigN N (W (k+4*2^b)) = b+2 := sg 2 4 (by decide) (by decide) (by decide)
  have s3 : sigN N (W (k+3*2^b)) = b := sg 0 3 (by decide) (by decide) (by decide)
  have s2 : sigN N (W (k+2*2^b)) = b+1 := sg 1 2 (by decide) (by decide) (by decide)
  -- z = 13
  obtain ⟨r13,a13₀,a13₁,a13₂,a13₄⟩ := down C (y:=k+13*2^b) (y':=k+14*2^b) (by ring)
    (ps 13 (by decide)) (dv 13) (sz 14 le_rfl) (by rw [s14,h1,h2,h3])
  rw [s14] at a13₀ a13₁ a13₂
  rw [h1] at a13₁ a13₂
  rw [h2] at a13₂
  have t13 : actN N (W (k+13*2^b)) O1 = N := sat a13₄ hO
  -- z = 12
  obtain ⟨r12,a12₀,a12₁,a12₂,a12₄⟩ := down C (y:=k+12*2^b) (y':=k+13*2^b) (by ring)
    (ps 12 (by decide)) (dv 12) (sz 13 (by decide)) (by rw [s13,a13₀,a13₁,t13])
  rw [s13] at a12₀ a12₁ a12₂
  rw [a13₀] at a12₁ a12₂
  rw [a13₁] at a12₂
  have t12 : actN N (W (k+12*2^b)) O1 = N := sat a12₄ hO
  -- z = 11
  obtain ⟨r11,a11₀,a11₁,a11₂,a11₄⟩ := down C (y:=k+11*2^b) (y':=k+12*2^b) (by ring)
    (ps 11 (by decide)) (dv 11) (sz 12 (by decide))
    (by rw [s12,a12₂,t12]; exact actN_cap _ _)
  rw [s12] at a11₀ a11₁ a11₂
  rw [a12₂] at a11₁ a11₂
  rw [t12] at a11₂
  -- z = 10
  obtain ⟨r10,a10₀,a10₁,a10₂,a10₄⟩ := down C (y:=k+10*2^b) (y':=k+11*2^b) (by ring)
    (ps 10 (by decide)) (dv 10) (sz 11 (by decide))
    (by rw [s11,a11₀,a11₂]; exact actN_cap _ _)
  rw [s11] at a10₀ a10₁ a10₂
  rw [a11₀] at a10₁ a10₂
  rw [a11₂] at a10₂
  -- z = 9
  obtain ⟨r9,a9₀,a9₁,a9₂,a9₄⟩ := down C (y:=k+9*2^b) (y':=k+10*2^b) (by ring)
    (ps 9 (by decide)) (dv 9) (sz 10 (by decide))
    (by rw [s10,a10₁,a10₂]; exact actN_cap _ _)
  rw [s10] at a9₀ a9₁ a9₂
  rw [a10₁] at a9₁ a9₂
  rw [a10₂] at a9₂
  -- z = 8
  obtain ⟨r8,a8₀,a8₁,a8₂,a8₄⟩ := down C (y:=k+8*2^b) (y':=k+9*2^b) (by ring)
    (ps 8 (by decide)) (dv 8) (sz 9 (by decide)) (by rw [s9,a9₀,a9₁,a9₂])
  rw [s9] at a8₀ a8₁ a8₂
  rw [a9₀] at a8₁ a8₂
  rw [a9₁] at a8₂
  have p8 : b+4 ≤ actN N (W (k+8*2^b)) (b+3) :=
    moves_active (a:=W (k+8*2^b)) (i:=b+3) (N:=N) s8.le (Nat.lt_of_succ_lt bN)
  have t8 : actN N (W (k+8*2^b)) (actN N (W (k+8*2^b)) (b+3)) = N := sat a8₄ p8
  -- z = 7
  obtain ⟨r7,a7₀,a7₁,a7₂,a7₄⟩ := down C (y:=k+7*2^b) (y':=k+8*2^b) (by ring)
    (ps 7 (by decide)) (dv 7) (sz 8 (by decide))
    (by rw [s8,t8]; exact actN_cap _ _)
  rw [s8] at a7₀ a7₁ a7₂
  rw [t8] at a7₂
  have t7 : actN N (W (k+7*2^b)) (b+3) = N := sat a7₂ (Nat.le_succ _)
  -- z = 6
  obtain ⟨r6,a6₀,a6₁,a6₂,a6₄⟩ := down C (y:=k+6*2^b) (y':=k+7*2^b) (by ring)
    (ps 6 (by decide)) (dv 6) (sz 7 (by decide))
    (by rw [s7,a7₀,t7]; exact actN_cap _ _)
  rw [s7] at a6₀ a6₁ a6₂
  rw [a7₀] at a6₁ a6₂
  rw [t7] at a6₂
  have t6 : actN N (W (k+6*2^b)) (b+3) = N := sat a6₂ (Nat.le_succ _)
  -- z = 5
  obtain ⟨r5,a5₀,a5₁,a5₂,a5₄⟩ := down C (y:=k+5*2^b) (y':=k+6*2^b) (by ring)
    (ps 5 (by decide)) (dv 5) (sz 6 (by decide))
    (by rw [s6,a6₁,t6]; exact actN_cap _ _)
  rw [s6] at a5₀ a5₁ a5₂
  rw [a6₁] at a5₁ a5₂
  rw [t6] at a5₂
  have t5 : actN N (W (k+5*2^b)) (b+3) = N := sat a5₂ (Nat.le_succ _)
  -- z = 4
  obtain ⟨r4,a4₀,a4₁,a4₂,a4₄⟩ := down C (y:=k+4*2^b) (y':=k+5*2^b) (by ring)
    (ps 4 (by decide)) (dv 4) (sz 5 (by decide)) (by rw [s5,a5₀,a5₁,t5])
  rw [s5] at a4₀ a4₁ a4₂
  rw [a5₀] at a4₁ a4₂
  rw [a5₁] at a4₂
  have p4 : b+4 ≤ actN N (W (k+4*2^b)) (b+3) := by
    have h := actN_strict_active (a:=W (k+4*2^b)) (N:=N) (Nat.lt_succ_self (b+2))
      (a4₂.trans_lt (Nat.lt_of_succ_lt bN))
    rw [a4₂] at h
    exact h
  have t4 : actN N (W (k+4*2^b)) (actN N (W (k+4*2^b)) (b+3)) = N := sat a4₄ p4
  -- z = 3
  obtain ⟨r3,a3₀,a3₁,a3₂,a3₄⟩ := down C (y:=k+3*2^b) (y':=k+4*2^b) (by ring)
    (ps 3 (by decide)) (dv 3) (sz 4 (by decide)) (by rw [s4,a4₂]; exact t4)
  rw [s4] at a3₀ a3₁ a3₂
  rw [a4₂] at a3₁ a3₂
  have t3 : actN N (W (k+3*2^b)) (actN N (W (k+4*2^b)) (b+3)) = N := sat a3₄ p4
  -- z = 2
  obtain ⟨r2,a2₀,a2₁,a2₂,a2₄⟩ := down C (y:=k+2*2^b) (y':=k+3*2^b) (by ring)
    (ps 2 (by decide)) (dv 2) (sz 3 (by decide)) (by rw [s3,a3₀,a3₂]; exact t3)
  rw [s3] at a2₀ a2₁ a2₂
  rw [a3₀] at a2₁ a2₂
  rw [a3₂] at a2₂
  have t2 : actN N (W (k+2*2^b)) (actN N (W (k+4*2^b)) (b+3)) = N := sat a2₄ p4
  -- z = 1
  obtain ⟨r1,_,_,_,a1₄⟩ := down C (y:=k+1*2^b) (y':=k+2*2^b) (by ring)
    (ps 1 (by decide)) (dv 1) (sz 2 (by decide)) (by rw [s2,a2₁,a2₂]; exact t2)
  intro z l u
  interval_cases z
  exacts [⟨r1,a1₄⟩,⟨r2,a2₄⟩,⟨r3,a3₄⟩,⟨r4,a4₄⟩,⟨r5,a5₄⟩,⟨r6,a6₄⟩,⟨r7,a7₄⟩,⟨r8,a8₄⟩,
    ⟨r9,a9₄⟩,⟨r10,a10₄⟩,⟨r11,a11₄⟩,⟨r12,a12₄⟩,⟨r13,a13₄⟩]

/-- The row of k + 2^b − 1 from the runs and periods of the y_z. -/
theorem row (C : Ctx N b) (hk : 2^(b+4) ∣ k) (pos : 0 < k + 2^b - 1) {m : ℕ}
    (size : k + (m+1)*2^b < 2^N)
    (R : ∀ z, 1 ≤ z → z ≤ m →
      Width.cell N (k+z*2^b) (2^b) = k+(z+1)*2^b ∧ actN N (W (k+z*2^b)) (b+4) = N) :
    ∀ c, 1 ≤ c → c ≤ m+1 → Width.cell N (k+2^b-1) c = k + c*2^b := by
  have p := Nat.two_pow_pos b
  have sz : ∀ z, z ≤ m+1 → k + z*2^b < 2^N := fun z h =>
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) k) size
  have e1 := sz 1 (by omega)
  rw [Nat.one_mul] at e1
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro _ u
    rcases Nat.eq_zero_or_pos c with rfl|cp
    · rw [Nat.zero_add,Nat.one_mul]
      have := (value_source (2^N)).first pos (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this
    · have cl : c < 2^N := by
        have := sz c (by omega)
        have := Nat.le_mul_of_pos_right c p
        omega
      have yc := sz c (by omega)
      have yp : 0 < k + c*2^b := by
        have := Nat.mul_le_mul_right (2^b) cp
        omega
      change value (2^N) (k+2^b-1) (c+1) = _
      rw [(value_source (2^N)).next pos (by omega) cp cl]
      change Width.cell N (Width.cell N (k+2^b-1) c) (k+2^b-1+1) = _
      rw [ih cp (by omega),Nat.sub_add_cancel (by omega),
        period_step hk (by have := C.room; omega) ⟨yp,yc.le⟩ e1.le (R c cp (by omega)).2]
      exact (R c cp (by omega)).1

/-- The critical orbit of the numeral 15 on the levels 0, 4, 8. -/
structure Sig15 (N : ℕ) : Prop where
  s : sigN N (W 15) = 0
  a₀ : actN N (W 15) 0 = 4
  a₄ : actN N (W 15) 4 = 8
  a₈ : actN N (W 15) 8 = 16

/-- One stage. From the orbit b ↦ X ↦ Y ↦ N of y_15 = k + 15·2^b with b+4 ≤ X, the entry
at column 15 of the row of k + 2^b − 1 is y_15, and that numeral sends 0, 4, 8, 16
to b, X, Y, N. -/
theorem stage (C : Ctx N b) (S : Sig15 N) (hk : 2^(b+4) ∣ k) (size : k + 15*2^b < 2^N)
    (pos : 0 < k + 2^b - 1) {X Y : ℕ}
    (hX : actN N (W (k+15*2^b)) b = X) (hO : b+4 ≤ X)
    (hY : actN N (W (k+15*2^b)) X = Y) (hT : actN N (W (k+15*2^b)) Y = N) :
    Width.cell N (k+2^b-1) 15 = k+15*2^b ∧ actN N (W (k+2^b-1)) 0 = b ∧
      actN N (W (k+2^b-1)) 4 = X ∧ actN N (W (k+2^b-1)) 8 = Y ∧
      actN N (W (k+2^b-1)) 16 = N := by
  have p := Nat.two_pow_pos b
  have bN := C.room
  have s15 : sigN N (W (k+15*2^b)) = b :=
    sig_y hk (v:=0) (by decide) (by decide) size.le (by omega)
  have s14' : k + 14*2^b < 2^N := by omega
  obtain ⟨r14,a14₀,a14₁,a14₂,a14₄⟩ := down C (y:=k+14*2^b) (y':=k+15*2^b) (by ring)
    (by omega) (dvd_add ((pow_dvd_pow 2 (Nat.le_add_right b 4)).trans hk) (dvd_mul_left _ _))
    size (by rw [s15,hX,hY,hT])
  rw [s15] at a14₁
  rw [hX] at a14₁
  have R13 := chase C hk s14' a14₁ hO (sat a14₄ hO) (actN_cap N _)
  have R : ∀ z, 1 ≤ z → z ≤ 14 →
      Width.cell N (k+z*2^b) (2^b) = k+(z+1)*2^b ∧ actN N (W (k+z*2^b)) (b+4) = N := by
    intro z l u
    rcases (show z ≤ 13 ∨ z = 14 by omega) with h|rfl
    · exact R13 z l h
    · exact ⟨r14,a14₄⟩
  have run := row C hk pos (m:=14) size R 15 (by decide) (by decide)
  have hN : (15:ℕ) ≤ 2^N := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) C.high
    have : (2:ℕ)^17 = 131072 := by norm_num
    omega
  obtain ⟨se,f⟩ := prod_act (N:=N) (a:=k+2^b-1) (g:=15) (c:=k+15*2^b)
    ⟨pos,by omega⟩ ⟨by decide,hN⟩ ⟨by omega,size.le⟩ run
  rw [S.s,s15] at se
  have f₀ := f 0
  rw [S.a₀,← se,hX] at f₀
  have f₄ := f 4
  rw [S.a₄,← f₀,hY] at f₄
  have f₈ := f 8
  rw [S.a₈,← f₄,hT] at f₈
  exact ⟨run,se.symm,f₀.symm,f₄.symm,f₈.symm⟩

end LogicUnity.CrossRepo.RoadStem256

#print axioms LogicUnity.CrossRepo.RoadStem256.down
#print axioms LogicUnity.CrossRepo.RoadStem256.chase
#print axioms LogicUnity.CrossRepo.RoadStem256.stage
