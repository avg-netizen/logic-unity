import LogicUnity.CrossRepo.AppDyadicCritical

namespace LogicUnity.CrossRepo.AppFiniteCriticalAction
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRank

/-- Last identity level visible at or below N. The value N means
"still identity", not "the true critical signature is N". -/
def sigN (N : ℕ) (a : LTerm) : ℕ :=
  Nat.findGreatest (fun n => evalL n a = 2^n) N

def actN (N : ℕ) (a : LTerm) (k : ℕ) : ℕ := sigN N (.dot a (dyadic k))

theorem sigN_le (N : ℕ) (a : LTerm) : sigN N a ≤ N := Nat.findGreatest_le _

theorem sigN_zero {N n : ℕ} (a : LTerm) (h : n ≤ N) :
    evalL n a = 2^n ↔ n ≤ sigN N a := by
  unfold sigN
  constructor
  · exact Nat.le_findGreatest (P := fun t => evalL t a = 2^t) h
  · intro hu
    have z : evalL 0 a = 2^0 := (evalL_range 0 a).2.antisymm (evalL_range 0 a).1
    have top : evalL (sigN N a) a = 2^(sigN N a) :=
      Nat.findGreatest_spec (P := fun t => evalL t a = 2^t) (Nat.zero_le N) z
    have e : laverLevels.val (sigN N a) a = 0 := by
      change evalL (sigN N a) a % 2^(sigN N a) = 0
      rw [top,Nat.mod_self]
    have e' := laverLevels.zero_below e n hu
    change evalL n a % (2^n) = 0 at e'
    exact (Nat.le_of_dvd (evalL_range n a).1 (Nat.dvd_of_mod_eq_zero e')).antisymm' (evalL_range n a).2

theorem sigN_eq_of_zeros {N : ℕ} {a b : LTerm}
    (h : ∀ n ≤ N, evalL n a = 2^n ↔ evalL n b = 2^n) : sigN N a = sigN N b := by
  apply le_antisymm
  · have le := sigN_le N a
    exact (sigN_zero b le).1 ((h _ le).1 ((sigN_zero a le).2 le_rfl))
  · have le := sigN_le N b
    exact (sigN_zero a le).1 ((h _ le).2 ((sigN_zero b le).2 le_rfl))

theorem sigN_project {N M : ℕ} (h : M ≤ N) (a : LTerm) :
    sigN M a = min M (sigN N a) := by
  apply le_antisymm
  · exact le_min (sigN_le M a) ((sigN_zero a ((sigN_le M a).trans h)).1
      ((sigN_zero a (sigN_le M a)).2 le_rfl))
  · apply (sigN_zero a (min_le_left ..)).1
    exact (sigN_zero a ((min_le_left ..).trans h)).2 (min_le_right ..)

theorem sigN_agrees (H : Leveled) (N : ℕ) (a : LTerm) :
    sigN N a = min N (sig H a) := by
  apply le_antisymm
  · exact le_min (sigN_le N a) ((sig_zero H a _).1 ((sigN_zero a (sigN_le N a)).2 le_rfl))
  · exact (sigN_zero a (min_le_left ..)).1 ((sig_zero H a _).2 (min_le_right ..))

/-- A finite calculation at level n only reads the clipped signature of
the right operand. No word needs a separation above N. -/
theorem replace_clipped {N n : ℕ} (h : n ≤ N) (a b : LTerm) :
    evalL n (.dot a b) = 2^n ↔ evalL n (.dot a (dyadic (sigN N b))) = 2^n := by
  obtain ⟨ap,ab⟩ := evalL_range n a
  obtain ⟨bp,bb⟩ := evalL_range n b
  obtain ⟨p,hp⟩ := firstHit_any_row ap ab
  have pD := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ ap ab hp
  obtain ⟨t,tn,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp pD
  change value (2^n) (evalL n a) (evalL n b) = 2^n ↔ _
  rw [hit_iff_dvd ap ab hp bp bb,action_zero hp,eq,eval_dvd b tn,sigN_zero b (tn.trans h)]
  exact ⟨pow_dvd_pow 2, fun dvd =>
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) dvd)⟩

theorem sigN_app (N : ℕ) (a b : LTerm) :
    sigN N (.dot a b) = actN N a (sigN N b) :=
  sigN_eq_of_zeros fun _ hn => replace_clipped hn a b

/-- The action application law survives clipping *exactly*, including
when an intermediate action lands on the saturation level. -/
theorem actN_app (N : ℕ) (a b : LTerm) (k : ℕ) :
    actN N (.dot a b) (actN N a k) = actN N a (actN N b k) := by
  calc
    _ = sigN N (.dot (.dot a b) (.dot a (dyadic k))) := (sigN_app N (.dot a b) _).symm
    _ = sigN N (.dot a (.dot b (dyadic k))) :=
      sigN_eq_of_zeros (fun n _ => by rw [←dyadicLD n a b (dyadic k)])
    _ = _ := sigN_app N a _

theorem step_strict_before_cap {N k : ℕ} {a : LTerm} (h : actN N a k < N) :
    actN N a k < actN N a (k+1) := by
  have e := (sigN_zero (.dot a (dyadic k)) (le_of_lt h)).2 le_rfl
  have f := action_zero_shift e
  exact (sigN_zero (.dot a (dyadic (k+1))) (Nat.succ_le_of_lt h)).1 f

theorem step_at_cap {N k : ℕ} {a : LTerm} (h : actN N a k = N) :
    actN N a (k+1) = N := by
  have e := (sigN_zero (.dot a (dyadic k)) (le_rfl : N ≤ N)).2 h.ge
  have f := action_zero_shift e
  have z := evalL_proj N (.dot a (dyadic (k+1)))
  rw [f,(positiveResidue_top_iff (Nat.two_pow_pos N) (Nat.two_pow_pos (N+1))).2
    (pow_dvd_pow 2 (Nat.le_succ N))] at z
  exact (sigN_le N _).antisymm ((sigN_zero _ le_rfl).1 z.symm)

theorem actN_mono (N : ℕ) (a : LTerm) : Monotone (actN N a) :=
  monotone_nat_of_le_succ fun k => by
    have le := sigN_le N (.dot a (dyadic k))
    rcases le.lt_or_eq with lt|eq
    · exact (step_strict_before_cap lt).le
    · rw [step_at_cap eq]
      exact eq.le

theorem actN_fix {N k : ℕ} {a : LTerm} (hk : k < sigN N a) :
    actN N a k = k := by
  have kN := hk.trans_le (sigN_le N a)
  obtain ⟨ap,ab⟩ := evalL_range k a
  have zero : evalL k (.dot a (dyadic k)) = 2^k := by
    change value (2^k) (evalL k a) (evalL k (dyadic k)) = _
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
    exact dyadic_top k _ ap ab
  have nonzero : evalL (k+1) (.dot a (dyadic k)) ≠ 2^(k+1) := by
    change value (2^(k+1)) (evalL (k+1) a) (evalL (k+1) (dyadic k)) ≠ _
    have e := (sigN_zero a (Nat.succ_le_of_lt kN)).2 hk
    rw [e,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) (Nat.le_succ k)),
      (value_source _).top (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) (Nat.le_succ k))]
    exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  have lo := (sigN_zero (.dot a (dyadic k)) kN.le).1 zero
  have hi : ¬ k+1 ≤ actN N a k := fun h => nonzero
    ((sigN_zero (.dot a (dyadic k)) (Nat.succ_le_of_lt kN)).2 h)
  exact Nat.le_antisymm (by omega) lo

theorem actN_cap (N : ℕ) (a : LTerm) : actN N a N = N := by
  obtain ⟨ap,ab⟩ := evalL_range N a
  have zero : evalL N (.dot a (dyadic N)) = 2^N := by
    change value (2^N) (evalL N a) (evalL N (dyadic N)) = _
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos N) le_rfl]
    exact dyadic_top N _ ap ab
  exact (sigN_le N _).antisymm ((sigN_zero _ le_rfl).1 zero)

/-- The defining search needs only the single top table entry. -/
theorem sigN_at_table {N n : ℕ} (a : LTerm) (hn : n ≤ N) :
    n ≤ sigN N a ↔ 2^n ∣ evalL N a :=
  (sigN_zero a hn).symm.trans (eval_dvd a hn).symm

theorem actN_project {M N : ℕ} (mn : M ≤ N) (a : LTerm) (k : ℕ) :
    actN M a k = min M (actN N a k) := sigN_project mn _

theorem actN_sat {N k : ℕ} (hk : N ≤ k) (a : LTerm) : actN N a k = N :=
  (sigN_le N _).antisymm (calc
    N = actN N a N := (actN_cap N a).symm
    _ ≤ actN N a k := actN_mono N a hk)

theorem actN_strict_active {N k l : ℕ} {a : LTerm} (kl : k < l)
    (active : actN N a k < N) : actN N a k < actN N a l :=
  (step_strict_before_cap active).trans_le (actN_mono N a kl)

theorem actN_moves {N : ℕ} {a : LTerm} (active : sigN N a < N) :
    sigN N a < actN N a (sigN N a) := by
  let k := sigN N a
  have kn : k < N := active
  have zo : evalL k a = 2^k := (sigN_zero a kn.le).2 le_rfl
  have nz : evalL (k+1) a ≠ 2^(k+1) := fun h => by
    have c := (sigN_zero a (Nat.succ_le_of_lt kn)).1 h
    change k+1 ≤ k at c
    omega
  obtain ⟨ap,ab⟩ := evalL_range (k+1) a
  have ad : 2^k ∣ evalL (k+1) a := (eval_dvd a (Nat.le_succ k)).2 zo
  have d : evalL (k+1) a = 2^k := by
    obtain ⟨m,em⟩ := ad
    have lo : 0<m := by
      by_contra! h
      rw [show m=0 by omega,Nat.mul_zero] at em
      omega
    have hi : m<2 := by
      by_contra! h
      have b := Nat.mul_le_mul_left (2^k) h
      rw [←em,←pow_succ] at b
      exact nz (le_antisymm ab b)
    rw [em,show m=1 by omega,Nat.mul_one]
  have z : evalL (k+1) (.dot a (dyadic k)) = 2^(k+1) := by
    change value (2^(k+1)) (evalL (k+1) a) (evalL (k+1) (dyadic k)) = _
    have le : 2^k ≤ 2^(k+1) := pow_le_pow_right₀ (by decide) (Nat.le_succ k)
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos k) le]
    have proj := dyadic_projection (N:=2^(k+1)) k (pow_dvd_pow 2 (Nat.le_succ k))
      (evalL (k+1) a) (2^k) ap ab (Nat.two_pow_pos k) le
    rw [evalL_proj,zo,positiveResidue_identity (Nat.two_pow_pos k) le_rfl,
      (value_source _).top (Nat.two_pow_pos k) le_rfl] at proj
    obtain ⟨vp,vb,gt⟩ := value_range ap ab (Nat.two_pow_pos k) le
    obtain ⟨i,ei⟩ := (positiveResidue_top_iff (Nat.two_pow_pos k) vp).mp proj
    have l : 2 ≤ i := by
      by_contra! g
      have x : i=0 ∨ i=1 := by omega
      have e := gt (lt_of_le_of_ne ab nz)
      rw [ei,d] at e
      rcases x with x|x <;> simp [x] at e
    exact le_antisymm vb (by
      rw [ei,pow_succ]
      exact Nat.mul_le_mul_left (2^k) l)
  exact (sigN_zero _ (Nat.succ_le_of_lt kn)).1 z

/-- Precisely the unsaturated words act with a genuine first mover. -/
theorem actN_critical_iff (N : ℕ) (a : LTerm) :
    (∃ k, k < actN N a k) ↔ sigN N a < N := by
  constructor
  · rintro ⟨k,lt⟩
    by_contra! h
    have e := (sigN_le N a).antisymm h
    have hk : k < N := lt.trans_le (sigN_le N _)
    exact lt.ne' (actN_fix (e.symm ▸ hk))
  · intro h
    exact ⟨_,actN_moves h⟩

/-- The literal generator orbit is tracked by these finite actions. -/
theorem uL_finite_succ (N k : ℕ) :
    sigN N (uL (k+1)) = actN N LTerm.gen (sigN N (uL k)) := sigN_app _ _ _

theorem uL_finite_strict {N k : ℕ} (h : evalL N (uL (k+1)) ≠ 2^N) :
    sigN N (uL k) < sigN N (uL (k+1)) := by
  rw [uL_finite_succ]
  have gen : sigN N LTerm.gen = 0 := by
    by_cases n0 : N = 0
    · subst N; exact Nat.eq_zero_of_le_zero (sigN_le 0 _)
    · apply Nat.eq_zero_of_not_pos
      intro hp
      have ee := (sigN_zero LTerm.gen (Nat.one_le_iff_ne_zero.2 n0)).2 hp
      change (1:ℕ) = 2 at ee
      omega
  have h' : actN N LTerm.gen (sigN N (uL k)) < N := by
    rw [←uL_finite_succ]
    exact lt_of_le_of_ne (sigN_le N _) (fun e => h ((sigN_zero _ le_rfl).2 e.ge))
  have g0 : 0 < actN N LTerm.gen 0 := by
    have pos : 0 < N := zero_le.trans_lt h'
    have move := actN_moves (a := LTerm.gen) (gen.symm ▸ pos)
    rwa [gen] at move
  let s := sigN N (uL k)
  have s_lt (i : ℕ) (hi : i ≤ s) : i < actN N LTerm.gen i := by
    induction i with
    | zero => exact g0
    | succ i ih =>
      have hlow := (actN_mono N LTerm.gen (show i ≤ s by omega)).trans_lt h'
      have one := step_strict_before_cap hlow
      have two := ih (by omega)
      omega
  exact s_lt s le_rfl

theorem uL_zero_next {N k : ℕ} (h : evalL N (uL k) = 2^N) :
    evalL N (uL (k+1)) = 2^N := by
  change value (2^N) (evalL N LTerm.gen) (evalL N (uL k)) = _
  obtain ⟨ap,ab⟩ := evalL_range N LTerm.gen
  rw [h]
  exact dyadic_top N _ ap ab

theorem uL_nonzero_earlier {N k l : ℕ} (kl : k ≤ l)
    (h : evalL N (uL l) ≠ 2^N) : evalL N (uL k) ≠ 2^N := by
  induction kl with
  | refl => exact h
  | step _ ih => exact ih (fun z => h (uL_zero_next z))

/-- A single certified level for u_l orders the whole literal rail up
through l, with every point still strictly below the saturation level. -/
theorem finite_generator_rail {N l : ℕ} (h : evalL N (uL l) ≠ 2^N) :
    (∀ k ≤ l, sigN N (uL k) < N) ∧
    (∀ k j, k < j → j ≤ l → sigN N (uL k) < sigN N (uL j)) := by
  constructor
  · intro k kl
    exact lt_of_le_of_ne (sigN_le N _) (fun e =>
      (uL_nonzero_earlier kl h) ((sigN_zero _ le_rfl).2 e.ge))
  · intro k j kj
    induction kj with
    | refl =>
      intro hj
      exact uL_finite_strict (uL_nonzero_earlier hj h)
    | step _ ih =>
      intro hj
      exact (ih (Nat.le_of_succ_le hj)).trans (uL_finite_strict (uL_nonzero_earlier hj h))

/-- Active right application at one fixed table level decreases its
reverse depth. It is the exact local descent, not a claim that moving
to another level or restarting at a larger cap preserves this key. -/
theorem active_application_depth {N : ℕ} {a b : LTerm}
    (active : evalL N a ≠ 2^N) :
    2^N - evalL N (.dot a b) < 2^N - evalL N a := by
  obtain ⟨ap,ab⟩ := evalL_range N a
  obtain ⟨bp,bb⟩ := evalL_range N b
  obtain ⟨vp,vb,strict⟩ := value_range ap ab bp bb
  have hi := strict (lt_of_le_of_ne ab active)
  change 2^N - value (2^N) (evalL N a) (evalL N b) < _
  omega

end LogicUnity.CrossRepo.AppFiniteCriticalAction

#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.sigN_project
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.sigN_agrees
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.actN_app
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.step_strict_before_cap
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.actN_fix
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.sigN_at_table
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.actN_critical_iff
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.uL_finite_strict
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.finite_generator_rail
#print axioms LogicUnity.CrossRepo.AppFiniteCriticalAction.active_application_depth

