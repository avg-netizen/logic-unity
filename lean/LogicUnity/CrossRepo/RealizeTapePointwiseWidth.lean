import LogicUnity.CrossRepo.RealizeTapePointwiseSlide

/-!
# Period bounds under projection and composition

We write a width bound at exponent q as a hit of the last column
value at column 2^q. Under one lift the exponent grows by at most
one. Taking a proper successor inside a monogenic image decreases
the width bound on its predecessor.

These are preparations for the block argument of Dougherty, *Critical
points in an algebra of elementary embeddings, II*, Section 4,
https://arxiv.org/pdf/math/9503204#page=12.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Width

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {m n p q a b i j k r d : ℕ}

abbrev cell (m a b : ℕ) := value (2^m) a b
abbrev red (m a : ℕ) := PositiveResidue (2^m) a

def In (m a : ℕ) : Prop := 0 < a ∧ a ≤ 2^m

def Hit (m a q : ℕ) : Prop := cell m a (2^q) = 2^m

theorem In.mono (h : In m a) (l : m ≤ n) : In n a :=
  ⟨h.1,h.2.trans (Nat.pow_le_pow_right (by decide) l)⟩

theorem In.mul (h : In m a) (e : In m b) : In m (cell m a b) :=
  ⟨(value_range h.1 h.2 e.1 e.2).1,(value_range h.1 h.2 e.1 e.2).2.1⟩

theorem In.lt (h : In m a) (e : In m b) (v : a < 2^m) : a < cell m a b :=
  (value_range h.1 h.2 e.1 e.2).2.2 v

theorem In.pow (l : p ≤ m) : In m (2^p) :=
  ⟨Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) l⟩

theorem In.one (m : ℕ) : In m 1 := ⟨Nat.one_pos,Nat.one_le_two_pow⟩

theorem In.res (m a : ℕ) : In m (red m a) :=
  ⟨positiveResidue_pos _ _,positiveResidue_le (Nat.two_pow_pos _) _⟩

theorem In.fix (h : In m a) : red m a = a := positiveResidue_identity h.1 h.2

theorem red_eq (u : 0 < a) (v : 0 < b) (h : a ≡ b [MOD 2^m]) : red m a = red m b :=
  congrArg (· + 1) (show (a-1) % 2^m = (b-1) % 2^m from Nat.ModEq.sub_right u v h)

theorem red_mod (m : ℕ) (u : 0 < a) : red m a ≡ a [MOD 2^m] := by
  have d : (a-1) % 2^m ≡ a-1 [MOD 2^m] := Nat.mod_mod _ _
  exact (d.add_right 1).trans (Nat.sub_add_cancel u ▸ Nat.ModEq.refl _)

theorem In.mod_eq (u : In m a) (v : In m b) (h : a ≡ b [MOD 2^m]) : a = b :=
  u.fix.symm.trans ((red_eq u.1 v.1 h).trans v.fix)

theorem reduce (l : m ≤ n) (u : In n a) (v : In n b) :
    red m (cell n a b) = cell m (red m a) (red m b) :=
  dyadic_projection m (pow_dvd_pow 2 l) _ _ u.1 u.2 v.1 v.2

theorem ld (u : In m a) (v : In m b) (w : In m i) :
    cell m a (cell m b i) = cell m (cell m a b) (cell m a i) := by
  have h := dyadicLD m (shiftWord (a-1)) (shiftWord (b-1)) (shiftWord (i-1))
  simp only [evalL,numeral_at u.1 u.2,numeral_at v.1 v.2,numeral_at w.1 w.2] at h
  exact h

theorem pred (u : In m a) (v : In m b) (w : In m i) (l : a < 2^m) (e : 1 < b) :
    cell m (cell m a b - 1) i = cell m a (cell m (b-1) i) := by
  open RealizeLaverLimit in
    have h := congrArg (fun z : Point => z.val m)
      (comp_app (word (shiftWord (a-1))) (word (shiftWord (b-1-1))) (word (shiftWord (i-1))))
    change value (2^m) (RealizeQiComparison.prev m
      (value (2^m) (evalL m (shiftWord (a-1)))
        (value (2^m) (evalL m (shiftWord (b-1-1))) 1)))
      (evalL m (shiftWord (i-1))) =
        value (2^m) (evalL m (shiftWord (a-1))) (value (2^m)
          (evalL m (shiftWord (b-1-1))) (evalL m (shiftWord (i-1)))) at h
    have t := v.2
    have f := u.lt v l
    have g : value (2^m) a b ≠ 1 := by change cell m a b ≠ 1;have := u.1;omega
    rw [numeral_at u.1 u.2,numeral_at (by omega : 0 < b-1) (by omega),
      numeral_at w.1 w.2,(value_source _).first (by omega) (by omega),
      Nat.sub_add_cancel v.1,RealizeQiComparison.prev,if_neg g] at h
    exact h

theorem Hit.period (h : Hit m a q) (u : In m a) (v : In m b) :
    cell m a b = cell m a (red q b) := by
  rcases u.2.eq_or_lt with rfl|l
  · by_cases e : m ≤ q
    · rw [(v.mono e).fix]
    have s := Nat.pow_lt_pow_right (a:=2) (by decide) (lt_of_not_ge e)
    exact False.elim (s.ne (((value_source _).top (Nat.two_pow_pos q) s.le).symm.trans h))
  exact (value_source _).period_mod u.1 l (Nat.two_pow_pos _) h v.1 v.2

theorem Hit.hit (h : Hit m a q) (u : In m a) (v : In m b) (d : 2^q ∣ b) :
    cell m a b = 2^m := by
  rw [h.period u v,(show red q b = 2^q from
    (positiveResidue_top_iff (Nat.two_pow_pos _) v.1).mpr d)]
  exact h

theorem Hit.project (h : Hit n a q) (l : m ≤ n) (d : q ≤ m)
    (u : In n a) : Hit m (red m a) q := by
  have r := reduce l u ((In.pow d).mono l)
  rw [(In.pow d).fix,h,show red m (2^n) = 2^m from
    (positiveResidue_top_iff (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mpr (pow_dvd_pow 2 l)] at r
  exact r.symm

theorem hit_iff (l : q ≤ m) (u : In m a) :
    Hit m a q ↔ actN m (shiftWord (a-1)) q = m := by
  let f := shiftWord (a-1)
  have e : evalL m (.dot f (dyadic q)) = cell m a (2^q) := by
    change value (2^m) (evalL m f) (evalL m (dyadic q)) = _
    unfold f
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (In.pow l).2,numeral_at u.1 u.2]
  have r := sigN_zero (.dot f (dyadic q)) (le_refl m)
  rw [e] at r
  exact r.trans ⟨fun d => le_antisymm (sigN_le _ _) d,fun d => d.ge⟩

theorem Hit.lift (h : Hit m (red m a) (q-1)) (l : q ≤ m) (d : 0 < q)
    (u : In (m+1) a) : Hit (m+1) a q := by
  have r := (hit_iff (by omega : q-1 ≤ m) (In.res m a)).mp h
  have e := AppMovingObserver.evalL_residue (Nat.le_succ m) (shiftWord (a-1))
  rw [numeral_at u.1 u.2] at e
  have t : actN m (shiftWord (a-1)) (q-1) = m := by
    have k : evalL m (shiftWord (a-1)) = evalL m (shiftWord (red m a-1)) :=
      e.symm.trans (numeral_at (In.res m a).1 (In.res m a).2).symm
    rw [actN,RealizeRowSolver.sig_eq (show evalL m (.dot (shiftWord (a-1)) (dyadic (q-1))) =
      evalL m (.dot (shiftWord (red m a-1)) (dyadic (q-1))) by simp only [evalL,k])]
    exact r
  rw [actN_project (by omega : m ≤ m+1)] at t
  apply (hit_iff (by omega) u).mpr
  have a' := actN_mono (m+1) (shiftWord (a-1)) (by omega : q-1 ≤ q)
  have b := sigN_le (m+1) (.dot (shiftWord (a-1)) (dyadic q))
  change actN (m+1) (shiftWord (a-1)) q ≤ m+1 at b
  by_contra! k
  have z := actN_strict_active (a:=shiftWord (a-1)) (by omega : q-1 < q)
    (by omega : actN (m+1) (shiftWord (a-1)) (q-1) < m+1)
  omega

theorem hit_before (l : a < 2^m) (p : 0 < m) (u : In m a) : Hit m a (m-1) := by
  apply (hit_iff (by omega) u).mpr
  have d : sigN m (shiftWord (a-1)) < m := by
    apply lt_of_not_ge
    rw [←sigN_zero _ le_rfl,numeral_at u.1 u.2]
    exact l.ne
  have r := AppFiniteSourceSupply.moves_active (show sigN m (shiftWord (a-1)) ≤ m-1 by omega)
    (by omega)
  have b := sigN_le m (.dot (shiftWord (a-1)) (dyadic (m-1)))
  change actN m (shiftWord (a-1)) (m-1) ≤ m at b
  omega

theorem Hit.smaller (h : Hit m a q) (l : q ≤ m) (p : 0 < q) (u : In m a) (e : a < 2^m)
    (v : In q i) (r : 1 < i) : Hit m (cell m a i - 1) (q-1) := by
  have w : In q (i-1) := ⟨by omega,(Nat.sub_le ..).trans v.2⟩
  have g := hit_before (by have := v.2;omega : i-1 < 2^q) p w
  have s := In.pow (by omega : q-1 ≤ q)
  have d := reduce l (w.mono l) (s.mono l)
  rw [w.fix,s.fix,g] at d
  have k := (w.mono l).mul (s.mono l)
  have t := (positiveResidue_top_iff (Nat.two_pow_pos _) k.1).mp d
  rw [Hit,pred u (v.mono l) (s.mono l) e r]
  exact h.hit u k t

end LogicUnity.CrossRepo.RealizeTapePointwise.Width

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.pred
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Hit.smaller
