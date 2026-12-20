import LogicUnity.CrossRepo.RealizeTapePointwiseDescent

/-!
# Transporting the doubling and square bounds to aligned intervals

A block of length 2^n, including both endpoints, can be moved
to any multiple of 2^n by one finite critical action. Thus
the same chains ending at the right endpoint exist with all
positions translated. The resulting barriers are local in the
start and impose no global totality assumptions.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeFiniteOrbits
open AppSingleLevelQiEvaluator (finite_gap)

variable {p q x y c i n k N : ℕ} {f : LTerm}

def Slide (p n : ℕ) : Prop :=
  ∀ N, p+n < N → ∃ f, ∀ i ≤ n, actN N f i = p+i

theorem Slide.zero (n : ℕ) : Slide 0 n := by
  intro N b
  obtain ⟨f,h,_⟩ := finite_pair (Nat.lt_succ_self N) (Nat.lt_succ_self (N+1))
  have v : sigN N f = N := by rw [sigN_project (by omega : N ≤ N+2),h,min_self]
  exact ⟨f,fun _ u => by rw [actN_fix (by omega : _ < sigN N f),Nat.zero_add]⟩

theorem Slide.restrict (s : Slide p n) (h : q ≤ n) : Slide p q := by
  intro N b
  obtain ⟨f,d⟩ := s (N+p+n+1) (by omega)
  refine ⟨f,fun i l => ?_⟩
  rw [actN_project (by omega : N ≤ N+p+n+1),d i (by omega),min_eq_right (by omega)]

theorem Slide.add (s : Slide p (q+n)) (t : Slide q n) : Slide (p+q) n := by
  intro N b
  obtain ⟨f,d⟩ := s N (by omega)
  obtain ⟨g,e⟩ := t N (by omega)
  obtain ⟨w,h⟩ := exact_composite N f g
  refine ⟨w,fun i l => ?_⟩
  rw [h i (by omega),e i l,d (q+i) (by omega),Nat.add_assoc]

theorem Slide.pow (n : ℕ) : Slide (2^n) (2^n) := by
  intro N b
  have l : 2*2^n+1 ≤ N := by omega
  obtain ⟨_,a,d⟩ := (returns_pow n).actions
  refine ⟨jumpWord (2^n),fun i h => ?_⟩
  have v := shift_interval a d (Nat.lt_succ_self _) h
  rw [actN_project l] at v
  omega

theorem Slide.mul (k n : ℕ) : Slide (k * 2^n) (2^n) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|p
    · rw [Nat.zero_mul];exact .zero _
    have u := ih (k/2) (by omega) (n+1)
    have e : 2^n + 2^n = 2^(n+1) := by rw [pow_succ,Nat.mul_two]
    rcases show k = k/2*2 ∨ k = k/2*2+1 by omega with l|l
    · rw [show k * 2^n = k/2*2^(n+1) by
        conv_lhs => lhs;rw [l]
        ring]
      exact u.restrict (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · rw [show k * 2^n = k/2*2^(n+1)+2^n by
        conv_lhs => lhs;rw [l]
        ring]
      exact (u.restrict e.le).add (.pow n)

theorem Slide.divides (h : 2^n ∣ p) : Slide p (2^n) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.mul_comm]
  exact .mul k n

theorem Slide.triple (s : Slide p n) (t : Triple c x y)
    (d : c < x) (e : x < y) (u : y ≤ n) : Triple (p+c) (p+x) (p+y) := by
  obtain ⟨f,h⟩ := s _ (Nat.lt_succ_self _)
  have v := t.transport d e (by omega : y < p+n+1) ((h y u).trans_lt (by omega))
  rwa [h _ (by omega),h _ (by omega),h _ u] at v

theorem Slide.returns (s : Slide p n) (t : Returns y c) (u : y ≤ n) :
    Returns (p+y) (p+c) := by
  obtain ⟨f,h⟩ := s _ (Nat.lt_succ_self _)
  have a := t.lt
  have v := t.transport (by omega : y < p+n+1) ((h y u).trans_lt (by omega)) (by
    rw [h _ (by omega),h _ u]
    omega)
  rwa [h c (by omega),h _ u] at v

theorem Slide.generator (s : Slide p 8) (b : p+8 < N) :
    ∃ g, actN N g p = p+1 ∧ actN N g (p+1) = p+2 ∧
      actN N g (p+3) = p+8 := by
  obtain ⟨f,h⟩ := s _ b
  obtain ⟨_,a,d,_,r⟩ := generator_small (by omega : 9 ≤ N)
  refine ⟨.dot f .gen,?_,?_,?_⟩
  · have v := actN_app N f .gen 0
    rw [h 0 (by decide),a,h 1 (by decide)] at v
    exact v
  · have v := actN_app N f .gen 1
    rwa [h 1 (by decide),d,h 2 (by decide)] at v
  · have v := actN_app N f .gen 3
    rwa [h 3 (by decide),r,h 8 le_rfl] at v

theorem Returns.relative (h : Returns y c) (f : LTerm)
    (d : sigN N f < y) (v : actN N f y < N) : 2*y ≤ c + actN N f y := by
  have b : y < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  rcases lt_or_ge (actN N f c) y with l|l
  · obtain ⟨g,u,w⟩ := h.descend b d l
    have r := h.relative (.dot f g) u (w.trans_lt v)
    omega
  have := finite_gap f h.lt.le v
  omega
termination_by 2^y - evalL y f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp d.not_ge

theorem Slide.stretch (s : Slide p (2^n))
    (l : p + q ≤ actN N f (p+1)) (a : actN N f p = p)
    (v : actN N f (p+2^n) < N) :
    p + 2^n*q ≤ actN N f (p+2^n) := by
  induction n with
  | zero => simpa using l
  | succ n ih =>
    have t := s.triple (jump_pow n) (Nat.two_pow_pos _) (Nat.pow_lt_pow_right
      (by decide) (Nat.lt_succ_self _)) le_rfl
    have b : p + 2^(n+1) < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
    have u := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self n)
    have k : actN N f (p+2^n) < N := (actN_mono N _ (by omega :
      p + 2^n ≤ p + 2^(n+1))).trans_lt v
    have z := t.transport (by omega) (by omega) b v
    rw [Nat.add_zero,a] at z
    have m := RealizeTapeGaps.triple (a.symm.trans_lt
      (actN_strict_active (by omega) (a.trans_lt (by omega : p < N)))) z
    have r := ih (s.restrict u.le) k
    conv_lhs => rw [pow_succ,Nat.mul_right_comm]
    omega

/-- Once a translated return chain starts one step above the
left endpoint, a mover with small initial image incurs a square. -/
theorem Slide.square (s : Slide p (2^n)) (r : Returns (2^n) 1)
    (f : LTerm) (u : sigN N f < p+2^n) (l : actN N f p < p+2^n)
    (v : actN N f (p+2^n) < N) : p + 2^n*2^n ≤ actN N f (p+2^n) := by
  have b : p+2^n < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  have ge := RealizeFiniteObservers.ge f (le_trans (Nat.le_add_right p _) b.le)
  by_cases e : actN N f p = p ∧ p+2^n ≤ actN N f (p+1)
  · exact s.stretch e.2 e.1 v
  have step : ∃ g, sigN N (.dot f g) < p+2^n ∧ p < sigN N (.dot f g) ∧
      actN N (.dot f g) (p+2^n) ≤ actN N f (p+2^n) := by
    rcases lt_or_ge (actN N f (p+1)) (p+2^n) with d|d
    · obtain ⟨i,j,h,i',j',a,c,t⟩ := (s.returns r le_rfl).cross b u d
      obtain ⟨g,gc,_,gy⟩ := (triple_iff (by omega) (by omega) b).mp t
      have m : sigN N (.dot f g) = actN N f i := by rw [sigN_app,gc]
      have q := actN_strict_active (by omega : p < i) (l.trans b)
      exact ⟨g,m.trans_lt a,by omega,(actN_mono N _ c).trans_eq (by rw [actN_app,gy])⟩
    have t := s.triple ((jump_pow 0).raise (by decide) (by decide) r.lt) (by decide) r.lt le_rfl
    obtain ⟨g,gc,_,gy⟩ := (triple_iff (by omega) (by omega) b).mp t
    rw [Nat.add_zero] at gc
    rw [pow_zero] at gy
    have m : sigN N (.dot f g) = actN N f p := by rw [sigN_app,gc]
    exact ⟨g,m.trans_lt l,by omega,(actN_mono N _ d).trans_eq (by rw [actN_app,gy])⟩
  obtain ⟨g,d,t,w⟩ := step
  exact (s.square r (.dot f g) d ((actN_fix t).trans_lt (by omega)) (w.trans_lt v)).trans w
termination_by 2^(p+2^n) - evalL (p+2^n) f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp u.not_ge

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.mul
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.returns
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.relative
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.square
