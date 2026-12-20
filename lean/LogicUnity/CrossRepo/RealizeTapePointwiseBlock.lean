import LogicUnity.CrossRepo.RealizeTapePointwiseSharp
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide

/-!
# The obstruction has an unconditional lower bound of 256

More precisely, let p be the largest multiple of 16 below or equal
to the first address. The last address is at least p+256. Equality
forces the fifth address to equal p+16. A fifth address strictly
below p+16 forces the two initial addresses to be p and p+1.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open AppFiniteCriticalAction RealizeFiniteOrbits
open AppSingleLevelQiEvaluator (finite_gap)

variable {p c x y z w t n N : ℕ} {xs : List ℕ}

theorem Slide.cost (s : Slide p (2^n)) (r : Returns (2^n) 1) (l : p < c)
    (u : c < p+2^n) (b : p+2^n ≤ x) (v : x < y) (a : Triple c x y) :
    p + 2^n * 2^n + (x - (p+2^n)) ≤ y := by
  obtain ⟨f,k,_,d⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp a
  have e := s.square r f (k.trans_lt u) ((actN_fix (l.trans_eq k.symm)).trans_lt (l.trans u))
    ((actN_mono _ _ b).trans_lt (d.trans_lt (Nat.lt_succ_self _)))
  have g := finite_gap f b (d.trans_lt (Nat.lt_succ_self _))
  omega

theorem Slide.double_cost (s : Slide p (2^n))
    (u : c < p+2^n) (b : p+2^n ≤ x) (v : x < y) (a : Triple c x y) :
    p + 2 * 2^n + (x - (p+2^n)) ≤ y := by
  obtain ⟨f,k,_,d⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp a
  have e := (s.returns (returns_pow n) le_rfl).relative f (k.trans_lt u)
    ((actN_mono _ _ b).trans_lt (d.trans_lt (Nat.lt_succ_self _)))
  have g := finite_gap f b (d.trans_lt (Nat.lt_succ_self _))
  omega

namespace Counter

theorem gain : Gain tape 1 64 :=
  (base_gain.double base_valid).square RealizeOrbitSeparation.valid

/-- The translated bad region for an unlabelled last triple. -/
theorem intermediate (s : Slide p 16) (a : Triple (p+1) w t)
    (l : p+8 ≤ w) (u : w < p+16) (b : w < t) : p+256 < t := by
  let N := t+1
  have tn : t < N := Nat.lt_succ_self _
  obtain ⟨f,c,v,r⟩ := (triple_iff (by omega : p+1 < N) (by omega) tn).mp a
  obtain ⟨j,j₀,j₁,j₃⟩ := (s.restrict (by decide : 8 ≤ 16)).generator (by omega : p+8 < N)
  have fp : actN N f p = p := actN_fix (by omega)
  let F := f.dot j
  have first : actN N F p = w := by
    have h := actN_app N f j p
    rwa [fp,j₀,v] at h
  have next : actN N F w = actN N f (p+2) := by
    have h := actN_app N f j (p+1)
    rwa [v,j₁] at h
  have last : actN N F (actN N f (p+3)) ≤ t := by
    rw [show F = f.dot j from rfl,actN_app,j₃]
    exact (actN_mono N f l).trans_eq r
  have a₂ := (actN_mono N f (by omega : p+2 ≤ w)).trans_lt (r.trans_lt tn)
  have d := finite_gap F (by omega : p ≤ w) (next.trans_lt a₂)
  have g := actN_strict_active (by omega : p+2 < p+3) a₂
  have h : p+16 < actN N f (p+3) := by omega
  have e := (actN_strict_active h ((actN_mono N F h.le).trans_lt (last.trans_lt tn))).trans_le last
  have k : sigN N F < p+16 := by
    by_contra! q
    have := actN_fix (by omega : p < sigN N F)
    omega
  exact lt_of_le_of_lt (s.square (n:=4) (returns_sixteen Four.jump)
    F k (first.trans_lt u) (e.trans tn)) e

private theorem prefix_bounds (h : Admitted tape [c,x,y,z,w,t]) :
    c < x ∧ x < y ∧ y < z ∧ z < w ∧ w < t ∧ 2*x ≤ c+y ∧ 2*y ≤ c+z ∧
      2*z ≤ c+w ∧ Triple c x y ∧ Triple c z w ∧ Triple x w t := by
  have a : Admitted RealizeOrbitSeparation.tape [c,x,y,z,w] :=
    take_admitted h RealizeOrbitSeparation.valid
      (show RealizeOrbitSeparation.tape <+: tape from ⟨[([1,4,5],1)],rfl⟩)
  have o := h.sorted
  simp at o
  obtain ⟨f,b,d,e⟩ := RealizeOrbitSeparation.bounds a
  exact ⟨f,by omega,by omega,by omega,by omega,b,d,e,
    h.rows ([0,1,2],1) (by decide),h.rows ([0,3,4],1) (by decide),
    h.rows ([1,4,5],1) (by decide)⟩

theorem block (s : Slide p 16) (l : p ≤ c) (r : c < p+16)
    (h : Admitted tape [c,x,y,z,w,t]) :
    p+256 ≤ t ∧ (t = p+256 → w = p+16) ∧
      (w < p+16 → c = p ∧ x = p+1 ∧ p+256 < t) := by
  obtain ⟨cx,xy,yz,zw,wt,b,d,e,a₀,a₁,a₂⟩ := prefix_bounds h
  have k := returns_sixteen Four.jump
  rcases lt_or_ge x (p+16) with u|u
  · rcases lt_or_ge w (p+16) with m|m
    · have w₀ : c+8 ≤ w := by omega
      have z₀ : z < p+8 := by
        by_contra! g
        have q := (s.restrict (by decide : 2^3 ≤ 16)).double_cost (n:=3)
          (by omega) g zw a₁
        norm_num at q
        omega
      have eq : c = p := by
        by_contra! q
        have a := (s.restrict (by decide : 2^2 ≤ 16)).cost (n:=2)
          returns_four (by omega) (by omega) (by omega) zw a₁
        norm_num at a
        omega
      have v : x = p+1 := by omega
      subst x
      have o := intermediate s a₂ (by omega) m wt
      exact ⟨o.le,by omega,fun _ => ⟨eq,rfl,o⟩⟩
    have a := s.cost (n:=4) k (by omega) u m wt a₂
    norm_num at a
    omega
  have k' : p+256 < t := by
    rcases l.eq_or_lt with rfl|v
    · have g := gain _ h
      change 64 * (x-p) ≤ t-p at g
      omega
    have g := s.cost (n:=4) k v r u xy a₀
    norm_num at g
    omega
  omega

theorem bound (h : Admitted tape xs) :
    256 ≤ last xs ∧ (last xs = 256 → read xs 4 = 16) ∧
      (read xs 4 < 16 → read xs 0 = 0 ∧ read xs 1 = 1 ∧ 256 < last xs) := by
  have l : xs.length = 6 := h.length
  rcases xs with _|⟨c,_|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨t,_|⟨q,qs⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  let p := c/16*16
  have r : Slide p 16 := Slide.mul (c/16) 4
  have u := block r (by unfold p;omega : p ≤ c) (by unfold p;omega) h
  change 256 ≤ t ∧ (t = 256 → w = 16) ∧ (w < 16 → c = 0 ∧ x = 1 ∧ 256 < t)
  have f : c < w := read_lt h.sorted (by decide : 0 < 4) (by simp)
  unfold p at u
  omega

theorem below_iff :
    (∃ xs, Admitted tape xs ∧ read xs 4 < 16) ↔
      ∃ w t, 8 ≤ w ∧ w < 16 ∧ w < t ∧ Triple 1 w t := by
  constructor
  · rintro ⟨xs,h,m⟩
    obtain ⟨_,d,_⟩ := (bound h).2.2 m
    have a : Triple (read xs 1) (read xs 4) (read xs 5) :=
      h.rows ([1,4,5],1) (by decide)
    rw [d] at a
    exact ⟨_,_,(fifth h).1,m,read_lt h.sorted (by decide) (by rw [h.length];decide),a⟩
  · rintro ⟨w,t,l,u,d,a⟩
    exact ⟨_,chart l d a,u⟩

end Counter

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.cost
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.intermediate
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.block
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.bound
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.below_iff
