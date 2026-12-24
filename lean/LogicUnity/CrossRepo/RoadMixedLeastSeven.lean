import LogicUnity.CrossRepo.RoadMixedLeastSix

/-!
# The seed: place 7 of a least chart, given place 6

Places are counted from 1, so the chart is x₀, …, x₉ and place 7 is x₆. Behind [0,1,2,4,256,t] a word with critical index 4 that sends 4 to 256, 256 to t and t to s is written `Quad 4 256 t s`.

* **`seven_iff`**: behind [0,1,2,4,256,t] a seventh number s passes exactly if `Quad 4 256 t s`. No hypothesis. The other rows that speak of place 7 ask nothing more.
* **`quad_raise`**, **`seven_set`**: with s every larger number passes; under `Leveled`, if t is possible at place 6, the possible s are exactly those from a least value w on.
* **`gain_seven_least`**: under `Leveled`, a least chart of the seed begins [0,1,2,4,256,v,w]: v the least t with `Triple 4 256 t`, w the least s with `Quad 4 256 v s`; and then w ≤ s for *every* t and s with `Quad 4 256 t s`.
* **`no_least_of_smaller`**: so if some larger t at place 6 allows an s < w at place 7, the seed has no least chart. **`window`**: such a t lies strictly between v and w.
* **`seven_least_iff`**: among the beginnings [0,1,2,4,256,t,s] there is a least one exactly if there is no such t.

Not decided: whether there is such a t. Not claimed: values of v or w, that the seed has a least chart, or that it has none. Places 8 to 10 are not treated.
-/

namespace LogicUnity.CrossRepo.RoadMixedLeastSeven

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix
open AppDyadicCritical (Leveled)

variable {a b s s' t v w : ℕ} {ys : List ℕ}

/-! ## The word that place 7 asks for -/

theorem quad_triple (h : Quad a b t s) (ts : t < s) (bt : b < t) (ab : a < b) : Triple a b t := by
  obtain ⟨N,g,l,c,g₀,g₁,_⟩ := h
  exact (triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨g,c,g₀,g₁⟩

/-- The numbers of such a word increase. -/
theorem quad_lt (h : Quad 4 256 t s) : 256 < t ∧ t < s := by
  obtain ⟨N,g,l,c,g₀,g₁,g₂⟩ := h
  have b : 256 < N := by
    by_contra q
    have := actN_mono N g (show N ≤ 256 by omega)
    rw [actN_cap,g₁] at this
    have := actN_mono N g this
    rw [actN_cap,g₂] at this
    omega
  have t₁ : 256 < t := by
    have := actN_strict_active (N:=N) (a:=g) (show 4 < 256 by decide) (by rw [g₀]; exact b)
    rwa [g₀,g₁] at this
  have t₂ : t < N := by
    by_contra q
    have := actN_mono N g (show N ≤ t by omega)
    rw [actN_cap,g₂] at this
    omega
  have := actN_strict_active (N:=N) (a:=g) t₁ (by rw [g₁]; exact t₂)
  rw [g₁,g₂] at this
  exact ⟨t₁,this⟩

theorem quad_six (h : Quad 4 256 t s) : Triple 4 256 t :=
  quad_triple h (quad_lt h).2 (quad_lt h).1 (by decide)

/-- **With s every larger number is possible.** -/
theorem quad_raise (h : Quad 4 256 t s) (l : s ≤ s') : Quad 4 256 t s' := by
  rcases l.eq_or_lt with rfl|l
  · exact h
  obtain ⟨u,o⟩ := quad_lt h
  obtain ⟨f,c,e⟩ := finite_pair l (show s' < s'+1 by omega)
  have q := (h.level (K:=s'+1) (by omega)).push (f:=f) (r:=t) (r':=s') (actN_fix (by omega)) (actN_fix (by omega)) (actN_fix (by omega)) e
  exact q.quad (Nat.lt_succ_self _)

theorem quad_pass : Quad 4 256 t s ↔ Pass [4,256,t,s] 1 := by
  constructor
  · intro h
    obtain ⟨u,o⟩ := quad_lt h
    obtain ⟨g,c,g₀,g₁,g₂⟩ := h.level (show s < s+1 by omega)
    refine .inr ((witness_at (N:=s+1) (by simp; omega) _).mpr ⟨g,⟨by simp,c⟩,?_⟩)
    intro i l
    simp only [List.length_cons,List.length_nil] at l
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · exact g₀
    · exact g₁
    · exact g₂
  · intro h
    obtain ⟨N,hN⟩ : ∃ N, N = t+s+257 := ⟨_,rfl⟩
    obtain ⟨g,⟨_,c⟩,r⟩ := (witness_at (N:=N) (by simp; omega) _).mp (h.resolve_left (by simp))
    exact ⟨N,g,by omega,c,r 0 (by simp),r 1 (by simp),r 2 (by simp)⟩

/-- **Place 7 behind [0,1,2,4,256,t] asks for one word 4 ↦ 256 ↦ t ↦ s.** -/
theorem seven_iff : Project BOGainLimit.gainLimit [0,1,2,4,256,t,s] ↔ Quad 4 256 t s := by
  constructor
  · intro h
    have r := h.rows ([3,4,5,6],1) (by rw [gain_rows]; simp)
    exact quad_pass.mpr r
  · intro h
    obtain ⟨u,o⟩ := quad_lt h
    have six : Project BOGainLimit.gainLimit [0,1,2,4,256,t] := six_iff.mpr (quad_six h)
    refine ⟨six.valid,by rw [gain_rows]; simp,by simp; omega,?_⟩
    intro r m
    have old := six.rows r m
    rw [gain_rows] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact old
    · exact old
    · exact old
    · exact old
    · exact quad_pass.mp h
    · change Pass [4,256,t,s] 2
      obtain ⟨g,c,g₀,g₁,g₂⟩ := h.level (show s < s+1 by omega)
      obtain ⟨W,p⟩ := exact_composite (s+1) g g
      have p₀ : actN (s+1) W 4 = t := by rw [p _ (by omega),g₀,g₁]
      have p₁ : actN (s+1) W 256 = s := by rw [p _ (by omega),g₁,g₂]
      have low : ∀ i < 4, actN (s+1) W i = i := fun i l => by
        have f : actN (s+1) g i = i := actN_fix (by omega)
        rw [p _ (by omega),f,f]
      have sg : sigN (s+1) W = 4 := by
        have k : sigN (s+1) W ≤ 4 := by
          by_contra q
          have := actN_fix (N:=s+1) (a:=W) (k:=4) (by omega)
          omega
        have m := actN_moves (N:=s+1) (a:=W) (by omega)
        by_contra q
        have := low _ (by omega : sigN (s+1) W < 4)
        omega
      refine .inr ((witness_at (N:=s+1) (by simp; omega) _).mpr ⟨W,⟨by simp,sg⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · exact p₀
      · exact p₁
    · change Pass [t,s] 1
      obtain ⟨a,b⟩ := pair_actions o (Nat.lt_succ_self s)
      refine .inr ((witness_at (N:=s+1) (by simp; omega) _).mpr ⟨_,⟨by simp,a⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      obtain rfl : i = 0 := by omega
      exact b
    · change Pass [0,1,2,s] 3
      obtain ⟨a,b⟩ := pair_actions (show 0 < s by omega) (Nat.lt_succ_self s)
      refine .inr ((witness_at (N:=s+1) (by simp; omega) _).mpr ⟨_,⟨by simp,a⟩,?_⟩)
      intro i l
      simp only [List.length_cons,List.length_nil] at l
      obtain rfl : i = 0 := by omega
      exact b

/-! ## The least value at place 7 -/

section
variable (H : Leveled)
include H

/-- If t is possible at place 6, some s is possible at place 7, and there is a least one. -/
theorem quad_least (h : Triple 4 256 t) : ∃ w, Quad 4 256 t w ∧ ∀ s, Quad 4 256 t s → w ≤ s := by
  classical
  obtain ⟨N,k⟩ := (six_iff.mpr h).next H (by rw [gain_rows]; simp)
  have e : ∃ s, Quad 4 256 t s := ⟨N,seven_iff.mp (k N le_rfl)⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun s q => Nat.find_min' e q⟩

/-- **The possible numbers at place 7 are exactly those from a least one on.** -/
theorem seven_set (h : Triple 4 256 t) :
    ∃ w, ∀ s, Project BOGainLimit.gainLimit [0,1,2,4,256,t,s] ↔ w ≤ s := by
  obtain ⟨w,q,m⟩ := quad_least H h
  exact ⟨w,fun s => seven_iff.trans ⟨m s,quad_raise q⟩⟩

/-- **Place 7 of a least chart of the seed.** The part on every t is where place 6 and place 7 meet. -/
theorem gain_seven_least (l : Least BOGainLimit.gainLimit ys) :
    ∃ v w, ys.take 7 = [0,1,2,4,256,v,w] ∧
      Triple 4 256 v ∧ (∀ t, Triple 4 256 t → v ≤ t) ∧
      Quad 4 256 v w ∧ (∀ s, Quad 4 256 v s → w ≤ s) ∧ (∀ t s, Quad 4 256 t s → w ≤ s) ∧
      RealizeTapePointwise.tower (C2 16) ≤ w ∧
      ∀ zs, Admitted BOGainLimit.gainLimit zs → w ≤ RealizeTapeRecognition.read zs 6 := by
  obtain ⟨v,six,tv,mv,_,_⟩ := gain_six H l
  have len : ys.length = 10 := l.1.length
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨w,qs⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at six
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six
  have q : Quad 4 256 f w := seven_iff.mp (restrict l.1 ⟨qs,rfl⟩)
  have all : ∀ t s, Quad 4 256 t s → w ≤ s := fun t s h => by
    obtain ⟨zs,a,ws,rfl⟩ := (seven_iff.mpr h).extend H
    have := l.2 _ a
    simp only [List.cons_append,List.forall₂_cons] at this
    exact this.2.2.2.2.2.2.1
  refine ⟨f,w,rfl,tv,mv,q,all f,all,?_,fun zs a => ?_⟩
  · rcases qs with _|⟨x,_|⟨y,_|⟨z,_|⟨r,qs⟩⟩⟩⟩ <;> simp at len
    have k := gain_seven l.1
    rwa [Nat.zero_add] at k
  · exact (pointwise_iff (l.1.length.trans a.length.symm)).mp (l.2 zs a) 6 (by simp)

/-- **The obstacle**: if some t at place 6 allows a smaller number at place 7 than v does, the seed has no least chart. -/
theorem no_least_of_smaller (mv : ∀ t, Triple 4 256 t → v ≤ t) (tv : Triple 4 256 v)
    (mw : ∀ s, Quad 4 256 v s → w ≤ s) (h : Quad 4 256 t s) (l : s < w) :
    ¬ ∃ ys, Least BOGainLimit.gainLimit ys := by
  rintro ⟨ys,k⟩
  obtain ⟨v',w',_,tv',mv',q,_,all,_⟩ := gain_seven_least H k
  obtain rfl : v' = v := (mv' v tv).antisymm (mv v' tv')
  have := mw _ q
  have := all t s h
  omega
end

/-- Such a t lies strictly between v and w. -/
theorem window (mv : ∀ t, Triple 4 256 t → v ≤ t) (mw : ∀ s, Quad 4 256 v s → w ≤ s)
    (h : Quad 4 256 t s) (l : s < w) : v < t ∧ t < w := by
  refine ⟨(mv t (quad_six h)).lt_of_ne ?_,(quad_lt h).2.trans l⟩
  rintro rfl
  exact absurd (mw s h) (by omega)

/-- **Least among the beginnings of seven numbers**: [0,1,2,4,256,v,w] is least there exactly if no t strictly between v and w allows a number below w. -/
theorem seven_least_iff (mv : ∀ t, Triple 4 256 t → v ≤ t) (mw : ∀ s, Quad 4 256 v s → w ≤ s) :
    (∀ t s, Project BOGainLimit.gainLimit [0,1,2,4,256,t,s] → v ≤ t ∧ w ≤ s) ↔
      ∀ t s, v < t → t < w → Quad 4 256 t s → w ≤ s := by
  refine ⟨fun h t s _ _ q => (h t s (seven_iff.mpr q)).2,fun h t s p => ?_⟩
  have q := seven_iff.mp p
  refine ⟨mv t (quad_six q),?_⟩
  by_contra n
  obtain ⟨x,y⟩ := window mv mw q (by omega)
  exact n (h t s x y q)

end LogicUnity.CrossRepo.RoadMixedLeastSeven

#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.quad_lt
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.quad_raise
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.seven_iff
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.seven_set
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.gain_seven_least
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.no_least_of_smaller
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.window
#print axioms LogicUnity.CrossRepo.RoadMixedLeastSeven.seven_least_iff
