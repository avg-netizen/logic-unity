import LogicUnity.CrossRepo.RealizeTapePointwiseStrict

/-!
# The square bound with distinct source and target intervals

If the first image is in an aligned block starting at p, its
address must have a nonzero bit in that block unless the initial
part can be an unbroken translation. In the former case crossing
the end of the block reduces to the translated square bound.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppSingleLevelQiEvaluator (finite_gap)

variable {p q x y c i j n k N : ℕ} {f g : LTerm}

theorem Returns.cross_at (h : Returns y c) (l : actN N f c < k)
    (u : k ≤ actN N f (y-1)) :
    ∃ i j, c ≤ i ∧ i < j ∧ j < y ∧ actN N f i < k ∧ k ≤ actN N f j ∧ Triple i j y := by
  induction h with
  | last => rw [Nat.add_sub_cancel] at u;exact (l.not_ge u).elim
  | @step c x y d p h ih =>
    rcases lt_or_ge (actN N f x) k with e|e
    · obtain ⟨i,j,a,t,b,m,r,w⟩ := ih e u
      exact ⟨i,j,d.le.trans a,t,b,m,r,w⟩
    exact ⟨c,x,le_rfl,d,h.lt,l,e,p⟩

theorem Slide.shifted (s : Slide p (2^n)) (r : Returns (2^n) 1)
    (t : 0 < p) (b : p+2^n ≤ N)
    (l : p ≤ actN N f 0) (u : actN N f 0 < p+2^n)
    (d : 2^p < evalL (p+2^n) f) (v : actN N f (2^n) < N) :
    p + 2^n * 2^n ≤ actN N f (2^n) := by
  have e : 2^n < N := lt_of_not_ge fun k => v.ne (actN_sat k _)
  have k : p+2^n ≤ actN N f (2^n-1) := by
    by_contra! m
    have a : sigN N f < p := by
      by_contra! a
      have := actN_fix (by omega : 0 < sigN N f)
      omega
    have w : evalL (p+2^n) f = evalL p f := by
      apply erase a (Nat.le_add_right ..) b
      intro j j₀ j₁
      have i : j-p ≤ 2^n-1 := by omega
      have h := finite_gap f i (m.trans_le b)
      have g := finite_gap f (Nat.zero_le (j-p))
        ((actN_mono N _ i).trans_lt (m.trans_le b))
      exact ⟨j-p,by omega⟩
    exact d.not_ge (w.trans_le (evalL_range p f).2)
  by_cases a : actN N f 0 = p ∧ p+2^n ≤ actN N f 1
  · exact (congrArg (· + 2^n*2^n) a.1.symm).trans_le (RealizeTapePointwise.stretch (a.1.symm ▸ a.2) v)
  have step : ∃ i j, i < j ∧ j < 2^n ∧ p < actN N f i ∧ actN N f i < p+2^n ∧
      p+2^n ≤ actN N f j ∧ Triple i j (2^n) := by
    rcases lt_or_ge (actN N f 1) (p+2^n) with a₁|a₁
    · obtain ⟨i,j,a',i',j',l',u',w⟩ := r.cross_at a₁ k
      exact ⟨i,j,i',j',l.trans_lt (actN_strict_active a' (u.trans_le b)),l',u',w⟩
    exact ⟨0,1,by decide,r.lt,by omega,u,a₁,(jump_pow 0).raise (by decide) (by decide) r.lt⟩
  obtain ⟨i,j,ij,jy,e₀,e₁,j',h⟩ := step
  obtain ⟨w,c,_,g⟩ := (triple_iff (ij.trans (jy.trans e)) (jy.trans e) e).mp h
  have cw : sigN N (.dot f w) = actN N f i := by rw [sigN_app,c]
  have y : actN N (.dot f w) (p+2^n) ≤ actN N f (2^n) :=
    (actN_mono N _ j').trans_eq (by rw [actN_app,g])
  exact (s.square r _ (cw.trans_lt e₁)
    ((actN_fix (e₀.trans_eq cw.symm)).trans_lt (e₀.trans e₁)) (y.trans_lt v)).trans y

namespace Width

abbrev level (q : ℕ) := q*q+1

structure Block (q p b : ℕ) : Prop where
  power : ∃ n : ℕ, q = 2^n
  ret : Returns q 1
  align : q ∣ p
  mark : 2^(p+q) ∣ b
  size : b+2^(p+q) ≤ 2^(q*q)

variable {b : ℕ}

theorem Block.bound (s : Block q p b) : p+q ≤ q*q :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans s.size)

theorem Block.slide (s : Block q p b) : Slide p q := by
  obtain ⟨n,rfl⟩ := s.power
  exact Slide.divides s.align

theorem Block.win (s : Block q p b) (a : 0 < p) : Returns p (p-q) := by
  obtain ⟨n,rfl⟩ := s.power
  have t := Nat.le_of_dvd a s.align
  have u := Slide.divides (Nat.dvd_sub s.align (dvd_refl _))
  have z := u.returns (returns_pow n) le_rfl
  rwa [Nat.sub_add_cancel t,Nat.add_zero] at z

theorem Block.edge (s : Block q p b) (l : j < 2^q-1) :
    b+2^p*j+2^p < 2^(q*q) := by
  have u := Nat.mul_lt_mul_of_pos_left (by omega : j+1 < 2^q) (Nat.two_pow_pos p)
  rw [Nat.mul_succ,←pow_add] at u
  exact lt_of_lt_of_le (by rw [Nat.add_assoc];exact Nat.add_lt_add_left u b) s.size

theorem Block.nondvd (s : Block q p b) (a : 0 < j) (l : j < 2^q) :
    ¬ 2^(p+q) ∣ b+2^p*j := by
  intro h
  have k := (Nat.dvd_add_iff_right s.mark).mpr h
  rw [pow_add] at k
  exact Nat.not_dvd_of_pos_of_lt a l (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) k)

theorem Block.segment (s : Block q p b) (d : 0 < p) (a : 0 < j) (l : j < 2^q-1) :
    Start (level q) p q (b+2^p*j+2^p-1) := by
  let x := b+2^p*j+2^p-1
  let N := level q
  let f := shiftWord (x-1)
  have qb := s.bound
  have t : p+q ≤ N := le_trans qb (Nat.le_succ _)
  have z := s.edge l
  have dp : 1 < 2^p := Nat.one_lt_two_pow d.ne'
  have j₀ := Nat.le_mul_of_pos_right (2^p) a
  have h : x+1 = b+2^p*(j+1) := by unfold x;rw [Nat.mul_succ];omega
  have zp : 0 < x := by omega
  have zn : x < 2^N := (show x < 2^(q*q) by omega).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have div : 2^p ∣ x+1 := by
    rw [h]
    exact dvd_add ((pow_dvd_pow 2 (Nat.le_add_right ..)).trans s.mark) (dvd_mul_right _ _)
  have v : evalL N f = x := numeral_at zp zn.le
  have c : evalL N (.dot f (dyadic 0)) = x+1 := by
    change value (2^N) (evalL N f) 1 = _
    rw [v,(value_source _).first zp zn]
  have low : p ≤ actN N f 0 := by
    rw [actN,sigN_at_table _ (by omega : p ≤ N),c];exact div
  have high : actN N f 0 < p+q := by
    apply lt_of_not_ge
    rw [actN,sigN_at_table _ t,c,h]
    exact s.nondvd (by omega) (by omega)
  have k₁ : 2^p*(j+1) < 2^(p+q) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have m : 2^p < evalL (p+q) f := by
    have eq : x = b+(2^p*(j+1)-1) := by rw [Nat.mul_succ];omega
    have k : x ≡ 2^p*(j+1)-1 [MOD 2^(p+q)] := by
      rw [eq]
      simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr s.mark).add_right (2^p*(j+1)-1)
    have v₁ : In (p+q) (2^p*(j+1)-1) := ⟨by rw [Nat.mul_succ];omega,
      (Nat.sub_le ..).trans k₁.le⟩
    rw [←AppMovingObserver.evalL_residue t,v]
    change _ < red (p+q) x
    rw [red_eq zp v₁.1 k,v₁.fix,Nat.mul_succ]
    omega
  refine ⟨by omega,Nat.le_of_dvd d s.align,lt_trans (by decide) s.ret.lt,
    ⟨zp,zn.le⟩,zn,div,?_⟩
  apply (hit_iff (by omega) ⟨zp,zn.le⟩).mpr
  have k : actN N f q ≤ N := sigN_le _ _
  by_contra e
  have u : actN N f q < N := lt_of_le_of_ne k e
  have g : p + q*q ≤ actN N f q := by
    obtain ⟨n,rfl⟩ := s.power
    exact s.slide.shifted s.ret d t low high m u
  unfold N level at g u
  omega

end Width

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.shifted
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Block.segment
