import LogicUnity.CrossRepo.RealizeTapePointwiseDescent

/-!
# Period bounds for the jump through 4

This specializes the descent of Dougherty, *Critical points in an
algebra of elementary embeddings, II*, Theorem 7.2, to the case
N = 4 (https://arxiv.org/pdf/math/9503204#page=21). We only need
level 17. The two starting positions for the descent are 0 and 4.
The other required bounds follow from ordinary doubling.

All large table cells below are derived from row recurrences.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Four

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open AppSingleLevelQiEvaluator (finite_gap)
open AppMovingObserver (evalL_residue)

variable {f g : LTerm} {i j k n x y : ℕ}

/-- An unbroken interval of images erases all the corresponding
bits of an active address. -/
private theorem erase (p : sigN 17 f < x) (u : x ≤ y) (b : y ≤ 17)
    (full : ∀ j, x ≤ j → j < y → ∃ i, actN 17 f i = j) :
    evalL y f = evalL x f := by
  induction y,u using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    obtain ⟨i,e⟩ := full j l (Nat.lt_succ_self _)
    exact (unchanged (p.trans_le l) e b).trans (ih (by omega) (fun i a q => full i a (by omega)))

private theorem block (p : 0 < x) (b : 2*x < 17) (a : actN 17 (.dot f g) 0 = x)
    (e : actN 17 (.dot f g) x = 2*x) (d : sigN 17 f < x) :
    evalL (2*x) f = evalL x f := by
  have c : sigN 17 (.dot f g) < x := by
    have s : sigN 17 (.dot f g) = 0 :=
      Nat.eq_zero_of_not_pos fun l => p.ne ((actN_fix l).symm.trans a)
    exact s.trans_lt p
  have t : evalL (2*x) (.dot f g) = evalL x (.dot f g) := by
    refine erase c (by omega) b.le ?_
    intro j l u
    exact ⟨j-x,(shift_interval a e b (by omega)).trans (Nat.add_sub_of_le l)⟩
  obtain ⟨fp,fb⟩ := evalL_range (2*x) f
  obtain ⟨gp,gb⟩ := evalL_range (2*x) g
  have ne : evalL (2*x) f ≠ 2^(2*x) := mt (sigN_zero f b.le).mp (by omega)
  have h : evalL (2*x) f < evalL (2*x) (.dot f g) :=
    (value_range fp fb gp gb).2.2 (lt_of_le_of_ne fb ne)
  have w := (h.trans_eq t).le.trans (evalL_range x _).2
  exact (positiveResidue_identity fp w).symm.trans (evalL_residue (by omega) f)

private theorem transport_bound (e : actN 17 f 4 < 17) :
    2 * actN 17 f 1 ≤ actN 17 f 0 + actN 17 f 2 ∧
    2 * actN 17 f 2 ≤ actN 17 f 0 + actN 17 f 4 := by
  have m : actN 17 f 2 < 17 := (actN_mono 17 f (by decide : 2 ≤ 4)).trans_lt e
  have p : actN 17 f 0 < 17 := (actN_mono 17 f (by decide : 0 ≤ 2)).trans_lt m
  have t : Triple 0 1 2 := jump_pow 0
  have u : Triple 0 2 4 := jump_pow 1
  exact ⟨RealizeTapeGaps.triple (actN_strict_active (by decide) p)
      (t.transport (by decide) (by decide) (by decide) m),
    RealizeTapeGaps.triple (actN_strict_active (by decide) p)
      (u.transport (by decide) (by decide) (by decide) e)⟩

private theorem low_lift (e : actN 17 f 4 < 17) (l : sigN 17 f < 4)
    (u : actN 17 f 0 = 0) (v : 4 ≤ actN 17 f 1) : evalL 16 f ≤ 16 := by
  obtain ⟨a,b⟩ := transport_bound e
  have x : actN 17 f 1 = 4 := by omega
  have y : actN 17 f 2 = 8 := by omega
  have z : actN 17 f 4 = 16 := by omega
  have t : Triple 0 1 2 := jump_pow 0
  have r : Triple 0 2 4 := jump_pow 1
  obtain ⟨g,_,c,d⟩ := (triple_iff (N:=17) (by decide) (by decide) (by decide)).mp t
  obtain ⟨h,_,i,j⟩ := (triple_iff (N:=17) (by decide) (by decide) (by decide)).mp r
  have s : evalL 8 f = evalL 4 f := by
    refine block (g:=g) (by decide : 0 < 4) (by decide) ?_ ?_ l
    · have p := actN_app 17 f g 0
      rw [u,c,x] at p
      exact p
    · have p := actN_app 17 f g 1
      rw [x,d,y] at p
      exact p
  have q : evalL 16 f = evalL 8 f := by
    refine block (g:=h) (by decide : 0 < 8) (by decide) ?_ ?_ (by omega)
    · have p := actN_app 17 f h 0
      rw [u,i,y] at p
      exact p
    · have p := actN_app 17 f h 2
      rw [y,j,z] at p
      exact p
  exact (q.trans s).trans_le (evalL_range _ _).2

private theorem initial (f : LTerm) (d : sigN 17 f < 4) (l : actN 17 f 0 < 4)
    (b : 16 < evalL 16 f) : 17 ≤ actN 17 f 4 := by
  by_cases h : actN 17 f 4 < 17
  · have step : ∃ g, 0 < sigN 17 (.dot f g) ∧ sigN 17 (.dot f g) < 4 ∧
        actN 17 (.dot f g) 4 ≤ actN 17 f 4 := by
      rcases lt_or_ge (actN 17 f 1) 4 with a|a
      · obtain ⟨i,j,k,r,s,t,v,z⟩ := returns_four.cross (by decide) d a
        obtain ⟨g,c,_,u⟩ := (triple_iff (N:=17) (by omega) (by omega) (by decide)).mp z
        have m : sigN 17 (.dot f g) = actN 17 f i := by rw [sigN_app,c]
        refine ⟨g,?_,m.trans_lt t,?_⟩
        · have e := actN_strict_active (a:=f) (show 0 < i by omega) (by omega : actN 17 f 0 < 17)
          omega
        · exact (actN_mono 17 (.dot f g) v).trans_eq (by rw [actN_app,u])
      by_cases e : actN 17 f 0 = 0
      · exact (b.not_ge (low_lift h d e a)).elim
      have t : Triple 0 1 4 := (jump_pow 0).raise (by decide) (by decide) (by decide)
      obtain ⟨g,c,_,u⟩ := (triple_iff (N:=17) (by decide) (by decide) (by decide)).mp t
      have m : sigN 17 (.dot f g) = actN 17 f 0 := by rw [sigN_app,c]
      exact ⟨g,by omega,m.trans_lt l,(actN_mono 17 (.dot f g) a).trans_eq (by rw [actN_app,u])⟩
    obtain ⟨g,a,m,k⟩ := step
    have w : 16 < evalL 16 (.dot f g) := by
      obtain ⟨fp,fb⟩ := evalL_range 16 f
      obtain ⟨gp,gb⟩ := evalL_range 16 g
      have v : evalL 16 f ≠ 2^16 := mt (sigN_zero f (by decide : 16 ≤ 17)).mp (by omega)
      exact b.trans ((value_range fp fb gp gb).2.2 (lt_of_le_of_ne fb v))
    exact (initial (.dot f g) m (actN_fix a |>.trans_lt (by decide)) w).trans k
  exact le_of_not_gt h
termination_by 2^4 - evalL 4 f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f (by decide : 4 ≤ 17)).mp d.not_ge

theorem small_period (b : 16 < x) (u : x < 65536) (m : 0 < x % 16)
    (v : x % 16 < 15) : value 131072 x 16 = 131072 := by
  let f := shiftWord (x-1)
  have p : evalL 17 f = x := numeral_at (by omega) (by norm_num;omega)
  have r : evalL 16 f = x := numeral_at (by omega) u.le
  have d : sigN 17 f < 4 := by
    apply lt_of_not_ge
    rw [sigN_at_table f (by decide : 4 ≤ 17),p]
    exact fun h => m.ne' (Nat.mod_eq_zero_of_dvd h)
  have l : actN 17 f 0 < 4 := by
    unfold actN
    apply lt_of_not_ge
    rw [sigN_at_table _ (by decide : 4 ≤ 17)]
    change ¬ 16 ∣ value 131072 (evalL 17 f) 1
    rw [p,(value_source _).first (by omega) (by omega)]
    intro t
    omega
  have t := (sigN_zero (.dot f (dyadic 4)) le_rfl).mpr (initial f d l (b.trans_eq r.symm))
  change value 131072 (evalL 17 f) (evalL 17 (dyadic 4)) = 131072 at t
  rw [p,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (by decide)] at t
  exact t


/-- A run of successive ordinary integers in a row. Only the
intervening rows, strictly between its endpoints, are needed. -/
theorem run (p : 0 < x) (ip : 0 < i) (b : x+i < 131072) (d : y ∣ x)
    (yp : 0 < y) (yb : y ≤ 131072)
    (r : ∀ j, 0 < j → j < i → value 131072 (x+j) y = 131072) :
    value 131072 x i = x+i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i; exact (value_source _).first p (by omega)
    rw [(value_source _).next p (by omega) (by omega) (by omega),
      ih (by omega) (by omega) (fun j a h => r j a (by omega))]
    have xp : 0 < x+i := by omega
    have xn : x+i < 131072 := by omega
    obtain ⟨m,_,t⟩ := exists_first_hit xp xn
    have v := (hit_iff_dvd xp xn.le t yp yb).mp (r i (by omega) (by omega))
    exact (hits_first_iff_dvd xp xn t (by omega) (by omega)).mpr (by
      rw [Nat.add_sub_cancel]; exact v.trans d)

private theorem again (g : LTerm) (c : 4 < sigN 17 g) (d : sigN 17 g < 8)
    (u : actN 17 g 8 < 17) :
    let v := g.dot (jumpWord 4)
    actN 17 v 0 = 4 ∧ actN 17 v 4 = actN 17 g 8 ∧
      evalL 8 v = evalL 8 g + 15 ∧ evalL 8 v < 256 := by
  have z := (returns_pow 3).barrier g (show 2*2^3 < 17 by decide) d
  change 16 ≤ actN 17 g 8 ∧ (256 < evalL 16 g → 16 < actN 17 g 8) at z
  have h : actN 17 g 8 = 16 := by omega
  have r : evalL 16 g ≤ 256 := le_of_not_gt (mt z.2 (by omega))
  have t : evalL 17 g = evalL 16 g := unchanged (by omega) h (by decide)
  have e : evalL 17 g = evalL 8 g := t.trans ((positiveResidue_identity
    (evalL_range 16 g).1 r).symm.trans (evalL_residue (by decide : 8 ≤ 16) g))
  have b : evalL 8 g < 256 := lt_of_le_of_ne (evalL_range 8 g).2
    (mt (sigN_zero g (by decide : 8 ≤ 17)).mp d.not_ge)
  have p : 0 < evalL 8 g := (evalL_range 8 g).1
  have m : 32 ∣ evalL 8 g := e ▸ (sigN_at_table g (by decide : 5 ≤ 17)).mp c
  have a : 16 ∣ evalL 8 g := dvd_trans (by decide : 16 ∣ 32) m
  have s : evalL 8 g + 15 < 256 := by omega
  have k : evalL 17 (.dot g (jumpWord 4)) = evalL 8 g + 15 := by
    change value 131072 (evalL 17 g) (evalL 17 (jumpWord 4)) = _
    have q : evalL 17 (jumpWord 4) = 15 := numeral_at (by decide) (by decide)
    rw [e,q]
    apply run p (by decide) (by omega) a (by decide) (by decide)
    intro j l v
    exact small_period (by omega) (by omega) (by omega) (by omega)
  have kv : evalL 8 (.dot g (jumpWord 4)) = evalL 8 g + 15 := by
    rw [← evalL_residue (by decide : 8 ≤ 17),k]
    exact positiveResidue_identity (by omega) s.le
  obtain ⟨_,g₀,g₄⟩ := (returns_pow 2).actions
  change actN 9 (jumpWord 4) 0 = 4 at g₀
  change actN 9 (jumpWord 4) 4 = 8 at g₄
  rw [actN_project (by decide : 9 ≤ 17)] at g₀ g₄
  have g₀ : actN 17 (jumpWord 4) 0 = 4 := by omega
  have g₄ : actN 17 (jumpWord 4) 4 = 8 := by omega
  have f₀ : actN 17 g 0 = 0 := actN_fix (by omega)
  have f₄ : actN 17 g 4 = 4 := actN_fix c
  refine ⟨?_,?_,kv,kv.trans_lt s⟩
  · have q := actN_app 17 g (jumpWord 4) 0
    rwa [f₀,g₀,f₄] at q
  · have q := actN_app 17 g (jumpWord 4) 4
    rwa [f₄,g₄] at q

private theorem shifted (f : LTerm) (l : 4 ≤ actN 17 f 0) (u : actN 17 f 0 < 8)
    (v : 16 < evalL 8 f) : 17 ≤ actN 17 f 4 := by
  have c : sigN 17 f = 0 :=
    Nat.eq_zero_of_not_pos (fun h => (by have := actN_fix h;omega))
  by_cases h : actN 17 f 4 < 17
  · have k : 8 ≤ actN 17 f 3 := by
      by_contra! b
      have q : evalL 8 f = evalL 4 f := by
        apply erase (by omega) (by decide) (by decide)
        intro j p t
        have w := finite_gap f (by omega : j-4 ≤ 3) (by omega : actN 17 f 3 < 17)
        have a := finite_gap f (Nat.zero_le (j-4))
          ((actN_mono 17 f (by omega : j-4 ≤ 3)).trans_lt (by omega))
        exact ⟨j-4,by omega⟩
      exact v.not_ge (q.trans_le (evalL_range 4 f).2)
    have s : ∃ i j, i < j ∧ j < 4 ∧ 4 < actN 17 f i ∧ actN 17 f i < 8 ∧
        8 ≤ actN 17 f j ∧ Triple i j 4 := by
      have p := actN_strict_active (a:=f) (by decide : 0 < 1) (by omega : actN 17 f 0 < 17)
      rcases lt_or_ge (actN 17 f 1) 8 with a|a
      · rcases lt_or_ge (actN 17 f 2) 8 with b|b
        · have e := actN_strict_active (a:=f) (by decide : 1 < 2) (by omega : actN 17 f 1 < 17)
          have t : Triple 2 3 4 := by
            obtain ⟨_,x,y⟩ := (returns_pow 1).actions
            have r := shift_interval x y (by decide) (show 1 ≤ 2^1 by decide)
            have m : Triple 0 1 2 := jump_pow 0
            have q := m.transport (by decide) (by decide) (by decide) (y.trans_lt (by decide))
            change Triple (actN 5 (jumpWord 2) 0) (actN 5 (jumpWord 2) 1)
              (actN 5 (jumpWord 2) 2) at q
            change actN 5 (jumpWord 2) 0 = 2 at x
            change actN 5 (jumpWord 2) 2 = 4 at y
            change actN 5 (jumpWord 2) 1 = 3 at r
            rw [x,y,r] at q
            exact q
          exact ⟨2,3,by decide,by decide,by omega,b,k,t⟩
        · exact ⟨1,2,by decide,by decide,by omega,a,b,gen_triple⟩
      rcases l.eq_or_lt with e|e
      · obtain ⟨g,j⟩ := transport_bound h
        omega
      exact ⟨0,1,by decide,by decide,e,u,a,(jump_pow 0).raise (by decide) (by decide) (by decide)⟩
    obtain ⟨i,j,r,t,p,q,w,d⟩ := s
    obtain ⟨g,a,_,z⟩ := (triple_iff (N:=17) (by omega) (by omega) (by decide)).mp d
    have gc : sigN 17 (.dot f g) = actN 17 f i := by rw [sigN_app,a]
    have b : actN 17 (.dot f g) 8 ≤ actN 17 f 4 :=
      (actN_mono 17 (.dot f g) w).trans_eq (by rw [actN_app,z])
    obtain ⟨x,y,k',m⟩ := again (.dot f g) (p.trans_eq gc.symm) (gc.trans_lt q) (b.trans_lt h)
    have fp := (evalL_range 8 (.dot f g)).1
    have gt := active_application_depth (N:=8) (a:=f) (b:=g)
      (mt (sigN_zero f (by decide : 8 ≤ 17)).mp (by omega))
    exact ((shifted _ x.ge (x.trans_lt (by decide)) (by omega)).trans_eq y).trans b
  exact le_of_not_gt h
termination_by 2^8 - evalL 8 f
decreasing_by
  omega

theorem shifted_period (p : 0 < x) (u : x < 65536)
    (a : x % 16 = 15) (b : 16 < x % 256) (d : x % 256 < 255) :
    value 131072 x 16 = 131072 := by
  let f := shiftWord (x-1)
  have t : evalL 17 f = x := numeral_at p (by norm_num;omega)
  have m : evalL 8 f = x % 256 := by
    rw [← evalL_residue (by decide : 8 ≤ 17),t]
    change (x-1)%256+1 = _
    omega
  have y : evalL 17 (.dot f (dyadic 0)) = x+1 := by
    change value 131072 (evalL 17 f) (evalL 17 (dyadic 0)) = _
    rw [t,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (by decide)]
    exact (value_source _).first p (by omega)
  have l : 4 ≤ actN 17 f 0 := by
    rw [actN,sigN_at_table _ (by decide : 4 ≤ 17),y]
    change 16 ∣ x+1
    omega
  have r : actN 17 f 0 < 8 := by
    apply lt_of_not_ge
    rw [actN,sigN_at_table _ (by decide : 8 ≤ 17),y]
    change ¬ 256 ∣ x+1
    omega
  have h := (sigN_zero (.dot f (dyadic 4)) le_rfl).mpr (shifted f l r (b.trans_eq m.symm))
  change value 131072 (evalL 17 f) (evalL 17 (dyadic 4)) = 131072 at h
  rw [t,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (by decide)] at h
  exact h


theorem medium_period (l : 256 < x) (u : x < 65536) (d : ¬ 256 ∣ x) :
    value 131072 x 256 = 131072 := by
  obtain ⟨p,_,e⟩ := exists_first_hit (by omega : 0 < x) (by omega : x < 131072)
  exact (hit_iff_dvd (by omega) (by omega) e (by decide) (by decide)).mpr
    ((returns_pow 3).period l u d e)

private theorem returns12 : Returns 12 8 := by
  obtain ⟨_,x,y⟩ := (returns_pow 3).actions
  change actN 17 (jumpWord 8) 0 = 8 at x
  change actN 17 (jumpWord 8) 8 = 16 at y
  have a := shift_interval x y (by decide) (by decide : 4 ≤ 8)
  have b := shift_interval x y (by decide) (by decide : 3 ≤ 8)
  have p : Returns 4 0 := returns_pow 2
  have h := p.transport (by decide) (a.trans_lt (by decide)) (by
    rw [a,show 4-1 = 3 by rfl,b])
  rw [x,a] at h
  exact h

private theorem twelve (f : LTerm) (d : sigN 17 f < 12)
    (b : 4096 < evalL 16 f) : 17 ≤ actN 17 f 12 := by
  by_cases e : actN 17 f 8 < 12
  · obtain ⟨g,u,v⟩ := returns12.descend (by decide) d e
    have w : 4096 < evalL 16 (.dot f g) := by
      obtain ⟨fp,fb⟩ := evalL_range 16 f
      obtain ⟨gp,gb⟩ := evalL_range 16 g
      have m : evalL 16 f ≠ 2^16 := mt (sigN_zero f (by decide : 16 ≤ 17)).mp (by omega)
      exact b.trans ((value_range fp fb gp gb).2.2 (lt_of_le_of_ne fb m))
    exact (twelve _ u w).trans v
  by_contra! h
  have k : evalL 16 f = evalL 12 f := by
    apply erase d (by decide) (by decide)
    intro j a q
    have m := finite_gap f (by omega : 8 ≤ j-4)
      ((actN_mono 17 f (by omega : j-4 ≤ 12)).trans_lt h)
    have t := finite_gap f (by omega : j-4 ≤ 12) h
    exact ⟨j-4,by omega⟩
  exact b.not_ge (k.trans_le (evalL_range 12 f).2)
termination_by 2^12 - evalL 12 f
decreasing_by
  exact active_application_depth (mt (sigN_zero f (by decide : 12 ≤ 17)).mp d.not_ge)

theorem large_period (l : 4096 < x) (u : x < 65536) (d : ¬ 4096 ∣ x) :
    value 131072 x 4096 = 131072 := by
  let f := shiftWord (x-1)
  have p : evalL 17 f = x := numeral_at (by omega) (by norm_num;omega)
  have r : evalL 16 f = x := numeral_at (by omega) u.le
  have a : sigN 17 f < 12 := by
    apply lt_of_not_ge
    rw [sigN_at_table f (by decide : 12 ≤ 17),p]
    exact d
  have t := (sigN_zero (.dot f (dyadic 12)) le_rfl).mpr (twelve f a (l.trans_eq r.symm))
  change value 131072 (evalL 17 f) (evalL 17 (dyadic 12)) = 131072 at t
  rw [p,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (by decide)] at t
  exact t

end LogicUnity.CrossRepo.RealizeTapePointwise.Four

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.small_period
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.shifted_period
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.medium_period
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Four.large_period

