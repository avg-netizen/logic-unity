import LogicUnity.CrossRepo.RealizeTapePointwiseCounter

/-!
# A single ordinary orbit of six positions suffices

The seventh left power sends 0 to 3 and then below the fourth
generator iterate. Applying the generator to this word gives a
triple through 1 and 8 strictly below the fifth iterate. Both
incompatible charts therefore lie strictly below every chart on
one orbit. The sole supply premise may be restricted to input 5
of the usual Laver function.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Counter

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RealizeFiniteOrbits RealizeOrbitTapes
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open AppDyadicCritical (shiftWord)

variable {N k : ℕ} {xs ys : List ℕ}

private theorem next {x y z : ℕ} (k : ℕ)
    (u : actN N (shiftWord k) x = y) (v : actN N .gen x = z) :
    actN N (shiftWord (k+1)) y = actN N (shiftWord k) z := by
  rw [←u,shiftWord,actN_app,v]

private theorem large (h : evalL N (uL 4) ≠ 2^N) : 9 ≤ N := by
  by_contra! a
  have l := (sigN_zero _ le_rfl).mp RealizeOrbitSeparation.fourth_hidden
  exact h ((sigN_zero _ le_rfl).mpr (by rw [sigN_project a.le];omega))

theorem seventh (h : evalL N (uL 4) ≠ 2^N) :
    ∃ t, 3 < t ∧ t < sigN N (uL 4) ∧ Triple 0 3 t := by
  have b := large h
  have e := (finite_generator_rail h).1 4 le_rfl
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small b
  have g₄ : actN N .gen 4 = sigN N (uL 4) := by
    change sigN N (uL 0) = 0 at c
    rw [uL_finite_succ N 3,uL_finite_succ N 2,uL_finite_succ N 1,
      uL_finite_succ N 0,c,g₀,g₁,g₂]
  have a₁ := next 0 g₀ g₀ |>.trans g₁
  have a₂ := next 0 g₁ g₁ |>.trans g₂
  have a₄ := next 0 g₂ g₂ |>.trans g₄
  have d₂ := next 1 a₁ g₁ |>.trans a₂
  have d₄ := next 1 a₂ g₂ |>.trans a₄
  have f₂ : actN N (shiftWord 3) 2 = 3 :=
    (pair_actions (by decide : 2 < 3) (by omega : 3 < N)).2
  have f₄ := next 2 d₂ g₂ |>.trans d₄
  have p₃ := next 3 f₂ g₂ |>.trans f₄
  have p₂ : actN N (shiftWord 4) 2 < sigN N (uL 4) :=
    (actN_strict_active (by decide : 2 < 3)
      ((actN_mono N _ (by decide : 2 ≤ 3)).trans_lt (p₃.trans_lt e))).trans_eq p₃
  have q₁ : actN N (shiftWord 5) 1 = 3 :=
    (pair_actions (by decide : 1 < 3) (by omega : 3 < N)).2
  have p₁ : actN N (shiftWord 4) 1 = 3 := by
    have p₀ : actN N (shiftWord 4) 0 = 1 := by
      have u := (pair_actions (by decide : 2 < 3) (by omega : 3 < N)).1
      change sigN N (shiftWord 3) = 2 at u
      rw [← show actN N (shiftWord 3) 0 = 0 from actN_fix (by rw [u];decide),shiftWord,
        actN_app,g₀,actN_fix (by rw [u];decide)]
    exact (next 4 p₀ g₀).symm.trans q₁
  have q₃ := (next 4 p₁ g₁).trans_lt p₂
  have q₂ : actN N (shiftWord 5) 2 < sigN N (uL 4) :=
    (actN_strict_active (by decide : 2 < 3)
      ((actN_mono N _ (by decide : 2 ≤ 3)).trans_lt (q₃.trans e))).trans q₃
  have r₃ := (next 5 q₁ g₁).trans_lt q₂
  have m := pair_actions (by decide : 0 < 3) (by omega : 3 < N)
  change sigN N (shiftWord 6) = 0 ∧ actN N (shiftWord 6) 0 = 3 at m
  have l := actN_strict_active (by decide : 0 < 3) (m.2.trans_lt (by omega))
  exact ⟨_,m.2.symm.trans_lt l,r₃,(triple_iff (by omega) (by omega) (r₃.trans e)).mpr
    ⟨_,m.1,m.2,rfl⟩⟩

theorem below_fifth (h : evalL N (uL 5) ≠ 2^N) :
    ∃ t, Admitted tape (points 8 t) ∧ t < sigN N (uL 5) := by
  have u := uL_nonzero_earlier (show 4 ≤ 5 by decide) h
  have b := large u
  obtain ⟨s,l,r,p⟩ := seventh u
  obtain ⟨_,g₀,_,_,g₃⟩ := generator_small b
  have k := (finite_generator_rail h).1 5 le_rfl
  have d : actN N .gen (sigN N (uL 4)) = sigN N (uL 5) :=
    (uL_finite_succ N 4).symm
  have a := (actN_mono N .gen r.le).trans_lt (d.trans_lt k)
  have t := p.transport (by decide) l (r.trans ((finite_generator_rail u).1 4 le_rfl)) a
  rw [g₀,g₃] at t
  exact ⟨_,chart le_rfl (g₃.symm.trans_lt (actN_strict_active l (g₃.trans_lt b))) t,
    (actN_strict_active r a).trans_eq d⟩

theorem orbit_lower (o : OrbitTape tape xs) (N : ℕ) :
    sigN N (uL 5) ≤ last xs := by
  rcases le_or_gt N (last xs) with e|e
  · exact (sigN_le _ _).trans e
  have l : 5 < xs.length := by rw [o.1.length];decide
  have p := dominates (fits o) (fun _ m => (le_last o.1 m).trans_lt e) 5 l
  exact p.trans (le_last o.1 (List.getElem_mem _))

theorem incompatible (h : evalL N (uL 5) ≠ 2^N) :
    ∃ xs ys, Admitted tape xs ∧ Admitted tape ys ∧ read xs 4 = 8 ∧ 8 < read ys 4 ∧
      last ys < last xs ∧ last xs < sigN N (uL 5) ∧
      (∀ zs, OrbitTape tape zs → last xs < last zs) ∧
      ¬ ∃ zs, Admitted tape zs ∧ List.Forall₂ (· ≤ ·) zs ys ∧ List.Forall₂ (· ≤ ·) zs xs := by
  obtain ⟨t,a,b⟩ := below_fifth h
  let xs := points 8 t
  have e : pool tape t ≠ [] := List.ne_nil_of_mem (pool_iff.mpr ⟨a,le_rfl⟩)
  obtain ⟨_,_,_,u,p⟩ := improve a le_rfl
  exact ⟨xs,_,a,(selected e).1,rfl,selected_gap e,
    (last_le (selected e).1 p (global e p)).trans_lt u,b,
    fun _ o => b.trans_le (orbit_lower o _),no_common e a le_rfl⟩

theorem no_least_of_fifth (h : evalL N (uL 5) ≠ 2^N) : ¬ ∃ xs, Least tape xs := by
  obtain ⟨_,a,_⟩ := below_fifth h
  exact obstruction a le_rfl

theorem no_least_of_orbit (o : OrbitTape tape xs) : ¬ ∃ ys, Least tape ys :=
  no_least_of_fifth (N:=last xs+1)
    ((visible_valid valid _).mpr ⟨xs,o,fun _ m => Nat.lt_succ_of_le (le_last o.1 m)⟩)

end LogicUnity.CrossRepo.RealizeTapePointwise.Counter

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.seventh
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.below_fifth
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.incompatible
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_least_of_fifth
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.no_least_of_orbit
