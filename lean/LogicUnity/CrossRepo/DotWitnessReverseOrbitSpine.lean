import LogicUnity.CrossRepo.DotWitnessReverseShiftMinima

namespace LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply
open RoadWitnessRigid (actN_ge)
open DotWitnessReverseMixedSquare (Pair)

def orbit (N : ℕ) (w : LTerm) : ℕ → ℕ
  | 0 => sigN N w
  | i+1 => actN N w (orbit N w i)

@[simp] theorem orbit_zero (N : ℕ) (w : LTerm) : orbit N w 0 = sigN N w := rfl
@[simp] theorem orbit_succ (N : ℕ) (w : LTerm) (i : ℕ) :
    orbit N w (i+1) = actN N w (orbit N w i) := rfl

theorem orbit_le (N : ℕ) (w : LTerm) : ∀ i, orbit N w i ≤ N
  | 0 => sigN_le _ _
  | _+1 => sigN_le _ _

theorem orbit_dot (N : ℕ) (g w : LTerm) (i : ℕ) :
    orbit N (.dot g w) i = actN N g (orbit N w i) := by
  induction i with
  | zero => exact sigN_app _ _ _
  | succ i IH => rw [orbit_succ,IH,actN_app,orbit_succ]

def rightDepth : LTerm → ℕ
  | .gen => 0
  | .dot _ w => rightDepth w+1

/-- Each retained right-spine factor strictly advances the second point. -/
def Active (N : ℕ) : LTerm → Prop
  | .gen => True
  | .dot g w => Active N w ∧ orbit N w 1 < orbit N (.dot g w) 1

private theorem first_le_second (N : ℕ) (w : LTerm) : orbit N w 0 ≤ orbit N w 1 :=
  actN_ge (sigN_le N w)

private theorem keep_first_of_keep_second {N : ℕ} {g w : LTerm}
    (U : orbit N w 1 < N) (E : actN N g (orbit N w 1) = orbit N w 1) :
    actN N g (orbit N w 0) = orbit N w 0 := by
  have H : orbit N w 1 < sigN N g := by
    by_contra! B
    have M := moves_active (a:=g) B U
    omega
  exact actN_fix ((first_le_second N w).trans_lt H)

theorem trim {N : ℕ} (_N0 : 9 ≤ N) (t : LTerm) (B : orbit N t 1 < N) :
    ∃ s, Active N s ∧ orbit N s 0 = orbit N t 0 ∧ orbit N s 1 = orbit N t 1 ∧
      ∀ i, orbit N s i ≤ orbit N t i := by
  induction t with
  | gen => exact ⟨.gen,trivial,rfl,rfl,fun _ => le_rfl⟩
  | dot g w _ IH =>
    have W : orbit N w 1 ≤ orbit N (.dot g w) 1 :=
      (actN_ge (orbit_le N w 1)).trans_eq (orbit_dot N g w 1).symm
    obtain ⟨s,S,E0,E1,D⟩ := IH (W.trans_lt B)
    rcases W.eq_or_lt with W|W
    · have A1 : actN N g (orbit N w 1) = orbit N w 1 :=
        (orbit_dot N g w 1).symm.trans W.symm
      have A0 := keep_first_of_keep_second (W.trans_lt B) A1
      refine ⟨s,S,?_,E1.trans W,?_⟩
      · rw [E0,orbit_dot,A0]
      · intro i
        exact (D i).trans ((actN_ge (orbit_le N w i)).trans_eq (orbit_dot N g w i).symm)
    · have Eq (i : ℕ) (Hi : orbit N s i = orbit N w i) :
          orbit N (.dot g s) i = orbit N (.dot g w) i := by
        rw [orbit_dot,orbit_dot,Hi]
      refine ⟨.dot g s,⟨S,?_⟩,Eq 0 E0,Eq 1 E1,?_⟩
      · rw [E1,Eq 1 E1]
        exact W
      · intro i
        rw [orbit_dot,orbit_dot]
        exact actN_mono N g (D i)

theorem depth_bound {N : ℕ} (N0 : 9 ≤ N) (w : LTerm) (W : Active N w) :
    rightDepth w+1 ≤ orbit N w 1 := by
  induction w with
  | gen =>
    obtain ⟨A,B,_,_,_⟩ := RealizeTapePointwise.generator_small N0
    change 1 ≤ actN N .gen (sigN N .gen)
    rw [A,B]
  | dot g w _ IH =>
    have A := IH W.1
    have B := W.2
    change rightDepth w+1+1 ≤ orbit N (.dot g w) 1
    omega

theorem trim_middle_pair {N : ℕ} (N0 : 257 ≤ N) (t : LTerm) (T : Pair N 4 256 t) :
    ∃ s, Pair N 4 256 s ∧ rightDepth s ≤ 255 ∧ Active N s ∧
      ∀ i, orbit N s i ≤ orbit N t i := by
  have T0 : orbit N t 0 = 4 := T.1
  have T1 : orbit N t 1 = 256 := by rw [orbit_succ,T0,T.2]
  obtain ⟨s,S,A,B,D⟩ := trim (by omega : 9≤N) t (T1.symm ▸ (by omega : 256<N))
  have E0 := A.trans T0
  have E1 := B.trans T1
  have L := depth_bound (by omega : 9≤N) s S
  have T' : Pair N 4 256 s := by
    refine ⟨E0,?_⟩
    rw [orbit_succ,E0] at E1
    exact E1
  exact ⟨s,T',by omega,S,D⟩

#print axioms orbit_dot
#print axioms trim
#print axioms trim_middle_pair

end LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine

