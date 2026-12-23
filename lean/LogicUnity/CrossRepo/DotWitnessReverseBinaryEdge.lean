import LogicUnity.CrossRepo.DotWitnessReverseBandEdge

namespace LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise Proofs.III25
open RoadWitnessRigid (bit_clear same_residue)
open DotWitnessReverseBandEdge
open DotWitnessReverseOrbitBands (stays_high)

def strip : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m+1, d => if 2^m<d then 2^m :: strip m (d-2^m) else []

def blockWrap (xs : List ℕ) (w : LTerm) :=
  DotWitnessReverseOrbitShell.wrap (xs.map jumpWord) w

/-- All words realizing a jump into a dyadic boundary admit the same
binary-strip prefix, prescribed solely by the source and boundary.
The statement is exact at the first cap seeing the boundary. -/
theorem strip_boundary (m : ℕ) {d : ℕ} (D : d<2^m) {g : LTerm}
    (E : actN (2^m+1) g d=2^m) :
    ∃ (u : LTerm), evalL (2^m+1) (blockWrap (strip m d) u) = evalL (2^m+1) g := by
  induction m generalizing d g with
  | zero => exact ⟨g,rfl⟩
  | succ m IH =>
    by_cases High : 2^m < d
    · let a := 2^m
      have M : 2^(m+1) = 2*a := by dsimp [a]; rw [pow_succ,Nat.mul_comm]
      have DP : d-a<a := by rw [M] at D; omega
      have T : a≤sigN (2*a+1) g := by
        have S := stays_high (m:=m) High (N:=2^(m+1)+1)
          (show 2^(m+1)<2^(m+1)+1 by omega) E.le
        rwa [M] at S
      have E' : actN (2*a+1) g d=2*a := M ▸ E
      have L := bit_clear (show 2*a<2*a+1 by omega) E' (by rw [M] at D; exact D)
      have R : Returns a 0 := returns_pow m
      obtain ⟨x,X⟩ := onto_edge R T L.le
      have Q := (same_residue X).2 d
      have A := action_edge R x (d-a) DP.le
      rw [show a+(d-a)=d by omega] at A
      rw [A,E'] at Q
      have EX : actN (a+1) x (d-a)=a := by omega
      obtain ⟨u,U⟩ := IH DP EX
      have J : actN (2*a+1) (jumpWord a) (a+1) = 2*a+1 := by
        have A := action_edge R x a le_rfl
        obtain ⟨_,_,B⟩ := R.actions
        have H : actN (2*a+1) (jumpWord a) a < 2*a+1 := by rw [B]; omega
        have T := step_strict_before_cap H
        rw [B] at T
        exact (sigN_le _ _).antisymm T
      have Cong {x y : LTerm} (F : evalL (a+1) x = evalL (a+1) y) :
          evalL (2*a+1) (.dot (jumpWord a) x) = evalL (2*a+1) (.dot (jumpWord a) y) := by
        obtain ⟨gp,gN⟩ := evalL_range (2*a+1) (jumpWord a)
        obtain ⟨xp,xN⟩ := evalL_range (2*a+1) x
        obtain ⟨yp,yN⟩ := evalL_range (2*a+1) y
        have gt : evalL (2*a+1) (jumpWord a) < 2^(2*a+1) := by
          exact lt_of_le_of_ne gN (fun A => by
            have S := (sigN_zero (jumpWord a) (show 2*a+1≤2*a+1 from le_rfl)).mp A
            have T : sigN (2*a+1) (jumpWord a) = 0 := R.actions.1
            omega)
        obtain ⟨p,_,P⟩ := exists_first_hit gp gt
        have Hit := (sigN_zero (.dot (jumpWord a) (dyadic (a+1)))
          (show 2*a+1≤2*a+1 from le_rfl)).mpr J.ge
        have Div := (action_zero P (a+1)).mp Hit
        rw [← AppMovingObserver.evalL_residue (show a+1≤2*a+1 by omega) x,
          ← AppMovingObserver.evalL_residue (show a+1≤2*a+1 by omega) y] at F
        have FM : (evalL (2*a+1) x-1)%2^(a+1) = (evalL (2*a+1) y-1)%2^(a+1) := by
          simpa only [PositiveResidue,Nat.add_right_cancel_iff] using F
        have Rm : (evalL (2*a+1) x-1)%p = (evalL (2*a+1) y-1)%p := by
          calc
            _ = ((evalL (2*a+1) x-1)%2^(a+1))%p := (Nat.mod_mod_of_dvd _ Div).symm
            _ = ((evalL (2*a+1) y-1)%2^(a+1))%p := by rw [FM]
            _ = _ := Nat.mod_mod_of_dvd _ Div
        change value (2^(2*a+1)) (evalL (2*a+1) (jumpWord a)) (evalL (2*a+1) x)
          = value (2^(2*a+1)) (evalL (2*a+1) (jumpWord a)) (evalL (2*a+1) y)
        rw [(value_source _).period_mod gp gt P.1 P.2.2.1 xp xN,
          (value_source _).period_mod gp gt P.1 P.2.2.1 yp yN,Rm]
      refine ⟨u,?_⟩
      rw [strip,if_pos High,M]
      exact (Cong U).trans X
    · refine ⟨g,?_⟩
      rw [strip,if_neg High]
      rfl

private theorem strip_sum_lt (m d : ℕ) : (strip m d).sum < 2^m := by
  induction m generalizing d with
  | zero => change 0<1; decide
  | succ m IH =>
    rw [strip,pow_succ,Nat.mul_two]
    split
    · simp only [List.sum_cons]
      have H := IH (d-2^m)
      omega
    · simp

private theorem sig_strip_bound (m d : ℕ) (u : LTerm) :
    (strip m d).sum ≤ sigN (2^m+1) (blockWrap (strip m d) u) := by
  induction m generalizing d with
  | zero => exact Nat.zero_le _
  | succ m IH =>
    by_cases H : 2^m<d
    · let a := 2^m
      have P : 2^(m+1) = 2*a := by dsimp [a]; rw [pow_succ,Nat.mul_comm]
      rw [strip,if_pos H,P]
      change a+(strip m (d-a)).sum ≤
        sigN (2*a+1) (.dot (jumpWord a) (blockWrap (strip m (d-a)) u))
      rw [sigN_app]
      let y := blockWrap (strip m (d-a)) u
      let s := (strip m (d-a)).sum
      have S : s ≤ sigN (a+1) y := IH _
      have S' : s ≤ sigN (2*a+1) y :=
        S.trans ((sigN_project (show a+1≤2*a+1 by omega) y).trans_le (min_le_right ..))
      obtain ⟨_,A,B⟩ := (returns_pow m).actions
      have V := shift_interval A B (Nat.lt_succ_self (2*a)) (strip_sum_lt m (d-a)).le
      exact V.symm.trans_le (actN_mono (2*a+1) (jumpWord a) S')
    · rw [strip,if_neg H]
      exact Nat.zero_le _

theorem critical_bound (m : ℕ) {d : ℕ} (D : d<2^m) {g : LTerm}
    (E : actN (2^m+1) g d=2^m) :
    (strip m d).sum ≤ sigN (2^m+1) g := by
  obtain ⟨u,U⟩ := strip_boundary m D E
  exact (sig_strip_bound m d u).trans_eq (same_residue U).1

theorem edge_255_256 {g : LTerm} (E : actN 257 g 255=256) : 254≤sigN 257 g :=
  (show (strip 8 255).sum = 254 by decide) ▸ critical_bound 8 (by decide) E

#print axioms strip_boundary
#print axioms critical_bound
#print axioms edge_255_256

end LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge

