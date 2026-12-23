import LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks

namespace LogicUnity.CrossRepo.DotWitnessReverseOrbitShell

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open RoadWitnessRigid (actN_ge same_residue)
open DotWitnessReverseOrbitSpine (rightDepth)
open DotWitnessReverseMixedSquare (Pair)

def wrap : List LTerm → LTerm → LTerm
  | [], w => w
  | g :: xs, w => .dot g (wrap xs w)

def Core (N : ℕ) : LTerm → Prop
  | .gen => True
  | .dot g w => Core N w ∧ sigN N w < sigN N (.dot g w)

theorem push (N : ℕ) (g w : LTerm) (xs : List LTerm) :
    evalL N (.dot g (wrap xs w)) =
      evalL N (wrap (xs.map (.dot g)) (.dot g w)) := by
  induction xs with
  | nil => rfl
  | cons f xs IH =>
    change evalL N (.dot g (.dot f (wrap xs w))) =
      evalL N (.dot (.dot g f) (wrap (xs.map (.dot g)) (.dot g w)))
    rw [dyadicLD]
    change Proofs.III25.value (2^N) (evalL N (.dot g f)) (evalL N (.dot g (wrap xs w))) = _
    rw [IH]
    rfl

theorem wrap_sig {N a : ℕ} {xs : List LTerm} {w : LTerm}
    (W : sigN N w = a) (H : ∀ x ∈ xs, a < sigN N x) :
    sigN N (wrap xs w) = a := by
  induction xs with
  | nil => exact W
  | cons f xs IH =>
    change sigN N (.dot f (wrap xs w)) = a
    rw [sigN_app,IH (fun x X => H x (by simp [X]))]
    exact actN_fix (H f (by simp))

/-- All factors fixing the first orbit point can be moved into an outer
shell. The core has strictly advancing first values. This is an exact
finite-table equality, not just a dominance approximation. -/
theorem separate {N : ℕ} (w : LTerm) (W : sigN N w < N) :
    ∃ core xs, Core N core ∧ sigN N core = sigN N w ∧
      (∀ x ∈ xs, sigN N w < sigN N x) ∧
      evalL N (wrap xs core) = evalL N w := by
  induction w with
  | gen => exact ⟨.gen,[],trivial,rfl,by simp,rfl⟩
  | dot g w _ IH =>
    have W' : sigN N w ≤ sigN N (.dot g w) := by
      rw [sigN_app]
      exact actN_ge (sigN_le N w)
    obtain ⟨c,xs,C,E,H,R⟩ := IH (W'.trans_lt W)
    by_cases High : sigN N w < sigN N g
    · have Same : sigN N (.dot g w) = sigN N w := by rw [sigN_app,actN_fix High]
      refine ⟨c,g::xs,C,E.trans Same.symm,?_,?_⟩
      · intro x X
        rcases List.mem_cons.mp X with rfl|X
        · exact Same ▸ High
        · exact Same ▸ H x X
      · change Proofs.III25.value (2^N) (evalL N g) (evalL N (wrap xs c)) = _
        rw [R]
        rfl
    · have Rise : sigN N w < sigN N (.dot g w) := by
        rw [sigN_app]
        exact moves_active (a:=g) (by omega : sigN N g ≤ sigN N w) (W'.trans_lt W)
      have Match : sigN N (.dot g c) = sigN N (.dot g w) := by
        rw [sigN_app,sigN_app,E]
      refine ⟨.dot g c,xs.map (.dot g),⟨C,by rwa [E,Match]⟩,Match,?_,?_⟩
      · intro f F
        obtain ⟨x,X,rfl⟩ := List.mem_map.mp F
        rw [sigN_app,sigN_app]
        exact actN_strict_active (a:=g) (H x X) ((sigN_app N g w) ▸ W)
      · rw [←push]
        change Proofs.III25.value (2^N) (evalL N g) (evalL N (wrap xs c)) = _
        rw [R]
        rfl

theorem core_depth {N : ℕ} (w : LTerm) (P : Core N w) :
    rightDepth w ≤ sigN N w := by
  induction w with
  | gen => simp [rightDepth]
  | dot g w _ IH =>
    have A := IH P.1
    have B := P.2
    change rightDepth w + 1 ≤ sigN N (.dot g w)
    omega

/-- The full word on the middle face has an observationally exact
four-factor core, followed only by words of critical index above four. -/
theorem middle_core {N : ℕ} {w : LTerm} (L : 4<N) (W : Pair N 4 256 w) :
    ∃ c xs, Core N c ∧ sigN N c = 4 ∧ rightDepth c ≤ 4 ∧
      (∀ x ∈ xs, 4 < sigN N x) ∧ evalL N (wrap xs c) = evalL N w := by
  obtain ⟨c,xs,C,E,H,R⟩ := separate w (W.1.symm ▸ L)
  exact ⟨c,xs,C,E.trans W.1,(core_depth c C).trans_eq (E.trans W.1),
    fun x X => W.1 ▸ H x X,R⟩

#print axioms push
#print axioms separate
#print axioms middle_core

end LogicUnity.CrossRepo.DotWitnessReverseOrbitShell
