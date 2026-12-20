import LogicUnity.CrossRepo.RealizeTapeSupply

/-!
# A table-independent finite test for the input lining

The cutoff for each test of a three-entry row is computed by the row
solver. The answer is valid at every table containing the endpoints.
-/

namespace LogicUnity.CrossRepo.RealizeTapeCost
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed RawCallOrder
open Proofs.III25 AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open AppFiniteLimitTransport AppSingleLevelPathBudget RealizeFiniteOrbits
open RealizeAdmittedChart RealizeTapeRecognition RealizeTapeMinimum
open AppMixedSuffix (valid_bounded)
set_option linter.unusedSectionVars false
variable {K N c m n t x y u : ℕ} {P Q : Pat} {xs : List ℕ} {w : LTerm}

def testLine (c x : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (c < x ∧ x = y)
  | m+1, y => (List.range (y+1)).any fun t =>
      testLine c x m t && (RealizeRowSolver.witness [c,t,y] 1).isSome

theorem step_line (r : Lined K c m x t) {a : LTerm} 
    (p : actN K a c = t) (q : actN K a t = y) :
    c < t ∧ t ≤ y := by
  have l := (AppFiniteLimitTransport.Lined.start r).trans_le (AppFiniteLimitTransport.Lined.le r)
  have h := actN_mono K a l.le
  rw [p,q] at h
  exact ⟨l,h⟩

theorem line_iff (a : y < K) : testLine c x m y = true ↔ Lined K c m x y := by
  induction m generalizing y with
  | zero => rw [testLine,decide_eq_true_eq];rfl
  | succ m ih =>
    simp only [testLine,List.any_eq_true,List.mem_range,Bool.and_eq_true]
    constructor
    · rintro ⟨t,l,d,q⟩
      have b := ih (y:=t) (by omega)
      have r := b.mp d
      have u := (AppFiniteLimitTransport.Lined.start r).trans_le (AppFiniteLimitTransport.Lined.le r)
      obtain ⟨w,h⟩ := (witness_at (N:=K) (xs:=[c,t,y]) (by simp;omega) 1).mp q
      exact ⟨t,r,w,h.1.choose_spec,h.2 0 (by simp),h.2 1 (by simp)⟩
    · rintro ⟨t,r,w,d,p,q⟩
      obtain ⟨u,l⟩ := step_line r p q
      refine ⟨t,by omega,(ih (l.trans_lt a)).mpr r,?_⟩
      apply (witness_at (N:=K) (xs:=[c,t,y]) (by simp;omega) 1).mpr
      refine ⟨w,⟨by simp,d⟩,?_⟩
      intro i h
      simp only [List.length_cons,List.length_nil] at h
      have : i ≤ 1 := by omega
      interval_cases i
      · exact p
      · exact q

theorem line_stable (a : y < K) (b : y < N) : Lined K c m x y ↔ Lined N c m x y :=
  (line_iff a).symm.trans (line_iff b)

theorem depth_eq {v : LTerm} (e : evalL (t+1) w = evalL (t+1) v) :
    depth t w = depth t v := by
  rw [depth,depth,←evalL_proj t w,←evalL_proj t v,e]


end LogicUnity.CrossRepo.RealizeTapeCost

#print axioms LogicUnity.CrossRepo.RealizeTapeCost.line_iff
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.line_stable
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.depth_eq

