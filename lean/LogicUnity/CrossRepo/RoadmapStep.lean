import LogicUnity.CrossRepo.RoadmapDiagonal

/-! What the one-step inequality in REPLY actually tests. -/
namespace LogicUnity.CrossRepo.RoadmapStep
open LogicUnity.CrossRepo AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA LaverFBridge Proofs.III25

def sep (N : ℕ) (a : LTerm) := evalL N a ≠ 2^N

theorem sep_iff {N : ℕ} {a : LTerm} : sep N a ↔ sigN N a < N :=
  (not_congr (sigN_zero a le_rfl)).trans not_le

def test (M N : ℕ) := actN N LTerm.gen (M-1) < N

/-- Exact for all right arguments, sufficient on the generator orbit. -/
theorem test_iff {M N : ℕ} (h : 0 < M) :
    test M N ↔ ∀ a, sep M a → sep N (.dot .gen a) := by
  constructor
  · intro t a old
    have mn : M ≤ N := by
      by_contra! l
      unfold test at t
      rw [actN_sat (show N ≤ M-1 by omega)] at t
      exact (lt_irrefl _ t)
    have lt := sep_iff.mp old
    rw [sigN_project mn] at lt
    have le : sigN N a ≤ M-1 := by omega
    rw [sep_iff,sigN_app]
    exact (actN_mono N .gen le).trans_lt t
  · intro all
    have old : sep M (dyadic (M-1)) := by
      unfold sep
      have lt : 2^(M-1) < (2:ℕ)^M :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) lt.le]
      exact lt.ne
    exact sep_iff.mp (all _ old)

/-- It suffices to check the single dyadic at each step and the base case. -/
theorem sufficient (b : ℕ → ℕ) (init : sep (b 2) (uL 2))
    (step : ∀ r ≥ 2, test (b r) (b (r+1))) :
    ∀ r ≥ 2, sep (b r) (uL r) := by
  intro r hr
  induction r,hr using Nat.le_induction with
  | base => exact init
  | succ r hr ih =>
    have h : 0 < b r := (Nat.zero_le _).trans_lt (sep_iff.mp ih)
    exact (test_iff h).mp (step r hr) _ ih
end LogicUnity.CrossRepo.RoadmapStep
#print axioms LogicUnity.CrossRepo.RoadmapStep.test_iff
#print axioms LogicUnity.CrossRepo.RoadmapStep.sufficient

namespace LogicUnity.CrossRepo.RoadmapStep
open LogicUnity.CrossRepo AppReverseF RoadmapDiagonal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed QiEvaluator
open LogicUnity.Lanes.AstraA2

/-- Completeness plus an upper bound suffices. No attainment or F hypothesis. -/
def batch (r D : ℕ) : Prop :=
  ∀ P : Pat, Valid P → P.length ≤ r → ∃ w, Computes P r w ∧ w ≤ D

variable {r D m x w : ℕ} {P : Pat}

theorem short (b : batch r D) (v : Valid P) (l : P.length < r)
    (co : Computes P r w) : w < D := by
  obtain ⟨_,run,bd⟩ := b _ (succExt_valid v) (by rw [succExt_length]; exact l)
  obtain ⟨u,t,r1,r2,le⟩ := twice v run
  exact (co.functional r1).le.trans_lt (r2.input_lt_output.trans_le (le.trans bd))

/-- Even moving the input inside the advance window cannot compress a maximizer. -/
theorem no_compression (b : batch r D) (v : Valid P) (st : Stable P)
    (co : Computes P m w) (d : ℕ) (room : P.length + d + 1 < r)
    (small : m ≤ tower Nat.succ d r) : w < D := by
  obtain ⟨z,run,_⟩ := b _ (succExt_valid (succExtN_valid v d))
    (by rw [succExt_length,succExtN_length]; exact room.le)
  obtain ⟨y,t,r1,r2,le⟩ := twice (succExtN_valid v d) run
  obtain ⟨u,h⟩ := extract v d r2
  have my := small.trans (major v d r1)
  have wu : w ≤ u := by
    rcases my.eq_or_lt with rfl|l
    · exact (co.functional h).le
    · exact (co.input_strictMono h v st l).le
  have strict := short b (succExt_valid (succExtN_valid v d))
    (by rw [succExt_length,succExtN_length]; exact room) run
  exact (wu.trans ((first v h d r2).trans le)).trans_lt strict

theorem advance_excluded (b : batch r D) (v : Valid P) (st : Stable P)
    (co : Computes P m w) (d : ℕ) (room : x + P.length + (d+3) ≤ r) (hx : 0 < x)
    (small : m ≤ tower Nat.succ (d+2) x) : w < D := by
  have good : Good Nat.succ := ⟨fun _ _ h => Nat.succ_le_succ h, Nat.lt_succ_self⟩
  have cost : P.length + (d+2) + 1 < r := by clear small; omega
  have xr : x ≤ r := by clear small; omega
  have top : m ≤ tower Nat.succ (d+2) r := small.trans ((tower_good good (d+2)).mono xr)
  exact no_compression b v st co (d+2) cost top

end LogicUnity.CrossRepo.RoadmapStep
#print axioms LogicUnity.CrossRepo.RoadmapStep.short
#print axioms LogicUnity.CrossRepo.RoadmapStep.advance_excluded
