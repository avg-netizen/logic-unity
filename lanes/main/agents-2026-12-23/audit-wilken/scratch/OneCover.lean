import LogicUnity.CrossRepo.HeightRichWilkenMuTowerExact
import LogicUnity.CrossRepo.Wilken2021W25Evaluator
import LogicUnity.CrossRepo.Wilken2021Thm336FinalReach
namespace AuditWilken
open Ordinal Order Set
open LogicUnity.CrossRepo LogicUnity.CrossRepo.Wilken2021
open Wilken2021W23LexCover
abbrev O := Ordinal.{0}

variable {t g b : O} {s : List O}

/-- No covering from g reaches a larger epsilon number if there is none in (g, μ_g]. -/
theorem no_eps_cover (eg : IsE1 g) (N : ∀ y, IsEps y → g < y → ¬ y ≤ muBase t g)
    (p : CovPath t g b s) : IsTheta0 (baseΩ g) b → IsEps b → ¬ g < b := by
  induction p with
  | start => exact fun _ _ h => lt_irrefl _ h
  | @step b i s hi hm p ih =>
    intro hb eb lt
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [loc_zero, baseΩ_zero] at hm
      exact N b eb lt hm
    · have e := loc_pos_eps eg hb h hi
      exact ih (loc_isTheta0 (baseLadder eg) hb h) e.1 e.2

/-- Then the only covering from g to b > g is (g,b), and it needs b ≤ μ_g. -/
theorem one_cover (eg : IsE1 g) (N : ∀ y, IsEps y → g < y → ¬ y ≤ muBase t g)
    (hb : IsTheta0 (baseΩ g) b) (lt : g < b) (p : CovPath t g b s) :
    s = [g,b] ∧ b ≤ muBase t g := by
  cases p with
  | start => exact (lt_irrefl _ lt).elim
  | step hi hm p =>
    rename_i i s; rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [loc_zero, baseΩ_zero] at hm p
      cases p with
      | start => exact ⟨rfl, hm⟩
      | step hi' => rw [show locLen (baseΩ g) g = 0 from locLen_Omega0] at hi'; exact (Nat.not_lt_zero _ hi').elim
    · have e := loc_pos_eps eg hb h hi
      exact (no_eps_cover eg N p (loc_isTheta0 (baseLadder eg) hb h) e.1 e.2).elim

/-- Below the Bachmann-Howard ordinal the printed `mts` and the repaired covering are the same. -/
theorem same_cover (eg : IsEps g) (B : g < DotWilkenHeight.towerID 1)
    (hb : IsTheta0 (baseΩ g) b) (lt : g < b) (hm : b ≤ muBase 1 g) :
    mts 1 g b = [g,b] ∧ lexCover 1 g b = [g,b] := by
  have E : IsE1 g := .inr eg
  have N : ∀ y, IsEps y → g < y → ¬ y ≤ muBase 1 g := fun y ey l h =>
    (h.trans_lt (HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one eg B)).not_ge
      (HeightStopsTerminalCaps.nextEps_le_of_lt_eps l ey)
  have m := mts_direct (t := 1) E hb lt hm
  refine ⟨m, ?_⟩
  have ex : CovPath 1 g b ([g] ++ [b]) :=
    .step (i := 0) (one_le_locLen (baseLadder E) hb lt) (by rwa [loc_zero, baseΩ_zero])
      (by rw [loc_zero, baseΩ_zero]; exact .start)
  exact (one_cover E N hb lt (lexCover_spec E hb ⟨_, ex⟩).1).1

/-- Hence the printed and the repaired auxiliary sequence `h` coincide there. -/
theorem same_h {p : List O} (eg : IsEps g) (B : g < DotWilkenHeight.towerID 1) (r : evalBase g = 1)
    (hb : g < b → IsTheta0 (baseΩ g) b ∧ b ≤ muBase 1 g) : repairedH b p g = hOp b p g := by
  unfold repairedH hOp
  split_ifs with h
  · obtain ⟨e, f⟩ := same_cover eg B (hb h).1 h (hb h).2
    rw [r, e, f]
  · rfl
  · rfl
#print axioms same_cover
#print axioms same_h
end AuditWilken
