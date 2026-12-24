import LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure
import LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation
import LogicUnity.CrossRepo.GeminiCrossRootFourRanked
/-! Scratch of N:check-rank-width: the statements in our own words. Not a library file. -/
namespace CheckRankWidth
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier
open BOPath.Projection RoadRankB RoadRankC
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
abbrev O := Ordinal.{0}

/-- (W), literally. -/
def W : Prop := ∃ n : ℕ, ∀ x < stableSup, ∃ (P : Pat) (a : O),
  Valid P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧ HasRankRaw P a ∧ x < a

example : W ↔ ∃ n, Reaches n := Iff.rfl

/-- Widths up to 4 do not work: ranks there are at most 1 (`short_prefix_rank_le_one`). -/
theorem four {n : ℕ} (h : n ≤ 4) : ¬ Reaches n := by
  intro H
  have l : (1 : O) < stableSup := by
    have := extend_stable GeminiRankWidthThreshold.base_valid GeminiRankWidthThreshold.base_stable
      GeminiRankWidthThreshold.base_rank_zero
    rw [zero_add] at this
    exact (one_lt_omega0.trans (omega0_lt_epsilon 0)).trans_le this
  obtain ⟨P, a, v, w, r, k⟩ := H 1 l
  rcases GeminiCrossRootFourRanked.short_prefix_rank_le_one P v
    (fun s m => (w s (List.dropLast_subset _ m)).trans h) with q | q
  · have e := hasRankRaw_unique r q; subst e; exact absurd k (by simp)
  · have e := hasRankRaw_unique r q; subst e; exact k.false

/-- So (W) asks for a width from 5 on. -/
theorem from_five : W ↔ ∃ n, 5 ≤ n ∧ Reaches n := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_, h⟩
    by_contra! l
    exact four (by omega) h
  · rintro ⟨n, _, h⟩; exact ⟨n, h⟩

/-- The part on R without the Gemini module: A-R2047. -/
theorem all_closed {x : O} (h : x < allRankSup) : x + ε₀ ≤ allRankSup := by
  obtain ⟨P, v, r⟩ := all_spectrum.mpr h
  exact extend_all v r

theorem stable_closed {x : O} (h : x < stableSup) : x + ε₀ ≤ stableSup := by
  obtain ⟨P, v, s, r⟩ := stable_spectrum.mpr h
  exact extend_stable v s r

/-- The new part, in words of ranks: at width n ≥ 6 every extension by b < ε₀ stays below. -/
theorem width_closed {n : ℕ} (hn : 6 ≤ n) {P : Pat} {a b : O} (v : Valid P)
    (w : ∀ r ∈ P, r.1.length ≤ n) (r : HasRankRaw P a) (l : b < ε₀) :
    a + b < GeminiRankWidthW.allNarrowSup n :=
  ((isNormal_add_right a).strictMono l).trans_le
    (GeminiRankWidthAllNarrowClosure.allNarrowRanks_add_eps0_le hn ⟨P, v, w, r⟩)

/-- U has the same divisibility, so it separates nothing. -/
theorem both {n : ℕ} (hn : 6 ≤ n) :
    GeminiRankWidthW.allNarrowSup n % ε₀ = 0 ∧ stableSup % ε₀ = 0 :=
  ⟨GeminiRankWidthAllNarrowClosure.allNarrowSup_mod_eps0 hn,
   GeminiRankWidthAllNarrowClosure.mod_eq_zero_of_forall_add_le
    (omega0_pos.trans (omega0_lt_epsilon 0)) fun _ => stable_closed⟩

/-- The first side of A-R2403 holds outright. -/
theorem first_side : (ε_ (1 : O)) < coreBound ∧ coreBound < narrowSup 5 :=
  ⟨GeminiRankWidthFiveCompression.epsilon_one_lt_coreBound,
   GeminiRankWidthFiveCompression.coreBound_lt_narrowSup_five⟩

/-- The continuation, in our words; no rank occurs in it. -/
theorem continuation (n m : ℕ) : ∃ P Q₁ Q₂ Q₃ C R : Pat,
    Valid P ∧ Stable P ∧ (∀ r ∈ P, r.1.length ≤ 5) ∧
    (M P = some Q₁ ∧ M Q₁ = some Q₂ ∧ M Q₂ = some Q₃ ∧ M Q₃ = some C) ∧
    Raw.case C = .limit ∧ E C m = some R ∧
    2 ^ m ≤ (R.filter fun r => 6 + 2 * n < r.1.length).length := by
  obtain ⟨P, A, B, D, C, R, v, s, w, _, a, _, b, _, c, _, d, l, e, k⟩ :=
    GeminiRankWidthFiveContinuation.repeated_wide_five_uncond n m
  exact ⟨P, A, B, D, C, R, v, s, w, ⟨a, b, c, d⟩, l, e, k⟩

end CheckRankWidth
#print axioms CheckRankWidth.four
#print axioms CheckRankWidth.from_five
#print axioms CheckRankWidth.all_closed
#print axioms CheckRankWidth.both
#print axioms CheckRankWidth.width_closed
#print axioms CheckRankWidth.first_side
#print axioms CheckRankWidth.continuation
