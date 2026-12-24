import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootMainStage2b
import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.BOPathCalibrateLarge
import LogicUnity.CrossRepo.BOPathProjectionDichotomy

/-! Small theorems for `lanes/main/mixed/EXPOSITION.md`. `missed_heights`, `missed_succ`, `succ_attained`, `heights_attained`, `height_zero`, `counter_not_mixed`
are copied from `lanes/astra/R-roadmap-2/{Boundary,Exchange}.lean`. `mixed_named` puts two theorems of the library together. -/

namespace MixedPage
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse (InLanguage)
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Open
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem translator_computable : Computable₂ (transMixedQ epsStep) := by
  have h : Computable fun p : ℕ × Pat => transMixedQ (fun n => epsStep n) p.1 p.2 := by comp
  exact h

/-- One partial recursive function takes a tape alone, halts exactly on the Mixed tapes over the base ε, and returns a name of the rank. -/
theorem mixed_named : ∃ f : Pat →. CutAddr, Partrec f ∧ (∀ P, (f P).Dom ↔ InLanguage epsStep P) ∧
    ∀ P, ∀ i ∈ f P, ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  have dom (P : Pat) : (∃ fuel i, transMixedQ epsStep fuel P = some i) ↔ InLanguage epsStep P := by
    rw [transMixedQ_domain epsilon_jump, Mixed.Normal.describe, Option.isSome_map]
    exact Mixed.Parse.decode_spec epsilon_jump.toSegment P
  refine ⟨Open.run (transMixedQ epsStep), run_partrec translator_computable, fun P => ?_, fun P i h => ?_⟩
  · rw [← dom, Open.run, Nat.rfindOpt_dom]
    rfl
  · obtain ⟨k, e⟩ := Nat.rfindOpt_spec h
    obtain ⟨_, _, x, r, d, _⟩ := transMixedQ_sound epsilon_jump e
    exact ⟨x, r, d⟩

variable {T : ℕ → Pat} {F : O → O}

/-- Every Mixed tape is valid and has a rank; the rank is an epsilon number from C on and below H. -/
theorem mixed_ranked (g : Jumps T F) {P : Pat} (h : InLanguage T P) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ ω ^ x = x ∧ coreBound ≤ x ∧ x < height F := by
  obtain ⟨p, l, rfl⟩ := h
  have e := Mixed.exact g p l
  exact ⟨(Mixed.literal g p l).1, _, (Mixed.literal g p l).2, e.eps, p.rooted.1 g, Mixed.below_height g p⟩

theorem height_zero : ceilingAt (stage (fun x => ε_ x) 0) = largeVeblen (coreBound+1) := by
  rw [PointerCover.Stack.stage, Function.iterate_zero_apply]
  exact BOPath.Calibration.large_value

theorem missed_heights (g : Jumps T F) (n : ℕ) (p : Mixed) : p.rank F ≠ ceilingAt (stage F n) := by
  by_cases h : n+1 < p.grade
  · exact (Mixed.above g p h).ne'
  · exact (Four.upper g p.shape (le_of_not_gt h)).ne

theorem heights_attained (g : Jumps T F) (n : ℕ) : ∃ P, Valid P ∧ HasRankRaw P (ceilingAt (stage F n)) := by
  have h : Block (factorRows ++ largeRows (lifted T n) (slot factorRows)) (ceilingAt (stage F n)) :=
    (support g n).large.step factor_block core_power (by decide)
  exact ⟨_, h.root.valid, h.rank⟩

theorem missed_succ (g : Jumps T F) (p : Mixed) (l : p.legal) : p.rank F ≠ coreBound+1 := by
  have v := isPrincipal_add_omega0_opow (p.rank F)
  rw [(Mixed.exact g p l).eps] at v
  intro e
  rw [e] at v
  exact (lt_irrefl _) (v (lt_add_one _) (strong.trans (lt_add_one _)))

theorem interior (g : Jumps T F) : coreBound + 1 < ceilingAt F := by
  have v := isPrincipal_add_omega0_opow (ceilingAt F)
  rw [ceiling_eps g] at v
  exact v (ceiling_spec g).1.1 (ceiling_high g)

theorem succ_attained : ∃ P, Valid P ∧ HasRankRaw P (coreBound+1) := by
  have h := large_block
  apply BOPath.Projection.all_spectrum.mpr
  exact (interior epsilon_jump).trans (BOPath.Projection.below_all h.root.valid h.rank)

/-- The four-row tape without a least chart is not Mixed, over any base. -/
theorem counter_not_mixed (T : ℕ → Pat) : ¬ InLanguage T RealizeTapePointwise.Counter.tape := by
  rintro ⟨p, _, h⟩
  have l := congrArg List.length h
  rw [Mixed.tape, List.length_append, show stem.length = 3 by decide, show RealizeTapePointwise.Counter.tape.length = 4 by decide] at l
  have := Mixed.Parse.rows_bound T p
  omega
end MixedPage
#print axioms MixedPage.mixed_named
#print axioms MixedPage.mixed_ranked
#print axioms MixedPage.heights_attained
#print axioms MixedPage.missed_heights
#print axioms MixedPage.missed_succ
#print axioms MixedPage.succ_attained
#print axioms MixedPage.counter_not_mixed
