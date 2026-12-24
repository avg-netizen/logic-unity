import LogicUnity.CrossRepo.DotEClosureCommonRootRows
import LogicUnity.CrossRepo.JointPinsClosureHorizonOmega
import LogicUnity.CrossRepo.ClosureEStraddle
/-! check-closure-e: the target written out, and the checked reductions put together. -/
namespace LogicUnity.CrossRepo.CheckClosureE
open JointPins JointPinsCoreLocation JointPinsClosure JointPinsClosureStuckLimit
open JointPinsClosureTerminalPin (TerminalCofinalPin)
open JointPinsSlidingDichotomy JointPinsStageOneBarriers JointPinsOpusRestart JointPinsRoom
open DotEClosureSubcapSweep DotEClosureSubcapCover DotEClosurePacketLayer
open DotEClosurePacketFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The two definitions of `MarkFromRoot` are the same. -/
theorem same_mark (d r v : Ω) :
    GeminiEClosureHorizon.MarkFromRoot d r v ↔ _root_.LogicUnity.CrossRepo.JointPinsClosure.MarkFromRoot d r v :=
  Iff.rfl

/-- The target: the first stage equals the limit iff the first stage is a core point. -/
theorem target (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔ Core (iterCore hreg 1).1 := by
  constructor
  · intro h; rw [h]; exact coreLimit_isCore hreg
  · intro h; exact le_antisymm (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
      (not_lt.mp fun l => by
        have : coreLimit hreg ≤ (iterCore hreg 1).1 := leastStrictBound_le hreg _ (by
          rintro x ⟨_, ⟨n, rfl⟩, hx⟩; exact lt_of_lt_of_le hx (iterCore_le_core hreg h n))
        exact absurd l (not_lt.mpr this))

/-- What a gap leaves, in one statement, with the context kept. -/
theorem left_over (hreg : OmegaRegular Ω) (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j u m p h,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (botElem hreg) q d t δ ∧ ¬PathSuccess (botElem hreg) q d t δ ∧
      MaxPacketCover hreg d r t δ ∧ PacketFarRoof hreg d r a w k c l t δ ∧ LayerEnd c j ∧
      j < u ∧ m ≤ l ∧ NativeAnchoredPrefix d t δ j u ∧ IsGreatest {z | Reach u z} m ∧
      u < p ∧ p ⋖ h ∧ h ≤ m ∧ DirectPin u p h ∧
      (StrictPinFailure u m ∨ AnchorResidual j u p h m δ) := by
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, v, wv, lv, S, J, U, P, N, X, B, L, _, T⟩ :=
    DotEClosurePacketTerminal.gap_forces_terminal_cofinal_pin hreg Gap
  obtain ⟨u, m, p, h, H⟩ := terminal_forces_real_residual hreg B U L X J T
  exact ⟨q, d, t, δ, r, l, a, w, k, c, j, u, m, p, h, S, J, U, P, N, X, B, L, H⟩

/-- The second alternative split once more (`actual_anchor_modes`): what is left are three cases. -/
theorem left_three (hreg : OmegaRegular Ω) (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ d t δ j u m p h, δ ≤ (iterCore hreg 1).1 ∧ j < u ∧ NativeAnchoredPrefix d t δ j u ∧
      IsGreatest {z | Reach u z} m ∧ u < p ∧ p ⋖ h ∧ h ≤ m ∧ DirectPin u p h ∧
      (StrictPinFailure u m ∨
       (∃ A x y, m ⋖ A ∧ A < δ ∧ h < x ∧ y < m ∧ Motion u A x y) ∨
       (∃ x ell, x < m ∧ u < ell ∧ ell ≤ x ∧ ReachCofinal ell m ∧ Reach ell m ∧
         ∀ z < ell, ∃ s, z < s ∧ s < ell ∧ DotEClosureAnchorNative.PinRoot u m x s ∧
           ReachCofinal s s)) := by
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, u, m, p, h, S, J, U, P, N, X, B, L, ju, ml, H, Top,
    up, K, hm, Q, V⟩ := left_over hreg Gap
  refine ⟨d, t, δ, j, u, m, p, h, S, ju, H, Top, up, K, hm, Q, ?_⟩
  rcases V with V | V
  · exact .inl V
  obtain ⟨b, A, x, y, _, _, mA, Aδ, hx, ym, _, _, M, _, _, D⟩ :=
    DotEClosureCapDescent.actual_anchor_modes hreg B U L ju ml H Top up K hm Q V
  rcases D with ⟨M', _⟩ | ⟨ell, ue, ex, C, R, Z⟩
  · exact .inr (.inl ⟨A, x, y, mA, Aδ, hx, ym, M'⟩)
  · exact .inr (.inr ⟨x, ell, M.1.trans ym, ue, ex, C, R, Z⟩)

#print axioms left_three

/-- Under a normal measure the first alternative occurs below the first stage, gap or no gap:
alone, without the context of `left_over`, it contradicts nothing. -/
theorem strict_pin_occurs (M : SubtleOmega.NormalMeasure Ω) :
    ∃ v m, m < (iterCore (normalMeasure_omegaRegular M) 1).1 ∧
      StrictPinFailure v m := by
  obtain ⟨G, GU, charts⟩ := chart_set M
  haveI := (normalMeasure_omegaRegular M).nonempty
  obtain ⟨s, sG, _⟩ := M.above GU (Classical.arbitrary Ω)
  obtain ⟨z, zG, sz⟩ := M.above GU s
  obtain ⟨k, kG, zk⟩ := M.above GU z
  obtain ⟨h, hG, kh⟩ := M.above GU k
  obtain ⟨m, mG, hm⟩ := M.above GU h
  obtain ⟨f, P, L⟩ := DotEClosureOriginBounds.positive_copy_stageOne
    (normalMeasure_omegaRegular M) {s, z, k, h, m}
  have Q := DotEClosureOriginBounds.chart_direct_pin charts sG zG hG sz (zk.trans kh)
  refine ⟨f s, f m, L _ (by simp), f s, f z, f k, f h, le_rfl,
    P.mono _ (by simp) _ (by simp) sz, P.mono _ (by simp) _ (by simp) zk,
    P.mono _ (by simp) _ (by simp) kh, P.mono _ (by simp) _ (by simp) hm, ?_⟩
  exact (P.keep 1 _ _ Q (by intro i hi; interval_cases i <;> simp [cons])).congr
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)

#print axioms strict_pin_occurs
#print axioms same_mark
#print axioms target
#print axioms left_over
#print axioms GeminiEClosureHorizon.gap_beyond_transfinite_layers
#print axioms GeminiEClosureHorizon.gap_at_max_fixed_below
#print axioms JointPinsClosureNoJumpBranch.gap_forces_first_cofinal_horizon
#print axioms DotEClosureCapDescent.actual_anchor_modes
#print axioms DotEClosureCommonRootRows.RootRow.respond
#print axioms DotEClosurePositiveOriginHeight.normal_measure_infinite_origin_height_stage
end LogicUnity.CrossRepo.CheckClosureE
