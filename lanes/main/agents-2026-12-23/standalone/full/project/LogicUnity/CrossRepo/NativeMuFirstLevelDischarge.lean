-- Origin: logic-unity, module LogicUnity.CrossRepo.NativeMuFirstLevelDischarge; 49 of 190 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.NativeMuFirstLevel
import LogicUnity.CrossRepo.RelativeBelowEpsilonCaps

/-! # NativeMuFirstLevelDischarge

8 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.NativeMuFirstLevel:
`nextEps_spec`, `shortBefore_nextEps`, `firstRelativePair_of_dot`, `terminalCap_lt_next_of_mu_lt'`,
`PairUpTo`, `nativeChainIndex_one_isLeast'`.
-/

namespace LogicUnity.CrossRepo.NativeMuFirstLevel

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open LogicUnity.CrossRepo.DotAnswerCoreWall (O A rel1 rel2 rel1_refl rel1_trans rel2_le_rel1)

open LogicUnity.CrossRepo.DotWilkenHeight

open LogicUnity.CrossRepo.RnKappaRecursion

open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)

open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)

open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)

open LogicUnity.CrossRepo.RelativeBelowEpsilon (NextEps relKappa_nextEps component_lt_nextEps no_rel2_below_nextEps min1_short_below_nextEps)

open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)

open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (relKappa_relativeIndex)

theorem nextEps_spec (α : O) : NextEps α (nextEps α) :=
  ⟨lt_nextEps α, nextEps_isEps α, fun _ h1 h2 e => (nextEps_le_of_lt_eps h1 e).not_gt h2⟩

/-- **Link 3 discharges `BelowNextRelative` at every epsilon base.** -/
theorem belowNextRelative {α : O} (ep : (ω : O) ^ α = α) : BelowNextRelative α := by
  have hρ := addIndec_of_eps ep
  have hl := nextEps_spec α
  refine ⟨?_, fun r rl c h => component_lt_nextEps hρ hl rl h,
    fun x y xy r => no_rel2_below_nextEps hρ hl xy r⟩
  obtain ⟨K, Kl⟩ := relKappa_nextEps hρ hl
  have I := relKappa_relativeIndex K
  rwa [Kl] at I

/-- **Dot's `ShortBefore ρ (nextEps ρ)` holds** for every additively indecomposable base: no
relative component rooted at a positive point below the next epsilon number reaches twice its root.
This is the one hypothesis left in `DotRelativeFirstPairExact.firstPair_at_firstEps`. -/
theorem shortBefore_nextEps {ρ : O} (hρ : AddIndec ρ) :
    ∀ y, 0 < y → y < nextEps ρ → ¬ rel1 ρ (relRoot ρ y) (relRoot ρ y + relRoot ρ y) := by
  intro y y0 yl r
  have p := hρ.pos
  have c0 := relRoot_pos p y0
  have cl : relRoot ρ y < nextEps ρ := (relRoot_le (rel1_refl ρ y)).trans_lt yl
  obtain ⟨L, -, S⟩ := min1_short_below_nextEps hρ (nextEps_spec ρ) (relRoot_minimal p) cl
  have le := L.2 r
  rcases S with e | s
  · rw [e] at le
    exact (lt_add_of_pos_right _ c0).not_ge le
  · exact s.not_ge le

/-- The conclusion of Dot's `firstPair_at_firstEps` (proper pair `α⁺·ω <₂ α⁺·(ω+1)`, least source and
least target), with the rail `α⁺ ≤₁ α⁺·ω` (`dS` in its proof), gives `FirstRelativePair α`. -/
theorem firstRelativePair_of_dot {α : O} (p : 0 < α)
    (dS : rel1 α (nextEps α) (nextEps α * ω))
    (dot : (nextEps α * ω < nextEps α * (ω + 1) ∧ rel2 α (nextEps α * ω) (nextEps α * (ω + 1))) ∧
      ∀ a b, (a < b ∧ rel2 α a b) → nextEps α * ω ≤ a ∧ nextEps α * (ω + 1) ≤ b) :
    FirstRelativePair α :=
  ⟨rel1_trans p dS (rel2_le_rel1 dot.1.2), dot.1.2, fun x y xy r => (dot.2 x y ⟨xy, r⟩).2⟩

/-- **Unconditional.** `μ_α < α⁺` keeps the terminal chart below `α⁺`. -/
theorem terminalCap_lt_next_of_mu_lt' {R : Rows} (hR : presents (· ≤ 2) false R)
    {α η : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (h : (ω : O) ^ η = muVal R α) (small : η < nextEps α) :
    terminalCap R α η < nextEps α :=
  terminalCap_lt_next_of_mu_lt hR aa ep (belowNextRelative ep) h small

/-- Link 4 at every epsilon index up to `β`. -/
def PairUpTo (β : O) : Prop := ∀ α ≤ β, (ω : O) ^ α = α → FirstRelativePair α

theorem firstLevelRelUpTo_of_pair {β : O} (H : PairUpTo β) : FirstLevelRelUpTo β :=
  fun α h e => { toBelowNextRelative := belowNextRelative e, toFirstRelativePair := H α h e }

/-- **`nativeChainIndex 1` is the least epsilon `α < A` with `α⁺ ≤ μ_α`** (link 4 assumed). -/
theorem nativeChainIndex_one_isLeast' {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α} (nativeChainIndex 1) :=
  nativeChainIndex_one_isLeast hR (firstLevelRelUpTo_of_pair H)

end LogicUnity.CrossRepo.NativeMuFirstLevel
