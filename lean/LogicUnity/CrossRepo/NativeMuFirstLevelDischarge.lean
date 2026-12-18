import LogicUnity.CrossRepo.NativeMuFirstLevelChain
import LogicUnity.CrossRepo.RelativeBelowEpsilonCaps
import LogicUnity.CrossRepo.HeightTowerLocChains

/-!
# A = C, link 5: discharging link 3, and the results with only link 4 left as a hypothesis

`RelativeBelowEpsilon` (link 3, in the repo) proves every field of `BelowNextRelative α` for every
epsilon `α` (`belowNextRelative`). So:

* **unconditional:** `next_le_mu_of_terminal_host'` (a relative pair in the terminal chart forces
  `μ_α ≥ α⁺`), hence `nextEps_le_mu_nativeChainIndex_one`: **`μ_{α₁} ≥ α₁⁺`** for
  `α₁ = nativeChainIndex 1`; `terminalCap_lt_next_of_mu_lt'`; `lhVal_lt_next_of_mu_lt'`
  (the first-level wall law: `μ_α < α⁺` and `κ_α < α⁺` give `lhVal α < α⁺`).
* **with link 4 only** (`FirstRelativePair` at the epsilon indices `≤ α₁`, Dot's claim 0103):
  `nativeChainIndex_one_isLeast'`, `kappa_nativeChainIndex_one'`, `nativeChainIndex_one_mu'`,
  `chainValue_three_eq'`.

`shortBefore_nextEps` proves Dot's remaining hypothesis `ShortBefore ρ (nextEps ρ)` of
`DotRelativeFirstPairExact.firstPair_at_firstEps` (inbox, 2026-12-18 01:31) from link 3, and
`firstRelativePair_of_dot` turns that theorem's conclusion, with the row-one rail `α⁺ ≤₁ α⁺·ω`
built inside its proof, into `FirstRelativePair α`.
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
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (NextEps relKappa_nextEps component_lt_nextEps
  no_rel2_below_nextEps min1_short_below_nextEps)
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

/-! ### Unconditional consequences -/

/-- **Unconditional.** If the terminal chart of an epsilon index `α` holds a relative row-two pair,
then `μ_α ≥ α⁺`. -/
theorem next_le_mu_of_terminal_host' {R : Rows} (hR : presents (· ≤ 2) false R)
    {α t : O} (aa : α < A) (ep : (ω : O) ^ α = α) (F : RelativeChainTop α 0 t)
    (cap : liftChart R α (nuVal R α (muVal R α)) t ≤ lh2 R (nuVal R α (muVal R α))) :
    nextEps α ≤ muVal R α :=
  next_le_mu_of_terminal_host hR aa ep (belowNextRelative ep) F cap

/-- **Unconditional: the component of the least 3-chain has `μ ≥ α₁⁺`.** -/
theorem nextEps_le_mu_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R) :
    nextEps (nativeChainIndex 1) ≤ muVal R (nativeChainIndex 1) := by
  obtain ⟨⟨aa, ep, t, F, cap⟩, -⟩ := native_chain_first_terminal_host hR 0
  exact next_le_mu_of_terminal_host' hR aa ep F cap

/-- **Unconditional.** `μ_α < α⁺` keeps the terminal chart below `α⁺`. -/
theorem terminalCap_lt_next_of_mu_lt' {R : Rows} (hR : presents (· ≤ 2) false R)
    {α η : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (h : (ω : O) ^ η = muVal R α) (small : η < nextEps α) :
    terminalCap R α η < nextEps α :=
  terminalCap_lt_next_of_mu_lt hR aa ep (belowNextRelative ep) h small

/-- **Unconditional first-level wall law.** `μ_α < α⁺` and `κ_α < α⁺` give `lhVal α < α⁺`. -/
theorem lhVal_lt_next_of_mu_lt' {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (small : muVal R α < nextEps α) (κs : kappaVal R α < nextEps α) :
    lhVal α < nextEps α :=
  lhVal_lt_next_of_mu_lt hR aa ep (belowNextRelative ep) small κs

/-! ### With link 4 only -/

/-- Link 4 at every epsilon index up to `β`. -/
def PairUpTo (β : O) : Prop := ∀ α ≤ β, (ω : O) ^ α = α → FirstRelativePair α

theorem firstLevelRelUpTo_of_pair {β : O} (H : PairUpTo β) : FirstLevelRelUpTo β :=
  fun α h e => { toBelowNextRelative := belowNextRelative e, toFirstRelativePair := H α h e }

/-- **`nativeChainIndex 1` is the least epsilon `α < A` with `α⁺ ≤ μ_α`** (link 4 assumed). -/
theorem nativeChainIndex_one_isLeast' {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) :
    IsLeast {α : O | α < A ∧ (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α} (nativeChainIndex 1) :=
  nativeChainIndex_one_isLeast hR (firstLevelRelUpTo_of_pair H)

/-- **`κ` fixes `nativeChainIndex 1`** (link 4 assumed). -/
theorem kappa_nativeChainIndex_one' {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) :
    kappaVal R (nativeChainIndex 1) = nativeChainIndex 1 :=
  kappa_nativeChainIndex_one hR fun β b e => firstLevelRelUpTo_of_pair H β b.le e

/-- **At `α₁ = nativeChainIndex 1`: `μ = α₁⁺`, terminal chart `α₁⁺·(ω+1)`, terminal block at `α₁⁺`**
(link 4 assumed). -/
theorem nativeChainIndex_one_mu' {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) :
    let α := nativeChainIndex 1
    let L := nextEps α
    kappaVal R α = α ∧ muVal R α = L ∧
      lowerChart R α (nuVal R α (muVal R α)) (lhVal α) = L * (ω + 1) ∧
      nuVal R α (muVal R α) = L ∧ lhVal α = L + L * (ω + 1) :=
  nativeChainIndex_one_mu hR (firstLevelRelUpTo_of_pair H)

/-- **`chainValue 3 = α₁⁺·(ω+1)`** (link 4 assumed). -/
theorem chainValue_three_eq' {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) :
    chainValue 3 = nextEps (nativeChainIndex 1) * (ω + 1) :=
  chainValue_three_eq hR (firstLevelRelUpTo_of_pair H)

/-- **`chainValue 3` lies below an epsilon number `X` iff `α₁⁺` does** (link 4 assumed). -/
theorem chainValue_three_lt_eps_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) {X : O} (epX : (ω : O) ^ X = X) :
    chainValue 3 < X ↔ nextEps (nativeChainIndex 1) < X := by
  rw [chainValue_three_eq' hR H]
  constructor
  · exact fun h => le_top.trans_lt h
  · intro h
    have Xp : 0 < X := (nextEps_pos _).trans h
    have lim := eps_limit epX Xp
    have ωL : (ω : O) ≤ nextEps (nativeChainIndex 1) := Ordinal.omega0_le_of_isSuccLimit
      (eps_limit (nextEps_isEps (nativeChainIndex 1)) (nextEps_pos _))
    exact (eps_principal epX).2 h (lim.add_one_lt (ωL.trans_lt h))

/-- **The open case of the HEIGHT lane** (`HeightRichChainUpper`: `chainValue 3 < thetaSup stdΩ 3 0`)
**is the index comparison `α₁⁺ < thetaSup stdΩ 3 0`** (link 4 assumed). -/
theorem chainValue_three_lt_thetaSup_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : PairUpTo (nativeChainIndex 1)) :
    chainValue 3 < Wilken2021.thetaSup Wilken2021.stdΩ 3 0 ↔
      nextEps (nativeChainIndex 1) < Wilken2021.thetaSup Wilken2021.stdΩ 3 0 :=
  chainValue_three_lt_eps_iff hR H (HeightTowerLocChains.isEps_thetaSup 2)

end LogicUnity.CrossRepo.NativeMuFirstLevel

open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms belowNextRelative
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms shortBefore_nextEps
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms firstRelativePair_of_dot
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms nextEps_le_mu_nativeChainIndex_one
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms lhVal_lt_next_of_mu_lt'
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms nativeChainIndex_one_isLeast'
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms kappa_nativeChainIndex_one'
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms nativeChainIndex_one_mu'
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms chainValue_three_eq'
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms chainValue_three_lt_thetaSup_iff
