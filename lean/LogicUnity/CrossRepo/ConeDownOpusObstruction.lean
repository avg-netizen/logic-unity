import LogicUnity.CrossRepo.ConeDownStrMVeblen
import LogicUnity.CrossRepo.ConeUpBuchholzBound
import LogicUnity.CrossRepo.ConeBuchholzLevels

/-!
# CONE Down: the exact remaining statement and the one-step obstruction at level 2

`B = O` is `Bheight = O` (`BOFixedPoint.bo_iff_height`), and `Bheight ≤ O` is proved
(`ConeUpBuchholzBound.Bheight_le_O`).  This module states what is left as a proposition about the
native objects only, proves that it is equivalent to the named rank statement, and isolates the
first open case.

* `down_iff_levels` : `O ≤ Bheight ↔ ∀ n ≥ 2, ∃ m, L n < H m`, with `L n = index (level n)` and
  `H m = height (fundamentalTree m)` (no `mass`, no gains).
* `down_iff_bo` : `O ≤ Bheight ↔ HasRankRaw Named.bo O`.
* `lt_height_iff_lt_gain` : `L n < H m ↔ L n < fundamentalGain m` (levels are epsilon numbers).
* `topBridge_depth` : the Gemini lane's sufficient condition at `(N, n)`
  (`MultiStrongK N 0 _ (psiN N (N-1) (capN N)) (pendingK 1 n .z)`) forces `N ≤ 2^(n+4)`;
  so the bridge needs depth `n ≥ log₂ N - 4`, and for each fixed `n` it fails for all large `N`.
* `level_one_input` : `MultiStrongK 2 1 _ (capN 2) (pendingK 2 0 .z)` (from A-R1596).
* `TransferAt` and `level_two_of_transfer` : at `N = 2` the whole remaining gap is one transfer of
  strength across one `readScoped (zeroK 1) (muK 1)` collapse; the input of that transfer is
  `level_one_input`, and its output is the lane's bridge at `N = 2`, which gives `L 2 < H 4`.
-/

namespace LogicUnity.CrossRepo.ConeDownOpusObstruction

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DotBuchholzReference (level index level_sup)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)

private abbrev O := Ordinal.{0}

/-- Carlson's `n`-th cut level as an ordinal. -/
noncomputable abbrev L (n : ℕ) : O := index (level n)

/-- Height of the `m`-th fundamental compact dialogue. -/
noncomputable abbrev H (m : ℕ) : O := DotConeCompactRank.height (DotConeCompactRank.fundamentalTree m)

/-- The remaining half of `B = O`. -/
def Down : Prop := DotBuchholzReference.O ≤ DotConeCompactRank.Bheight

theorem mass_L (n : ℕ) : O9Gain2.mass (L n) = L n := by
  have e : (ω : O) ^ L n = L n := ConeBuchholzLower.E_index_level n
  unfold O9Gain2.mass
  rw [e, e]

/-- Strict comparisons with a level transfer between heights and gains. -/
theorem lt_height_iff_lt_gain (n m : ℕ) : L n < H m ↔ L n < fundamentalGain m := by
  rw [DotConeCompactRank.fundamentalGain_exact m]
  constructor
  · intro h
    exact h.trans_le (DotConeCompactRank.mass_normal.strictMono.id_le _)
  · intro h
    by_contra hc
    have := DotConeCompactRank.mass_normal.monotone (not_lt.mp hc)
    rw [show DotConeCompactRank.mass (L n) = L n from mass_L n] at this
    exact (h.trans_le this).false

theorem L_lt_succ (n : ℕ) : L n < L (n + 1) :=
  ConeBuchholzLevels.index_level_strictMono (Nat.lt_succ_self n)

theorem L_lt_O (n : ℕ) : L n < DotBuchholzReference.O :=
  Ordinal.typein_lt_type _ _

/-- `O ≤ Bheight` iff every level lies strictly below some fundamental height. -/
theorem down_iff_all_levels : Down ↔ ∀ n, ∃ m, L n < H m := by
  constructor
  · intro h n
    have hlt : L n < DotConeCompactRank.Bheight := (L_lt_O n).trans_le h
    exact Ordinal.lt_iSup_iff.mp hlt
  · intro h
    unfold Down
    rw [level_sup]
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨m, hm⟩ := h n
    exact hm.le.trans (Ordinal.le_iSup (fun m => H m) m)

/-- **The exact remaining statement of `B = O`** (levels `0, 1` are below `H 0`). -/
theorem down_iff_levels : Down ↔ ∀ n, 2 ≤ n → ∃ m, L n < H m := by
  rw [down_iff_all_levels]
  constructor
  · exact fun h n _ => h n
  · intro h n
    match n with
    | 0 => exact ⟨0, (lt_height_iff_lt_gain 0 0).2
        ConeBuchholzLevels.index_level_zero_lt_fundamentalGain_zero⟩
    | 1 => exact ⟨0, (lt_height_iff_lt_gain 1 0).2
        ConeBuchholzLevels.index_level_one_lt_fundamentalGain_zero⟩
    | n + 2 => exact h (n + 2) (by omega)

/-- `O ≤ Bheight` is equivalent to the named rank statement `rank (p_BO) = O`. -/
theorem down_iff_bo : Down ↔ HasRankRaw Named.bo DotBuchholzReference.O := by
  constructor
  · exact ConeUpBuchholzBound.hasRankRaw_bo_O_of_O_le_Bheight
  · intro h
    exact (BOFixedPoint.bo_iff_height.mp h).ge

/-! ### The Gemini lane's sufficient condition, and a checked constraint on it -/

/-- The lane's top bridge at `N` (from `ConeDownCrossLevelBridge.cone_down_of_top_psiN_bridge`). -/
def TopBridge (N n : ℕ) (hN : 2 ≤ N) : Prop :=
  MultiStrongK N 0 (by omega) (psiN N (N - 1) (capN N)) (pendingK 1 n .z)

theorem topBridge_level {N n : ℕ} (hN : 2 ≤ N) (h : TopBridge N n hN) : L N < H (n + 3) :=
  (lt_height_iff_lt_gain N (n + 3)).2 (stepB_levelN_of_top_psiN_bridge hN h).2

theorem down_of_topBridge (h : ∀ N (hN : 2 ≤ N), ∃ n, TopBridge N n hN) : Down :=
  down_iff_levels.2 fun N hN => by
    obtain ⟨n, hn⟩ := h N hN
    exact ⟨n + 3, topBridge_level hN hn⟩

/-- **Depth constraint on the lane's bridge.** Combining it with the proved upper bound
`H m < L (2^(m+1)+1)` shows the bridge at `(N, n)` forces `N ≤ 2^(n+4)`. -/
theorem topBridge_depth {N n : ℕ} (hN : 2 ≤ N) (h : TopBridge N n hN) : N ≤ 2 ^ (n + 4) := by
  have h1 := topBridge_level hN h
  have h2 : H (n + 3) < L (2 ^ (n + 3 + 1) + 1) :=
    ConeUpBuchholzBound.fundamentalTree_height_lt_index_level (n + 3)
  have h3 : N < 2 ^ (n + 3 + 1) + 1 :=
    ConeBuchholzLevels.index_level_strictMono.lt_iff_lt.mp (h1.trans h2)
  have e : n + 3 + 1 = n + 4 := by omega
  rw [e] at h3
  omega

/-- For each fixed depth `n`, the bridge fails at every `N > 2^(n+4)`. -/
theorem not_topBridge_of_large {N n : ℕ} (hN : 2 ≤ N) (hlarge : 2 ^ (n + 4) < N) :
    ¬ TopBridge N n hN :=
  fun h => absurd (topBridge_depth hN h) (by omega)

/-! ### The first open case `N = 2`: one transfer across one collapse -/

/-- The input already proved: `pendingK 2 0 .z` has the full level-one strength `capN 2`. -/
theorem level_one_input : MultiStrongK 2 1 (by omega) (capN 2) (pendingK 2 0 .z) := by
  have h := ConeDownStrMVeblen.multiStrongK_pendingK_phiStep (N := 2) (k := 1) (by omega) 0
  rw [ConeDownStrMVeblen.phiStep_one_omegaN_succ 1] at h
  have e : capN 2 = ε_ (ΩN (1 + 1) + 1) := by simp [capN, baseN]
  rw [e]
  exact h

/-- **One-level strength transfer.** Level-`(k+1)` strength `γ` of the pending tree one level up
gives level-`k` strength `psiN N (k+1) γ` of the next pending tree, which is
`readScoped (zeroK (k+1)) (muK (k+1)) (pendingK (k+2) n .z) (pendingK (k+1) n) .z` (`pendingK_succ`).
This is Buchholz's `|D_{k+1} T| = ψ_{k+1}(|T|)` read through the lane's strength tests. -/
def TransferAt (N k : ℕ) (hk : k + 1 < N) : Prop :=
  ∀ (n : ℕ) (γ : O), MultiStrongK N (k + 1) hk γ (pendingK (k + 2) n .z) →
    MultiStrongK N k (by omega) (psiN N (k + 1) γ) (pendingK (k + 1) (n + 1) .z)

/-- The single instance of `TransferAt 2 0` that is needed. -/
def Transfer2 : Prop :=
  MultiStrongK 2 1 (by omega) (capN 2) (pendingK 2 0 .z) →
    MultiStrongK 2 0 (by omega) (psiN 2 1 (capN 2)) (pendingK 1 1 .z)

theorem transfer2_of_transferAt (h : TransferAt 2 0 (by omega)) : Transfer2 :=
  fun hT => h 0 (capN 2) hT

/-- At `N = 2` the instance is the lane's bridge with `n = 1`. -/
theorem transfer2_iff_topBridge : Transfer2 ↔ TopBridge 2 1 le_rfl :=
  ⟨fun h => h level_one_input, fun h _ => h⟩

/-- **Level 2 from the one-step transfer:** `Transfer2 → L 2 < H 4`. -/
theorem level_two_of_transfer (h : Transfer2) : L 2 < H 4 :=
  topBridge_level le_rfl (h level_one_input)

/-- The bridge at `N = 2` is a statement about `strM`: full level-zero strength. -/
theorem topBridge_two_iff_strM (n : ℕ) :
    TopBridge 2 n le_rfl ↔ psiN 2 1 (capN 2) ≤ strM 2 0 (by omega) (pendingK 1 n .z) :=
  multiStrongK_iff_le_strM (by omega) (psiN_spec 2 1 (capN 2)).2.1 _

#print axioms down_iff_levels
#print axioms down_iff_bo
#print axioms lt_height_iff_lt_gain
#print axioms down_of_topBridge
#print axioms topBridge_depth
#print axioms not_topBridge_of_large
#print axioms level_one_input
#print axioms transfer2_iff_topBridge
#print axioms level_two_of_transfer
#print axioms topBridge_two_iff_strM

end LogicUnity.CrossRepo.ConeDownOpusObstruction
