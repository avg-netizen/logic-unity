import LogicUnity.CrossRepo.ConeDownSTowerEps0Descent
import LogicUnity.CrossRepo.ConeDownOpusObstruction
import R1Calculator

/-!
# CONE (Down Direction) — Floor Elimination for `TopBridgeAt` and `SStartAt` Below `Bheight`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2 `SStart` and general
`O ≤ Bheight`) under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerFloorElimination`.

## Main Results

1. **Floor-Indexed Upgrade and Tower (`Section 1`):**
   Every step of the `CONE` Down bridge-to-level pipeline lifts verbatim to an arbitrary
   floor `r₀ : O`:
   - `multiStrongKAt_mono_r`: upward floor monotonicity `r₀ ≤ r₁`.
   - `multiStrongKAt_pendingK_succ` / `multiStrongKAt_pendingK_mono_n`: monotonicity in the
     `pendingK` index `n ≤ m`.
   - `multiStrongKAt_tower`: floor-`r₀` tower from `ΩN N` to `capN N` on `pendingK 1 (n + 1) .z`
     (via `towerKF`).
   - `multiStrongKAt_upgrade_omegaN_iter` / `multiStrongKAt_upgrade_omegaN_top`: floor-`r₀`
     Hull Collapse Upgrade from `psiN N (N - 1) (capN N)` to `ΩN N`.

2. **Floor-Indexed Reflection, `nodeF` Orbit Invariance, and `Bheight` (`Section 2`):**
   - `strongExtKF_reflect_at` and `psiN_le_evalM_nodeF_pendingK_extAt`: at any floor `r₀` and
     any starting tree `x` with `r₀ ≤ evalM 0 x`, `StrongExtKF N 0 _ r₀ α (one (pendingK 1 n .z))`
     yields `psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z x)`.
   - `evalM_nodeF_iterate_eq`: for any `g : U (sig 0)` with `IncK 0 0 g` and any `j : ℕ`,
     `evalM 0 (nodeF g .z (g^[j] .z)) = evalM 0 (nodeF g .z .z)`.
     In particular, `evalM_nodeF_pendingK_self_eq` gives
     `evalM 0 (nodeF (pendingK 0 n) .z (pendingK 0 n .z)) = evalM 0 (nodeF (pendingK 0 n) .z .z)`.
   - `bheight_eq_iSup_pendingK` and `lt_bheight_iff_exists_pendingK`:
     `Bheight = ⨆ k, evalM 0 (pendingK 0 k .z)`, so `r₀ < Bheight ↔ ∃ k, r₀ ≤ evalM 0 (pendingK 0 k .z)`.

3. **Floor Elimination for `TopBridgeAt`, `Down`, and `SStartAt` (`Section 3`):**
   - `stepB_levelN_of_topBridgeAt_tight`: for `k ≤ n + 2` and `r₀ ≤ evalM 0 (pendingK 0 k .z)`,
     `TopBridgeAt N n hN r₀ → L N < H (n + 3)` (zero loss compared to `r₀ = 0`).
   - `stepB_levelN_of_topBridgeAt`: for any `k` and `r₀ ≤ evalM 0 (pendingK 0 k .z)`,
     `TopBridgeAt N n hN r₀ → L N < H (max n k + 3)`.
   - `topBridgeAt_level_of_lt_bheight`: for any `r₀ < Bheight`,
     `TopBridgeAt N n hN r₀ → ∃ m, L N < H m`.
   - `topBridgeAt_depth` and `not_topBridgeAt_of_large`: the Opus depth obstruction persists at
     every floor `r₀ ≤ evalM 0 (pendingK 0 k .z)`: `N < 2 ^ (max n k + 4) + 1`.
   - `down_of_topBridgeAt` and `hasRankRaw_bo_O_of_topBridgeAt`: general `O ≤ Bheight` (`Down`)
     follows from `∀ N ≥ 2, ∃ n r₀, r₀ < Bheight ∧ TopBridgeAt N n hN r₀` (even with `N`-dependent
     floors `< Bheight`).
   - `level_two_of_sStartAt_of_le_four` / `level_two_of_sStartAt_of_lt_bheight`: `SStartAt r₀`
     at ANY floor `r₀ < Bheight` yields `∃ m, L 2 < H m` (and `L 2 < H 5` whenever
     `r₀ ≤ evalM 0 (pendingK 0 4 .z)`), eliminating the need to descend from `r₀` to `0`.

4. **Bypassing the `threshA0` Descent Barrier and Sharpness at `ΩN 1` (`Section 4`):**
   - `threshA0_lt_psiN_one_capN_one`, `threshA0_lt_pendingK_two`, `threshA0_lt_bheight`:
     unconditionally in ZFC, `threshA0 < psiN 1 0 (capN 1) < evalM 0 (pendingK 0 2 .z) < Bheight`.
   - `level_two_of_sStartAt_threshA0`, `level_two_of_sStartAt_H_zero`, `level_two_of_sStartAt_H_one`:
     although exact floor-0 equivalence `SStartAt r₀ ↔ SStart` breaks at `r₀ = threshA0`
     (`ConeDownSTowerEps0Descent`), `SStartAt threshA0`, `SStartAt (H 0)`, and `SStartAt (H 1)`
     all directly yield `L 2 < H 5`.
   - `topBridgeAt_omegaN_one` and `bheight_lt_omegaN_one`: at `r₀ = ΩN 1` (`Bheight < ΩN 1`),
     `TopBridgeAt N n hN (ΩN 1)` holds vacuously and unconditionally in ZFC for all `N ≥ 2, n : ℕ`,
     showing the floor upper bound `< Bheight` (at least `< ΩN 1`) is strictly necessary.

5. **`R1Calculator` `< ε₀` Verification and Axiom Audit (`Section 5`).**

Honest scope: this module does NOT prove `SStart`, `SStartAt r₀` (for any `r₀ < Bheight`),
`TopBridge 2 2`, `L 2 < H 5`, or `O ≤ Bheight`. It eliminates the floor-descent step for
every floor `r₀ < Bheight` and proves sharpness at `r₀ = ΩN 1`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerFloorElimination

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownTransfer2

private abbrev O := Ordinal.{0}
private noncomputable abbrev CH (m : ℕ) : O := ConeDownOpusObstruction.H m

/-! ## Section 1: Floor-Indexed Upgrade and Tower -/

section FloorIndexedUpgrade

/-- Upward floor monotonicity for `MultiStrongKAt`: raising the floor weakens the predicate. -/
theorem multiStrongKAt_mono_r {N k : ℕ} {hkN : k < N} {r₀ r₁ t : O} {T : Tree (sig (k + 1))}
    (hr : r₀ ≤ r₁) (h : MultiStrongKAt N k hkN r₀ t T) :
    MultiStrongKAt N k hkN r₁ t T :=
  fun m => (stageT N k hkN m).weaken (h m) hr le_rfl

/-- Floor-indexed tower (`t → nfp (ω ^ ·) (t + 1)`) via `towerKF` at arbitrary floor `r₀`. -/
theorem multiStrongKAt_tower_nfp {N k : ℕ} {hkN : k < N} {r₀ t : O} {u : Tree (sig (k + 1))}
    (h : MultiStrongKAt N k hkN r₀ t u) :
    MultiStrongKAt N k hkN r₀ (Ordinal.nfp (fun x : O => ω ^ x) (t + 1))
      (nodeF (seedK (k + 1)) .z u) := by
  have ht := towerKF (N := N) (k := k) (hkN := hkN) (p := r₀) (t := t) (P := one u) h
  intro m
  apply (stageT N k hkN m).project (ht m)
  rintro x _ _ rfl
  exact ⟨nodeF (seedK (k + 1)) .z u, ⟨u, rfl, rfl⟩, (stageT N k hkN m).refl x _⟩

/-- Floor-indexed `capN N` tower at `k = 0`: from `ΩN N` on `pendingK 1 n .z` to
`StrongExtKF N 0 _ r₀ (capN N) (one (pendingK 1 (n + 1) .z))`. -/
theorem multiStrongKAt_tower {N n : ℕ} (hN : 2 ≤ N) {r₀ : O}
    (h : MultiStrongKAt N 0 (by omega) r₀ (ΩN N) (pendingK 1 n .z)) :
    StrongExtKF N 0 (by omega) r₀ (capN N) (one (pendingK 1 (n + 1) .z)) := by
  have hcap : MultiStrongKAt N 0 (by omega) r₀ (capN N)
      (nodeF (seedK 1) .z (pendingK 1 n .z)) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    have heq : capN N = Ordinal.nfp (fun x : O => ω ^ x) (ΩN N + 1) := by
      have h1 := epsilon_omegaN_succ_add_one (N - 1)
      have hcapN : capN N = ε_ (ΩN ((N - 1) + 1) + 1) := by
        conv_lhs => rw [hN_eq]
        rfl
      rw [hcapN, h1, ← hN_eq]
    rw [heq]
    exact multiStrongKAt_tower_nfp h
  apply (stageT N 0 (by omega) 0).project (hcap 0)
  rintro x _ _ rfl
  refine ⟨_, rfl, ?_⟩
  rw [stageT_r]
  exact stageRel_nodeF_seedK_pendingK_le_succ 0 n x

/-- One-step monotonicity of `MultiStrongKAt` in the `pendingK` index `n → n + 1`. -/
theorem multiStrongKAt_pendingK_succ {N k n : ℕ} {hkN : k < N} {r₀ t : O}
    (h : MultiStrongKAt N k hkN r₀ t (pendingK (k + 1) n .z)) :
    MultiStrongKAt N k hkN r₀ t (pendingK (k + 1) (n + 1) .z) := by
  have hcap := multiStrongKAt_tower_nfp h
  intro m
  have hproj : (stageT N k hkN m).R r₀ (Ordinal.nfp (fun x : O => ω ^ x) (t + 1))
      (one (pendingK (k + 1) (n + 1) .z)) := by
    apply (stageT N k hkN m).project (hcap m)
    rintro x _ _ rfl
    refine ⟨_, rfl, ?_⟩
    rw [stageT_r]
    exact stageRel_nodeF_seedK_pendingK_le_succ k n x
  have hle : t ≤ Ordinal.nfp (fun x : O => ω ^ x) (t + 1) :=
    (lt_add_one t).le.trans (Ordinal.le_nfp (fun x : O => ω ^ x) (t + 1))
  exact (stageT N k hkN m).weaken hproj le_rfl hle

/-- Monotonicity of `MultiStrongKAt` in the `pendingK` index `n ≤ m`. -/
theorem multiStrongKAt_pendingK_mono_n {N k n m : ℕ} {hkN : k < N} {r₀ t : O}
    (hnm : n ≤ m) (h : MultiStrongKAt N k hkN r₀ t (pendingK (k + 1) n .z)) :
    MultiStrongKAt N k hkN r₀ t (pendingK (k + 1) m .z) := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact multiStrongKAt_pendingK_succ ih

/-- Floor-indexed iterated upgrade (`b → ΩN (j + 1)`) at arbitrary floor `r₀`. -/
theorem multiStrongKAt_upgrade_omegaN_iter {N k j : ℕ} (hkj : k < j) (hjN : j < N)
    {r₀ b : O} {T : Tree (sig (k + 1))}
    (hb_lo : baseN j < b) (hrb : GenReflect [baseN N] (fsN N j) b (capN N))
    (hT : MultiStrongKAt N k (by omega) r₀ b T) :
    MultiStrongKAt N k (by omega) r₀ (ΩN (j + 1)) T := by
  have hkN : k < N := by omega
  intro m
  have hpart : PartK k (stageT N k hkN m).r (stageT N k hkN m).R (one T) r₀ b :=
    ⟨_, hT m, fun x _ v hv => ⟨v, hv, (stageT N k hkN m).refl x v⟩⟩
  refine (stageT N k hkN m).join ⟨r₀, le_rfl, b, hpart⟩ ?_
  intro a _ qa ha_lt z hz hc
  have hz_b : z < b := (hull_collapse_upgrade_iter hkj hjN ha_lt hb_lo hrb hc).2 hz
  exact ⟨r₀, qa, b, hz_b, hpart⟩

/-- Floor-indexed top-level upgrade (`psiN N (N - 1) (capN N) → ΩN N`) at every floor `r₀`. -/
theorem multiStrongKAt_upgrade_omegaN_top {N k : ℕ} (hN : 2 ≤ N) (hk : k < N - 1)
    {r₀ : O} {T : Tree (sig (k + 1))}
    (hT : MultiStrongKAt N k (by omega) r₀ (psiN N (N - 1) (capN N)) T) :
    MultiStrongKAt N k (by omega) r₀ (ΩN N) T := by
  have hspec := genPsi_spec (N - 1) [baseN N] (fsN N (N - 1)) (capN N)
    (baseN_lt_omegaN_succ (N - 1))
  have hup := multiStrongKAt_upgrade_omegaN_iter (N := N) (k := k) (j := N - 1)
    hk (by omega) hspec.1 hspec.2.2 hT
  have hN_eq : N - 1 + 1 = N := by omega
  rwa [hN_eq] at hup

/-- Exact equivalence at `N = 2, k = 0` for every floor `r₀`. -/
theorem multiStrongKAt_omegaN_two_iff_psiN_capN_two (r₀ : O) (T : Tree (sig 1)) :
    MultiStrongKAt 2 0 (by omega) r₀ (ΩN 2) T ↔
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (capN 2)) T := by
  constructor
  · intro h m
    have hspec := genPsi_spec 1 [baseN 2] (fsN 2 1) (capN 2) (baseN_lt_omegaN_succ 1)
    exact (stageT 2 0 (by omega) m).weaken (h m) le_rfl hspec.2.1.le
  · intro h
    exact multiStrongKAt_upgrade_omegaN_top (N := 2) (k := 0) (by omega) (by omega) h

end FloorIndexedUpgrade

/-! ## Section 2: Floor-Indexed Reflection, `nodeF` Orbit Invariance, and `Bheight` -/

section ReflectionAndBheight

/-- Floor-indexed `strongExtK_reflect_at`: at any floor `r₀` and any starting tree `x`
with `r₀ ≤ evalM k x`, `StrongExtKF N k hkN r₀ α (one (pendingK (k + 1) n .z))` reflects
`evalM k (nodeF (pendingK k (n + 1)) .z x)` at target `α`. -/
theorem strongExtKF_reflect_at {N k n : ℕ} {hkN : k < N} {r₀ α : O}
    (hT : StrongExtKF N k hkN r₀ α (one (pendingK (k + 1) n .z)))
    {x : Tree (sig k)} (hx : r₀ ≤ evalM k x) :
    evalM k x < evalM k (nodeF (pendingK k (n + 1)) .z x) ∧
    GenReflect [baseN N] (fsN N k) (evalM k (nodeF (pendingK k (n + 1)) .z x)) α := by
  have hmu_r : (extBodiesK N k hkN).R r₀ (ΩN (k + 1)) (one (muK k)) :=
    (extBodiesK N k hkN).weaken (muK_rank_ext N k hkN) (zero_le (a := r₀)) le_rfl
  have hb := hT le_rfl hmu_r
  have hpend_r : (groundK N k).R r₀ 0 (one (pendingK k n)) :=
    (groundK N k).weaken (pendingK_base N k n) (zero_le (a := r₀)) le_rfl
  have hg : BaseK N k r₀ (bill 0 (bill (ΩN (k + 1)) α))
      (pair (fun g b => b g) (one (pendingK k n))
        (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))) :=
    hb.2 le_rfl hpend_r
  have hmem : pair (fun g b => b g) (one (pendingK k n))
      (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))
      (pendingK k (n + 1)) :=
    ⟨pendingK k n, rfl, readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z),
      ⟨muK k, rfl, pendingK (k + 1) n .z, rfl, rfl⟩, rfl⟩
  have horb := orbitK_nodeF hg hmem (x := x) hx
  have hlow : α ≤ bill 0 (bill (ΩN (k + 1)) α) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  exact ⟨horb.1, horb.2.down hlow⟩

/-- Floor-indexed collapse bound: if `StrongExtKF N 0 hN r₀ α (one (pendingK 1 n .z))`
and `r₀ ≤ evalM 0 x`, then `psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z x)`. -/
theorem psiN_le_evalM_nodeF_pendingK_extAt {N n : ℕ} {hN : 0 < N} {r₀ α : O}
    (hT : StrongExtKF N 0 hN r₀ α (one (pendingK 1 n .z)))
    {x : Tree (sig 0)} (hx : r₀ ≤ evalM 0 x) :
    psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z x) := by
  have horb := strongExtKF_reflect_at hT hx
  have hgt0 : baseN 0 < evalM 0 (nodeF (pendingK 0 (n + 1)) .z x) := by
    have h0 : (0 : O) ≤ evalM 0 x := zero_le (a := _)
    simpa [baseN] using h0.trans_lt horb.1
  exact genPsi_le hgt0 horb.2

/-- Exact `evalM 0` invariance of `nodeF g .z` under shifting the starting tree along
the orbit `g^[j] .z`, for any `g : U (sig 0)` with `IncK 0 0 g`. -/
theorem evalM_nodeF_iterate_eq {g : U (sig 0)} (hg : IncK 0 0 g) (j : ℕ) :
    evalM 0 (nodeF g .z (g^[j] .z)) = evalM 0 (nodeF g .z .z) := by
  have hstep : ∀ (x : Tree (sig 0)), evalM 0 x ≤ evalM 0 (g x) := fun x =>
    (hg x (zero_le (a := evalM 0 x))).le
  have hmono : ∀ (a b : ℕ), a ≤ b → evalM 0 (g^[a] .z) ≤ evalM 0 (g^[b] .z) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  have hdy_iter : ∀ (m : ℕ), dy g (g^[j] .z) m = g^[2 ^ m + j] .z := by
    intro m
    simp only [dy, ← Function.iterate_add_apply]
  simp only [DotConeOwnerComposition.nodeF.eq_def]
  rw [evalM_lim_tree, evalM_lim_tree]
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    have hle : 2 ^ (m + 1) + j ≤ 2 ^ (m + j + 2) := by
      have h1 : 2 ^ (m + 1) ≤ 2 ^ (m + j + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : j ≤ 2 ^ (m + j + 1) := by
        have hlt : m + j + 1 < 2 ^ (m + j + 1) := Nat.lt_two_pow_self
        omega
      have h3 : 2 ^ (m + j + 2) = 2 ^ (m + j + 1) + 2 ^ (m + j + 1) := by
        rw [Nat.pow_succ]; omega
      omega
    have hev : evalM 0 (dy g (g^[j] .z) (m + 1)) ≤ evalM 0 (dy g .z (m + j + 2)) := by
      rw [hdy_iter, dy]
      exact hmono _ _ hle
    exact hev.trans (Ordinal.le_iSup (fun n => evalM 0 (dy g .z (n + 1))) (m + j + 1))
  · refine Ordinal.iSup_le fun m => ?_
    have hev : evalM 0 (dy g .z (m + 1)) ≤ evalM 0 (dy g (g^[j] .z) (m + 1)) := by
      rw [hdy_iter, dy]
      exact hmono _ _ (Nat.le_add_right _ _)
    exact hev.trans (Ordinal.le_iSup (fun n => evalM 0 (dy g (g^[j] .z) (n + 1))) m)

/-- Special case `j = 1`, `g = pendingK 0 n`:
`evalM 0 (nodeF (pendingK 0 n) .z (pendingK 0 n .z)) = evalM 0 (nodeF (pendingK 0 n) .z .z)`. -/
theorem evalM_nodeF_pendingK_self_eq (n : ℕ) :
    evalM 0 (nodeF (pendingK 0 n) .z (pendingK 0 n .z)) =
    evalM 0 (nodeF (pendingK 0 n) .z .z) := by
  have hinc : IncK 0 0 (pendingK 0 n) := (evalM_seedK_lt_pendingK_and_inc 0 n).2
  simpa using evalM_nodeF_iterate_eq hinc 1

/-- `fundamentalTree m = pendingK 0 (2 ^ (m + 1) - 1) .z`. -/
theorem fundamentalTree_eq_pendingK_zero (m : ℕ) :
    DotConeCompactRank.fundamentalTree m = pendingK 0 (2 ^ (m + 1) - 1) .z := by
  have hpos : 0 < 2 ^ (m + 1) := Nat.pow_pos (by norm_num)
  have hsucc : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
  unfold DotConeCompactRank.fundamentalTree DotConeCompactRank.compactTree
  rw [hsucc]
  rfl

/-- `Bheight` is the supremum of `evalM 0 (pendingK 0 k .z)` over `k : ℕ`. -/
theorem bheight_eq_iSup_pendingK :
    DotConeCompactRank.Bheight = ⨆ k : ℕ, evalM 0 (pendingK 0 k .z) := by
  unfold DotConeCompactRank.Bheight
  simp_rw [← evalM_zero_level]
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    rw [fundamentalTree_eq_pendingK_zero]
    exact Ordinal.le_iSup (fun k : ℕ => evalM 0 (pendingK 0 k .z)) (2 ^ (m + 1) - 1)
  · refine Ordinal.iSup_le fun k => ?_
    have hk_le : k ≤ 2 ^ (k + 1) - 1 := by
      have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    have h1 : evalM 0 (pendingK 0 k .z) ≤ evalM 0 (pendingK 0 (2 ^ (k + 1) - 1) .z) :=
      evalM_pendingK_mono 0 hk_le .z
    rw [← fundamentalTree_eq_pendingK_zero] at h1
    exact h1.trans (Ordinal.le_iSup (fun m => evalM 0 (DotConeCompactRank.fundamentalTree m)) k)

/-- An ordinal `r₀` is strictly below `Bheight` iff it is bounded by `evalM 0 (pendingK 0 k .z)`
for some `k : ℕ`. -/
theorem lt_bheight_iff_exists_pendingK {r₀ : O} :
    r₀ < DotConeCompactRank.Bheight ↔ ∃ k : ℕ, r₀ ≤ evalM 0 (pendingK 0 k .z) := by
  rw [bheight_eq_iSup_pendingK]
  constructor
  · intro h
    rw [Ordinal.lt_iSup_iff] at h
    rcases h with ⟨k, hk⟩
    exact ⟨k, hk.le⟩
  · rintro ⟨k, hk⟩
    have hlt : evalM 0 (pendingK 0 k .z) < evalM 0 (pendingK 0 (k + 1) .z) :=
      evalM_pendingK_lt_succ 0 k .z
    exact (hk.trans_lt hlt).trans_le
      (Ordinal.le_iSup (fun j : ℕ => evalM 0 (pendingK 0 j .z)) (k + 1))

end ReflectionAndBheight


/-! ## Section 3: Floor Elimination for `TopBridgeAt` and `SStartAt` -/

section FloorElimination

/-- Floor-indexed top bridge: `TopBridge N n hN` with arbitrary floor `r₀ : O`.
At `r₀ = 0`, this is definitionally `TopBridge N n hN`. -/
def TopBridgeAt (N n : ℕ) (hN : 2 ≤ N) (r₀ : O) : Prop :=
  MultiStrongKAt N 0 (by omega) r₀ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)

theorem topBridgeAt_zero_iff (N n : ℕ) (hN : 2 ≤ N) :
    TopBridgeAt N n hN 0 ↔ TopBridge N n hN :=
  Iff.rfl

/-- `TopBridgeAt` is upward-monotone in the floor `r₀`: raising the floor weakens the predicate. -/
theorem topBridgeAt_mono_r {N n : ℕ} {hN : 2 ≤ N} {r₀ r₁ : O} (hr : r₀ ≤ r₁)
    (h : TopBridgeAt N n hN r₀) : TopBridgeAt N n hN r₁ :=
  multiStrongKAt_mono_r hr h

/-- **Tight Floor-Elimination Theorem for `TopBridgeAt` (zero loss when `k ≤ n + 2`):**
If `TopBridgeAt N n hN r₀` holds at ANY floor `r₀ ≤ evalM 0 (pendingK 0 k .z)` with `k ≤ n + 2`,
then `L N < CH (n + 3)` — the exact same bound as `r₀ = 0`. -/
theorem stepB_levelN_of_topBridgeAt_tight {N n k : ℕ} (hN : 2 ≤ N) {r₀ : O}
    (hk : k ≤ n + 2)
    (hr : r₀ ≤ evalM 0 (pendingK 0 k .z))
    (h : TopBridgeAt N n hN r₀) :
    L N < CH (n + 3) := by
  have h_omega : MultiStrongKAt N 0 (by omega) r₀ (ΩN N) (pendingK 1 n .z) :=
    multiStrongKAt_upgrade_omegaN_top hN (by omega) h
  have h_cap : StrongExtKF N 0 (by omega) r₀ (capN N) (one (pendingK 1 (n + 1) .z)) :=
    multiStrongKAt_tower hN h_omega
  have hx : r₀ ≤ evalM 0 (pendingK 0 (n + 2) .z) :=
    hr.trans (evalM_pendingK_mono 0 hk .z)
  have hpsi : psiN N 0 (capN N) ≤
      evalM 0 (nodeF (pendingK 0 (n + 2)) .z (pendingK 0 (n + 2) .z)) :=
    psiN_le_evalM_nodeF_pendingK_extAt h_cap hx
  rw [evalM_nodeF_pendingK_self_eq (n + 2)] at hpsi
  have hlt : evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) <
      evalM 0 (DotConeCompactRank.fundamentalTree (n + 3)) :=
    evalM_nodeF_pendingK_lt_fundamentalTree (n + 1)
  have hLN : L N ≤ psiN N 0 (capN N) := index_level_le_psiN (by omega)
  have hlt' : evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) < CH (n + 3) := by
    simpa only [CH, ConeDownOpusObstruction.H, ← evalM_zero_level] using hlt
  exact (hLN.trans hpsi).trans_lt hlt'

/-- **General Floor-Elimination Theorem for `TopBridgeAt`:**
If `TopBridgeAt N n hN r₀` holds at ANY floor `r₀ ≤ evalM 0 (pendingK 0 k .z)`,
then `L N < CH (max n k + 3)`. -/
theorem stepB_levelN_of_topBridgeAt {N n k : ℕ} (hN : 2 ≤ N) {r₀ : O}
    (hr : r₀ ≤ evalM 0 (pendingK 0 k .z))
    (h : TopBridgeAt N n hN r₀) :
    L N < CH (max n k + 3) := by
  have hM : TopBridgeAt N (max n k) hN r₀ :=
    multiStrongKAt_pendingK_mono_n (le_max_left n k) h
  exact stepB_levelN_of_topBridgeAt_tight hN (by omega) hr hM

/-- **Floor-Elimination Theorem for any floor `r₀ < Bheight`.** -/
theorem topBridgeAt_level_of_lt_bheight {N n : ℕ} (hN : 2 ≤ N) {r₀ : O}
    (hr : r₀ < DotConeCompactRank.Bheight)
    (h : TopBridgeAt N n hN r₀) :
    ∃ m : ℕ, L N < CH m := by
  rcases lt_bheight_iff_exists_pendingK.mp hr with ⟨k, hk⟩
  exact ⟨max n k + 3, stepB_levelN_of_topBridgeAt hN hk h⟩

/-- Depth obstruction persists for `TopBridgeAt` at any floor `r₀ ≤ evalM 0 (pendingK 0 k .z)`:
`N < 2 ^ (max n k + 4) + 1`. -/
theorem topBridgeAt_depth {N n k : ℕ} (hN : 2 ≤ N) {r₀ : O}
    (hr : r₀ ≤ evalM 0 (pendingK 0 k .z))
    (h : TopBridgeAt N n hN r₀) :
    N < 2 ^ (max n k + 4) + 1 := by
  have h1 : L N < CH (max n k + 3) := stepB_levelN_of_topBridgeAt hN hr h
  have h2 : CH (max n k + 3) < L (2 ^ (max n k + 3 + 1) + 1) :=
    ConeUpBuchholzBound.fundamentalTree_height_lt_index_level (max n k + 3)
  have hlt : L N < L (2 ^ (max n k + 4) + 1) := h1.trans h2
  exact (ConeBuchholzLevels.index_level_strictMono.lt_iff_lt).mp hlt

/-- Any fixed `n` and floor `r₀ ≤ evalM 0 (pendingK 0 k .z)` fails `TopBridgeAt N n hN r₀`
for all `N ≥ 2 ^ (max n k + 4) + 1`. -/
theorem not_topBridgeAt_of_large {N n k : ℕ} (hN : 2 ^ (max n k + 4) + 1 ≤ N) {r₀ : O}
    (hr : r₀ ≤ evalM 0 (pendingK 0 k .z)) :
    ¬ TopBridgeAt N n
      (by
        have hpow : 1 ≤ 2 ^ (max n k + 4) := Nat.one_le_pow _ _ (by omega)
        omega) r₀ := by
  have h2N : 2 ≤ N := by
    have hpow : 1 ≤ 2 ^ (max n k + 4) := Nat.one_le_pow _ _ (by omega)
    omega
  intro h
  have hlt := topBridgeAt_depth h2N hr h
  omega

/-- **General `O ≤ Bheight` (`Down`) from `TopBridgeAt` with level-dependent floors `< Bheight`.**
Even if the floor `r₀` grows with `N` (as long as `r₀ < Bheight` at each `N`),
existence of `TopBridgeAt N n hN r₀` for all `N ≥ 2` suffices for `Down` (`O ≤ Bheight`). -/
theorem down_of_topBridgeAt
    (h : ∀ N, (hN : 2 ≤ N) → ∃ n r₀, r₀ < DotConeCompactRank.Bheight ∧ TopBridgeAt N n hN r₀) :
    Down := by
  rw [down_iff_levels]
  intro N hN
  rcases h N hN with ⟨n, r₀, hr, htb⟩
  exact topBridgeAt_level_of_lt_bheight hN hr htb

/-- Equivalent `HasRankRaw Named.bo O` form of `down_of_topBridgeAt`. -/
theorem hasRankRaw_bo_O_of_topBridgeAt
    (h : ∀ N, (hN : 2 ≤ N) → ∃ n r₀, r₀ < DotConeCompactRank.Bheight ∧ TopBridgeAt N n hN r₀) :
    LogicUnity.TrackA.Raw.HasRankRaw LogicUnity.Lanes.AstraA.Named.bo DotBuchholzReference.O :=
  down_iff_bo.mp (down_of_topBridgeAt h)

/-- **Floor Elimination for `SStartAt` (Level 2, general `k`):**
If `SStartAt r₀` holds at ANY floor `r₀ ≤ evalM 0 (pendingK 0 k .z)`,
then `L 2 < CH (max 2 k + 3)`. -/
theorem level_two_of_sStartAt_of_le_pendingK {k : ℕ} {r₀ : O}
    (hr : r₀ ≤ evalM 0 (pendingK 0 k .z))
    (hs : SStartAt r₀) :
    TopBridgeAt 2 2 le_rfl r₀ ∧ L 2 < CH (max 2 k + 3) := by
  have htb : TopBridgeAt 2 2 le_rfl r₀ := multiStrongKAt_pendingK_of_sStartAt hs
  exact ⟨htb, stepB_levelN_of_topBridgeAt le_rfl hr htb⟩

/-- **Tight Level 2 Floor Elimination:** for ANY floor `r₀ ≤ evalM 0 (pendingK 0 4 .z)`,
`SStartAt r₀` yields `L 2 < CH 5` directly (exact same bound as `SStartAt 0`, zero descent needed). -/
theorem level_two_of_sStartAt_of_le_four {r₀ : O}
    (hr : r₀ ≤ evalM 0 (pendingK 0 4 .z))
    (hs : SStartAt r₀) :
    TopBridgeAt 2 2 le_rfl r₀ ∧ L 2 < CH 5 := by
  have htb : TopBridgeAt 2 2 le_rfl r₀ := multiStrongKAt_pendingK_of_sStartAt hs
  exact ⟨htb, stepB_levelN_of_topBridgeAt_tight le_rfl le_rfl hr htb⟩

/-- **General Level 2 Floor Elimination:** `SStartAt r₀` at ANY floor `r₀ < Bheight`
already proves `∃ m, L 2 < CH m` (no descent to `r₀ = 0` is ever needed). -/
theorem level_two_of_sStartAt_of_lt_bheight {r₀ : O}
    (hr : r₀ < DotConeCompactRank.Bheight)
    (hs : SStartAt r₀) :
    ∃ m : ℕ, L 2 < CH m :=
  topBridgeAt_level_of_lt_bheight le_rfl hr (multiStrongKAt_pendingK_of_sStartAt hs)

end FloorElimination

/-! ## Section 4: Bypassing the `threshA0` Descent Barrier and Sharpness at `ΩN 1` -/

section BarrierBypassAndSharpness

/-- Unconditional ZFC upper bound `threshA0 < psiN 1 0 (capN 1)` (same `ConeUpUnaryPsiN`
argument as `ConeDownTransfer2`'s `threshA0 < psiN 2 0 (capN 2)`, carried out at `N = 1`). -/
theorem threshA0_lt_psiN_one_capN_one : threshA0 < psiN 1 0 (capN 1) := by
  let g₀ : U (sig 0) := zeroK 0 (muK 0) (seedK 0)
  let M : ℕ → O := fun _ => psiN 1 0 0 + 1
  have hcp0 : ConeUpUnaryPsiN.cardProxy 1 0 = psiN 1 0 0 := by simp [ConeUpUnaryPsiN.cardProxy]
  have hM0_lt_Ω1 : M 0 < ΩN 1 :=
    ConeUpUnaryPsiN.add_one_lt_of_E (omegaN_succ_E 0) (psiN_spec 1 0 0).2.1
  have hM0_pos : (0 : O) < M 0 :=
    (zero_le (a := psiN 1 0 0)).trans_lt (lt_add_one _)
  have hV : ConeUpUnaryPsiN.ValidM 1 1 M := by
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact ⟨by rw [hcp0]; exact lt_add_one _, hM0_lt_Ω1,
      ConeUpUnaryPsiN.hullBelow_zero 1 M (M 0), hM0_pos⟩
  have hseed := ConeUpUnaryPsiN.reflectU_seed (N := 1) (r := 0) (by omega)
    (ConeUpUnaryPsiN.readyOk_R0 1) none (bounded_none 0) M
  have hmu := ConeUpUnaryPsiN.reflectC_mu (N := 1) (r := 0) (by omega)
    (ConeUpUnaryPsiN.readyOk_R0 1) none (bounded_none 0) M
  have hbaseH : baseN 1 ∈ ConeUpUnaryPsiN.HullBelow 1 1 M :=
    fun _ _ => GenHull.c (List.mem_singleton_self _)
  have hzero := ConeUpUnaryPsiN.reflectC_zero (N := 1) (r := 0) (by omega)
    (ConeUpUnaryPsiN.readyOk_R0 1) none (bounded_none 0) hbaseH hmu
  have h0_H : (0 : O) ∈ ConeUpUnaryPsiN.HullBelow 1 1 M :=
    fun m hm => GenHull.old (hV m hm).2.2.2
  have hg0_u := hzero M 0 (seedK 0)
    (fun _ _ => le_refl _) hV h0_H hseed
  have hsum_H : (0 : O) + ω ^ (baseN 1 + baseN 1) ∈
      ConeUpUnaryPsiN.HullBelow 1 1 M :=
    fun m hm => GenHull.add (h0_H m hm)
      (GenHull.exp (GenHull.add (hbaseH m hm) (hbaseH m hm)))
  have hu := hmu M ((0 : O) + ω ^ (baseN 1 + baseN 1)) g₀
    (fun _ _ => le_refl _) hV hsum_H hg0_u
  have h0_lt_psi1 : (0 : O) < psiN 1 0 1 := ep (psiN_E 1 0 1)
  have hM0_lt_psi1 : M 0 < psiN 1 0 1 := by
    have h01 : psiN 1 0 0 < psiN 1 0 1 :=
      psiN_lt_of_hull zero_lt_one (GenHull.old h0_lt_psi1)
    exact ConeUpUnaryPsiN.add_one_lt_of_E (psiN_E 1 0 1) h01
  have ht : ConeUpUnaryPsiN.InTree 1 0 M
      (psiN 1 0 (1 + ω ^ (((0 : O) + ω ^ (baseN 1 + baseN 1)) + ω ^ baseN 1)))
      (muK 0 g₀ .z) :=
    hu M 1 (fun _ _ => le_refl _) hV (ConeUpUnaryPsiN.hullBelow_one (ConeUpUnaryPsiN.validM_pos hV))
      hM0_lt_psi1 0 .z h0_lt_psi1 (ConeUpUnaryPsiN.hullBelow_zero 1 M 0)
      (ConeUpUnaryPsiN.inTree_z 1 0 M 0)
  have hle : threshA0 ≤
      psiN 1 0 (1 + ω ^ (((0 : O) + ω ^ (baseN 1 + baseN 1)) + ω ^ baseN 1)) := by
    have heq : nodeF g₀ .z .z = muK 0 g₀ .z := rfl
    rw [threshA0, heq, evalM_zero_level]
    exact ConeUpUnaryPsiN.height_le_of_inTree ht
  have hbase_lt : baseN 1 < capN 1 := baseN_lt_capN 1
  have hbb_lt : ω ^ (baseN 1 + baseN 1) < capN 1 :=
    pow (capN_E 1) (plus (capN_E 1) hbase_lt hbase_lt)
  have hsum_lt : ((0 : O) + ω ^ (baseN 1 + baseN 1)) + ω ^ baseN 1 < capN 1 := by
    simpa using plus (capN_E 1) hbb_lt (pow (capN_E 1) hbase_lt)
  have harg_lt : 1 + ω ^ (((0 : O) + ω ^ (baseN 1 + baseN 1)) + ω ^ baseN 1) < capN 1 :=
    plus (capN_E 1) (big (capN_E 1)) (pow (capN_E 1) hsum_lt)
  have hbase_mem : GenHull [baseN 1] (fsN 1 0) (psiN 1 0 (capN 1)) (baseN 1) :=
    GenHull.c (List.mem_singleton_self _)
  have h0_mem : GenHull [baseN 1] (fsN 1 0) (psiN 1 0 (capN 1)) 0 :=
    GenHull.old (ep (psiN_E 1 0 (capN 1)))
  have harg_mem : GenHull [baseN 1] (fsN 1 0) (psiN 1 0 (capN 1))
      (1 + ω ^ (((0 : O) + ω ^ (baseN 1 + baseN 1)) + ω ^ baseN 1)) :=
    GenHull.add
      (by simpa [opow_zero] using GenHull.exp h0_mem)
      (GenHull.exp (GenHull.add (GenHull.add h0_mem (GenHull.exp (GenHull.add hbase_mem hbase_mem)))
        (GenHull.exp hbase_mem)))
  exact hle.trans_lt (psiN_lt_of_hull harg_lt harg_mem)

/-- Unconditional ZFC bound `threshA0 < evalM 0 (pendingK 0 2 .z)`. -/
theorem threshA0_lt_pendingK_two : threshA0 < evalM 0 (pendingK 0 2 .z) := by
  have h1 : threshA0 < psiN 1 0 (capN 1) := threshA0_lt_psiN_one_capN_one
  have h2 : psiN 1 0 (capN 1) ≤ evalM 0 (nodeF (pendingK 0 1) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_ext (N := 1) (n := 0) (by omega) (stepB_level1 0)
  have h3 : evalM 0 (nodeF (pendingK 0 1) .z .z) < evalM 0 (pendingK 0 2 .z) :=
    evalM_nodeF_pendingK_lt_next 0
  exact (h1.trans_le h2).trans h3

/-- Unconditional ZFC bound `threshA0 < Bheight`. -/
theorem threshA0_lt_bheight : threshA0 < DotConeCompactRank.Bheight :=
  lt_bheight_iff_exists_pendingK.mpr ⟨2, threshA0_lt_pendingK_two.le⟩

/-- `CH 0 = evalM 0 (pendingK 0 1 .z)` and `CH 1 = evalM 0 (pendingK 0 3 .z)`. -/
theorem CH_zero_eq_pendingK_one : CH 0 = evalM 0 (pendingK 0 1 .z) := by
  simpa [CH, ConeDownOpusObstruction.H, ← evalM_zero_level] using
    congrArg (evalM 0) (fundamentalTree_eq_pendingK_zero 0)

theorem CH_one_eq_pendingK_three : CH 1 = evalM 0 (pendingK 0 3 .z) := by
  simpa [CH, ConeDownOpusObstruction.H, ← evalM_zero_level] using
    congrArg (evalM 0) (fundamentalTree_eq_pendingK_zero 1)

/-- **Bypassing the `threshA0` floor-descent barrier (Level 2):**
Although exact floor-0 equivalence `SStartAt r₀ ↔ SStart` breaks at `r₀ = threshA0`
(`ConeDownSTowerEps0Descent`), `SStartAt threshA0` ALREADY implies `L 2 < CH 5` directly. -/
theorem level_two_of_sStartAt_threshA0 (hs : SStartAt threshA0) :
    TopBridgeAt 2 2 le_rfl threshA0 ∧ L 2 < CH 5 :=
  level_two_of_sStartAt_of_le_four
    (threshA0_lt_pendingK_two.le.trans (evalM_pendingK_mono 0 (by omega) .z)) hs

/-- `SStartAt (CH 0)` and `SStartAt (CH 1)` both also imply `L 2 < CH 5` directly. -/
theorem level_two_of_sStartAt_H_zero (hs : SStartAt (CH 0)) :
    TopBridgeAt 2 2 le_rfl (CH 0) ∧ L 2 < CH 5 :=
  level_two_of_sStartAt_of_le_four
    (by rw [CH_zero_eq_pendingK_one]; exact evalM_pendingK_mono 0 (by omega) .z) hs

theorem level_two_of_sStartAt_H_one (hs : SStartAt (CH 1)) :
    TopBridgeAt 2 2 le_rfl (CH 1) ∧ L 2 < CH 5 :=
  level_two_of_sStartAt_of_le_four
    (by rw [CH_one_eq_pendingK_three]; exact evalM_pendingK_mono 0 (by omega) .z) hs

/-- **Sharpness of the `r₀ < Bheight` hypothesis:**
At any floor `q ≥ ΩN (k + 1)`, `BaseK N k q t G` holds vacuously for every `t` and `G`. -/
theorem baseK_of_omegaN_succ_le (N k : ℕ) {q : O} (hq : ΩN (k + 1) ≤ q)
    (t : O) (G : U (sig k) → Prop) :
    BaseK N k q t G := by
  refine ⟨?_, ?_⟩
  · intro g _ x hx
    exact absurd ((hq.trans hx).trans_lt (evalM_lt_omegaN_succ k x)) (lt_irrefl _)
  · intro a ha1 ha2 _
    exact absurd ((hq.trans_lt ha1).trans ha2) (lt_irrefl _)

/-- At any floor `q ≥ ΩN (k + 1)`, `(extBodiesK N k hkN).R q t P` holds vacuously for all `t, P`. -/
theorem extBodiesK_of_omegaN_succ_le (N k : ℕ) (hkN : k < N) {q : O} (hq : ΩN (k + 1) ≤ q)
    (t : O) (P : Fam (C (sig k))) :
    (extBodiesK N k hkN).R q t P := by
  constructor
  · intro c _ q' hqq' u _ x hx
    exact absurd (((hq.trans hqq').trans hx).trans_lt (evalM_lt_omegaN_succ k x)) (lt_irrefl _)
  · intro q' v G hqq' _
    exact baseK_of_omegaN_succ_le N k (hq.trans hqq') (bill v t) _

/-- At any floor `q ≥ ΩN 1`, every `stageT N 0 hN m` admits `(q, t)` vacuously on every family `L`. -/
theorem stageT_of_omegaN_one_le (N : ℕ) (hN : 0 < N) (m : ℕ) {q : O} (hq : ΩN 1 ≤ q)
    (t : O) (L : Fam (Tree (sig 1))) :
    (stageT N 0 hN m).R q t L := by
  induction m generalizing q t L with
  | zero =>
    intro q' v G hqq' _
    exact extBodiesK_of_omegaN_succ_le N 0 hN (hq.trans hqq') (bill v t) _
  | succ m ih =>
    intro q' v G hqq' _
    exact ih (hq.trans hqq') (bill v t) _

/-- **Unconditional vacuity at `r₀ = ΩN 1`:**
`TopBridgeAt N n hN (ΩN 1)` holds unconditionally in ZFC for ALL `N ≥ 2` and ALL `n : ℕ`.
Thus the floor bound `r₀ < Bheight` (at least `r₀ < ΩN 1`) in floor elimination cannot be dropped. -/
theorem topBridgeAt_omegaN_one (N n : ℕ) (hN : 2 ≤ N) :
    TopBridgeAt N n hN (ΩN 1) := by
  intro m
  exact stageT_of_omegaN_one_le N (by omega) m le_rfl (psiN N (N - 1) (capN N))
    (one (pendingK 1 n .z))

/-- `Bheight < ΩN 1`: `Bheight` is a countable supremum of countable ordinals `< ΩN 1`. -/
theorem bheight_lt_omegaN_one : DotConeCompactRank.Bheight < ΩN 1 := by
  rw [bheight_eq_iSup_pendingK]
  have hcof : Cardinal.lift.{0, 0} #ℕ < (Ordinal.lift.{0, 0} (ΩN 1)).cof := by
    have h1 : ΩN 1 = (Cardinal.aleph 1).ord := by
      simp [ΩN, Ordinal.omega]
    rw [Ordinal.lift_id, Cardinal.lift_id, h1, Cardinal.isRegular_aleph_one.cof_ord]
    simp
  exact Ordinal.lift_iSup_lt_of_lt_cof hcof (fun k => evalM_lt_omegaN_succ 0 (pendingK 0 k .z))

end BarrierBypassAndSharpness

/-! ## Section 5: Below-`ε₀` `R1Calculator` Verification and Axiom Audit -/

section R1Checks

/-- Mandatory `< ε₀` kernel check via `R1Calculator` (`by decide`). -/
theorem r1_cone_down_stower_floor_elimination_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1Checks

#print axioms stepB_levelN_of_topBridgeAt_tight
#print axioms stepB_levelN_of_topBridgeAt
#print axioms topBridgeAt_level_of_lt_bheight
#print axioms topBridgeAt_depth
#print axioms not_topBridgeAt_of_large
#print axioms down_of_topBridgeAt
#print axioms hasRankRaw_bo_O_of_topBridgeAt
#print axioms level_two_of_sStartAt_of_le_pendingK
#print axioms level_two_of_sStartAt_of_le_four
#print axioms level_two_of_sStartAt_of_lt_bheight
#print axioms threshA0_lt_psiN_one_capN_one
#print axioms threshA0_lt_pendingK_two
#print axioms threshA0_lt_bheight
#print axioms level_two_of_sStartAt_threshA0
#print axioms level_two_of_sStartAt_H_zero
#print axioms level_two_of_sStartAt_H_one
#print axioms topBridgeAt_omegaN_one
#print axioms bheight_lt_omegaN_one
#print axioms r1_cone_down_stower_floor_elimination_check

end LogicUnity.CrossRepo.ConeDownSTowerFloorElimination
