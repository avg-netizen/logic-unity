import LogicUnity.CrossRepo.ConeDownSTowerEps0Descent
import LogicUnity.CrossRepo.ConeUpUnaryPsiN
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Direct Floor-`r₀` Bypass Bridge Past `ε₀`, `threshA0`, and `L 1`,
# Sharp `N = 1` Bound on `threshA0`, and Floor-Indexed `[1, B]` Band Elimination Below `ψ₁(0)`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerFloorBypass`:

- **Section 1 (Direct Floor-`r₀` Orbit Reflection & Step-B Bridge for ALL `N ≥ 2`):**
  Proves that `MultiStrongKAt N 0 _ r₀ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)` does NOT need
  descent to floor `r₀ = 0` to yield `L N < H (n + 3)`:
  1. `evalM_nodeF_iterate_eq`: for any globally strict `u : U (sig k)` (`IncK k 0 u`) and any `m : ℕ`,
     shifting the starting point along the orbit leaves the `nodeF` limit unchanged:
     `evalM k (nodeF u .z (u^[m] .z)) = evalM k (nodeF u .z .z)`.
  2. `psiN_le_evalM_nodeF_pendingK_extAt`: for `N > 0` and ANY `r₀ < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)`,
     `StrongExtKF N 0 hN r₀ α (one (pendingK 1 n .z)) → psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)`.
  3. `multiStrongKAt_upgrade_omegaN_top`: generalizes `multiStrongK_upgrade_omegaN_top` to arbitrary
     level-`k` floor `r₀`.
  4. `stepBAt_levelN_of_top_psiN_bridge` & `down_of_topBridgeAt`: for EVERY `N ≥ 2`, `n : ℕ`, and
     `r₀ < evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z)`,
     `MultiStrongKAt N 0 _ r₀ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)` yields
     `StrongExtKF N 0 _ r₀ (capN N) (one (pendingK 1 (n + 1) .z)) ∧ L N < H (n + 3)`.
- **Section 2 (Direct Floor-`r₀` `SStartAt r₀ → L 2 < H 5` Reduction Past `ε₀`, `threshA0`, and `L 1`):**
  1. `level_two_of_sStartAt`: for ANY `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)`, `SStartAt r₀ → L 2 < H 5`.
  2. `threshA0_lt_psiN_one_capN` & `threshA0_lt_howard`: sharpens `ConeDownTransfer2`'s
     `threshA0 < psiN 2 0 (capN 2)` all the way down to `threshA0 < psiN 1 0 (capN 1) ≤ howardThreshold`.
  3. Proves unconditionally that `eps0`, `threshA0`, `psiN 1 0 (capN 1)`, and `L 1` are all strictly
     below `evalM 0 (nodeF (pendingK 0 4) .z .z)`, yielding direct corollaries:
     `SStartAt eps0 → L 2 < H 5`, `SStartAt threshA0 → L 2 < H 5`,
     `SStartAt (psiN 1 0 (capN 1)) → L 2 < H 5`, `SStartAt (L 1) → L 2 < H 5`, and
     `(∃ r₀ ≤ L 1, SStartAt r₀) → L 2 < H 5`.
- **Section 3 (Floor-Indexed `SNodesBAt r₀` / `SNodesTAt r₀` & `[1, B]` Band Elimination at Every `r₀`):**
  Generalizes `ConeDownSTowerBandElimination`'s `[1, B]` band elimination (`B < psiN 2 1 0`) to
  arbitrary level-0 floor `r₀`, reducing `SStartAt r₀` (and hence `L 2 < H 5` whenever
  `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)`) to `SNodesBAt r₀ i` and `SNodesTAt r₀ m i` strictly
  above any chosen `B < psiN 2 1 0` (in particular `B = ΩN 1 * 2`).
- **Section 4 (`R1Calculator` `< ε₀` Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStartAt r₀` for any `r₀`, nor `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. Its contribution is bypassing the floor-`0` descent barrier completely: proving
`SStartAt r₀` at ANY floor up to `L 1` (well past `ε₀` and `threshA0`) already closes `L 2 < H 5`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerFloorBypass

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownStrMTest
open LogicUnity.CrossRepo.ConeDownLaneSTower
open LogicUnity.CrossRepo.ConeDownSTowerNodes
open LogicUnity.CrossRepo.ConeDownSTowerAskObstructions
open LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
open LogicUnity.CrossRepo.ConeDownSTowerBandElimination
open LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
open LogicUnity.CrossRepo.ConeDownSTowerEps0Descent
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownTransfer2
open LogicUnity.CrossRepo.ConeUpUnaryPsiN

private abbrev O := Ordinal.{0}

/-! ### Section 1: Direct Floor-`r₀` Orbit Reflection & Step-B Bridge for ALL `N ≥ 2` -/

section DirectFloorBypass

/-- Shifting the starting tree along the orbit of a globally strict `u : U (sig k)` leaves
`evalM k (nodeF u .z ·)` unchanged. -/
theorem evalM_nodeF_iterate_eq {k : ℕ} {u : U (sig k)} (hu : IncK k 0 u) (m : ℕ) :
    evalM k (nodeF u .z (u^[m] .z)) = evalM k (nodeF u .z .z) := by
  have hmono : StrictMono (fun n : ℕ => evalM k (u^[n] .z)) :=
    strictMono_nat_of_lt_succ fun n => by
      rw [Function.iterate_succ_apply']
      exact hu _ (zero_le (a := _))
  apply le_antisymm
  · simp only [nodeF, evalM_lim_tree]
    refine Ordinal.iSup_le fun n => ?_
    have hrew : dy u (u^[m] .z) (n + 1) = u^[2 ^ (n + 1) + m] .z := by
      simp only [O10Gain2.dy, Function.iterate_add_apply]
    rw [hrew]
    let j : ℕ := 2 ^ (n + 1) + m
    have hlt : 2 ^ (n + 1) + m ≤ 2 ^ (j + 1) := (Nat.lt_two_pow_self (n := j + 1)).le.trans' (by omega)
    exact (hmono.monotone hlt).trans (Ordinal.le_iSup (fun i => evalM k (dy u .z (i + 1))) j)
  · simp only [nodeF, evalM_lim_tree]
    refine Ordinal.iSup_le fun n => ?_
    have hrew : dy u (u^[m] .z) (n + 1) = u^[2 ^ (n + 1) + m] .z := by
      simp only [O10Gain2.dy, Function.iterate_add_apply]
    have hle : evalM k (dy u .z (n + 1)) ≤ evalM k (dy u (u^[m] .z) (n + 1)) := by
      rw [hrew]
      exact hmono.monotone (Nat.le_add_right _ _)
    exact hle.trans (Ordinal.le_iSup (fun i => evalM k (dy u (u^[m] .z) (i + 1))) n)

/-- Every ordinal strictly below `evalM k (nodeF u .z .z)` is dominated by some finite iterate
`evalM k (u^[m] .z)`. -/
theorem exists_iterate_ge_of_lt_nodeF {k : ℕ} {u : U (sig k)} {r₀ : O}
    (hr : r₀ < evalM k (nodeF u .z .z)) :
    ∃ m : ℕ, r₀ ≤ evalM k (u^[m] .z) := by
  rw [nodeF, evalM_lim_tree] at hr
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hr
  exact ⟨2 ^ (n + 1), hn.le⟩

/-- Floor-`r₀` orbit reflection for `pendingK k (n + 1)` from `StrongExtKF N k hkN r₀ α`. -/
theorem strongExtKF_reflect_at {N k n : ℕ} (hkN : k < N) {r₀ α : O}
    (hT : StrongExtKF N k hkN r₀ α (one (pendingK (k + 1) n .z)))
    {x : Tree (sig k)} (hx : r₀ ≤ evalM k x) :
    evalM k x < evalM k (nodeF (pendingK k (n + 1)) .z x) ∧
    GenReflect [baseN N] (fsN N k) (evalM k (nodeF (pendingK k (n + 1)) .z x)) α := by
  have hmu : (extBodiesK N k hkN).R r₀ (ΩN (k + 1)) (one (muK k)) :=
    (extBodiesK N k hkN).weaken (muK_rank_ext N k hkN) (zero_le (a := r₀)) le_rfl
  have hb := hT le_rfl hmu
  have hpend : BaseK N k r₀ 0 (one (pendingK k n)) :=
    (groundK N k).weaken (pendingK_base N k n) (zero_le (a := r₀)) le_rfl
  have hg : BaseK N k r₀ (bill 0 (bill (ΩN (k + 1)) α))
      (pair (fun g b => b g) (one (pendingK k n))
        (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))) :=
    hb.2 le_rfl hpend
  have hmem : pair (fun g b => b g) (one (pendingK k n))
      (pair (readScoped (zeroK k)) (one (muK k)) (one (pendingK (k + 1) n .z)))
      (pendingK k (n + 1)) :=
    ⟨pendingK k n, rfl, readScoped (zeroK k) (muK k) (pendingK (k + 1) n .z),
      ⟨muK k, rfl, pendingK (k + 1) n .z, rfl, rfl⟩, rfl⟩
  have horb := orbitK_nodeF hg hmem hx
  have hlow : α ≤ bill 0 (bill (ΩN (k + 1)) α) :=
    ((right_le_opow _ one_lt_omega0).trans le_add_self).trans
      ((right_le_opow _ one_lt_omega0).trans le_add_self)
  exact ⟨horb.1, horb.2.down hlow⟩

/-- **Direct Floor-`r₀` `psiN` Reflection Bypass:**
For ANY `r₀ < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)`, `StrongExtKF N 0 hN r₀ α` on
`pendingK 1 n .z` directly yields `psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)`
without descending `r₀` to `0`. -/
theorem psiN_le_evalM_nodeF_pendingK_extAt {N n : ℕ} (hN : 0 < N) {r₀ α : O}
    (hr : r₀ < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z))
    (hT : StrongExtKF N 0 hN r₀ α (one (pendingK 1 n .z))) :
    psiN N 0 α ≤ evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
  obtain ⟨m, hm⟩ := exists_iterate_ge_of_lt_nodeF hr
  have horb := strongExtKF_reflect_at hN hT hm
  have hinc : IncK 0 0 (pendingK 0 (n + 1)) := (evalM_seedK_lt_pendingK_and_inc 0 (n + 1)).2
  have heq : evalM 0 (nodeF (pendingK 0 (n + 1)) .z ((pendingK 0 (n + 1))^[m] .z)) =
      evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) :=
    evalM_nodeF_iterate_eq hinc m
  rw [heq] at horb
  have hgt0 : baseN 0 < evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z) := by
    simpa [baseN] using (zero_le (a := evalM 0 ((pendingK 0 (n + 1))^[m] .z))).trans_lt horb.1
  exact genPsi_le hgt0 horb.2

/-- Floor-`r₀` iterated multi-stage upgrade (`b → ΩN (j + 1)`). -/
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

/-- Floor-`r₀` top-level upgrade (`psiN N (N - 1) (capN N) → ΩN N`). -/
theorem multiStrongKAt_upgrade_omegaN_top {N k : ℕ} (hN : 2 ≤ N) (hk : k < N - 1)
    {r₀ : O} {T : Tree (sig (k + 1))}
    (hT : MultiStrongKAt N k (by omega) r₀ (psiN N (N - 1) (capN N)) T) :
    MultiStrongKAt N k (by omega) r₀ (ΩN N) T := by
  have hspec := genPsi_spec (N - 1) [baseN N] (fsN N (N - 1)) (capN N) (baseN_lt_omegaN_succ (N - 1))
  have hup := multiStrongKAt_upgrade_omegaN_iter (N := N) (k := k) (j := N - 1)
    hk (by omega) hspec.1 hspec.2.2 hT
  have hN_eq : N - 1 + 1 = N := by omega
  rwa [hN_eq] at hup

/-- **Uniform `N ≥ 2` Floor-`r₀` Step-B Bridge:**
For EVERY `N ≥ 2`, `n : ℕ`, and ANY level-0 floor `r₀ < evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z)`,
`MultiStrongKAt N 0 _ r₀ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)` yields
`StrongExtKF N 0 _ r₀ (capN N) (one (pendingK 1 (n + 1) .z))` and `L N < H (n + 3)` directly,
bypassing floor-`0` descent completely. -/
theorem stepBAt_levelN_of_top_psiN_bridge {N n : ℕ} (hN : 2 ≤ N) {r₀ : O}
    (hr : r₀ < evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z))
    (hbridge : MultiStrongKAt N 0 (by omega) r₀ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)) :
    StrongExtKF N 0 (by omega) r₀ (capN N) (one (pendingK 1 (n + 1) .z)) ∧
    L N < H (n + 3) := by
  have hΩN : MultiStrongKAt N 0 (by omega) r₀ (ΩN N) (pendingK 1 n .z) :=
    multiStrongKAt_upgrade_omegaN_top hN (by omega) hbridge
  have hcap : MultiStrongKF N 0 (by omega) r₀ (capN N)
      (fun w => ∃ u, one (pendingK 1 n .z) u ∧ w = nodeF (seedK 1) .z u) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have heq : capN (m + 1) = Ordinal.nfp (fun x : O => ω ^ x) (ΩN (m + 1) + 1) := by
      simpa [capN, baseN] using epsilon_omegaN_succ_add_one m
    rw [heq]
    exact towerKF hΩN
  have hstrong : StrongExtKF N 0 (by omega) r₀ (capN N) (one (pendingK 1 (n + 1) .z)) := by
    apply (stageT N 0 (by omega) 0).project (hcap 0)
    rintro x _ _ rfl
    refine ⟨nodeF (seedK 1) .z (pendingK 1 n .z), ⟨pendingK 1 n .z, rfl, rfl⟩, ?_⟩
    rw [stageT_r]
    exact stageRel_nodeF_seedK_pendingK_le_succ 0 n x
  refine ⟨hstrong, ?_⟩
  rw [lt_height_iff_lt_gain N (n + 3)]
  have h1 : DotBuchholzReference.index (DotBuchholzReference.level N) ≤ psiN N 0 (capN N) :=
    index_level_le_psiN (by omega : 1 ≤ N)
  have h2 : psiN N 0 (capN N) ≤ evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_extAt (N := N) (n := n + 1) (by omega) hr hstrong
  have h3 : evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) <
      evalM 0 (DotConeCompactRank.fundamentalTree (n + 3)) :=
    evalM_nodeF_pendingK_lt_fundamentalTree (n + 1)
  have h4 : evalM 0 (DotConeCompactRank.fundamentalTree (n + 3)) ≤
      BOCalibrationEndpoint.fundamentalGain (n + 3) := by
    rw [DotConeCompactRank.fundamentalGain_exact]
    exact evalM_zero_le_mass (DotConeCompactRank.fundamentalTree (n + 3))
  exact ((h1.trans h2).trans_lt h3).trans_le h4

/-- **Full `CONE` Down (`O ≤ Bheight`) from the Floor-Indexed Bridge:**
Generalizes `ConeDownOpusObstruction.down_of_topBridge` to arbitrary floors
`r₀ < evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z)`. -/
theorem down_of_topBridgeAt
    (h : ∀ (N : ℕ) (hN : 2 ≤ N), ∃ (n : ℕ) (r₀ : O),
      r₀ < evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) ∧
      MultiStrongKAt N 0 (by omega) r₀ (psiN N (N - 1) (capN N)) (pendingK 1 n .z)) :
    Down :=
  down_iff_levels.2 fun N hN => by
    obtain ⟨n, r₀, hr, hbr⟩ := h N hN
    exact ⟨n + 3, (stepBAt_levelN_of_top_psiN_bridge hN hr hbr).2⟩

end DirectFloorBypass

/-! ### Section 2: Direct Floor-`r₀` `SStartAt r₀ → L 2 < H 5` Past `ε₀`, `threshA0`, and `L 1` -/

section LevelTwoFloorBypass

/-- **Direct Level-2 Bypass Theorem:**
For ANY level-0 floor `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)`, `SStartAt r₀` directly yields
`L 2 < H 5` (without needing `SStartAt 0` / `SStart`). -/
theorem level_two_of_sStartAt {r₀ : O}
    (hr : r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z))
    (h : SStartAt r₀) : L 2 < H 5 :=
  (stepBAt_levelN_of_top_psiN_bridge (N := 2) (n := 2) le_rfl hr
    (multiStrongKAt_pendingK_of_sStartAt h)).2

/-- Strict monotonicity of the level-0 `nodeF (pendingK 0 (n + 1)) .z .z` ceiling sequence. -/
theorem evalM_nodeF_pendingK_strictMono :
    StrictMono (fun n : ℕ => evalM 0 (nodeF (pendingK 0 (n + 1)) .z .z)) :=
  strictMono_nat_of_lt_succ fun n => by
    have h1 := evalM_nodeF_pendingK_lt_next n
    have hinc : IncK 0 0 (pendingK 0 (n + 2)) := (evalM_seedK_lt_pendingK_and_inc 0 (n + 2)).2
    have h2 : evalM 0 (pendingK 0 (n + 2) .z) < evalM 0 (nodeF (pendingK 0 (n + 2)) .z .z) :=
      evalM_lt_nodeF_zero hinc (zero_le (a := _))
    exact h1.trans h2

/-- **Sharp `N = 1` Collapsing Upper Bound on `threshA0`:**
Sharpens `ConeDownTransfer2`'s `threshA0 < psiN 2 0 (capN 2)` all the way down to the `N = 1`
collapsing cap `psiN 1 0 (capN 1)` (hence strictly below the Bachmann–Howard ordinal). -/
theorem threshA0_lt_psiN_one_capN : threshA0 < psiN 1 0 (capN 1) := by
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
  have hg0_u := hzero M 0 (seedK 0) (fun _ _ => le_refl _) hV h0_H hseed
  have hsum_H : (0 : O) + ω ^ (baseN 1 + baseN 1) ∈ ConeUpUnaryPsiN.HullBelow 1 1 M :=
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

theorem threshA0_lt_howard : threshA0 < howardThreshold :=
  threshA0_lt_psiN_one_capN.trans_le psiN_one_le_howard

/-- Concrete threshold ordering below `evalM 0 (nodeF (pendingK 0 4) .z .z)`:
`eps0 ≤ threshA0 < psiN 1 0 (capN 1) ≤ evalM 0 (nodeF (pendingK 0 1) .z .z) < evalM 0 (nodeF (pendingK 0 4) .z .z)`
and `L 1 ≤ psiN 1 0 (capN 1) < evalM 0 (nodeF (pendingK 0 4) .z .z)`. -/
theorem psiN_one_capN_lt_nodeF_pendingK_four :
    psiN 1 0 (capN 1) < evalM 0 (nodeF (pendingK 0 4) .z .z) := by
  have h1 : psiN 1 0 (capN 1) ≤ evalM 0 (nodeF (pendingK 0 1) .z .z) :=
    psiN_le_evalM_nodeF_pendingK_ext (N := 1) (n := 0) (by omega) (stepB_level1 0)
  have h2 : evalM 0 (nodeF (pendingK 0 1) .z .z) < evalM 0 (nodeF (pendingK 0 4) .z .z) :=
    evalM_nodeF_pendingK_strictMono (by omega : 0 < 3)
  exact h1.trans_lt h2

theorem threshA0_lt_nodeF_pendingK_four :
    threshA0 < evalM 0 (nodeF (pendingK 0 4) .z .z) :=
  threshA0_lt_psiN_one_capN.trans psiN_one_capN_lt_nodeF_pendingK_four

theorem eps0_lt_nodeF_pendingK_four :
    eps0 < evalM 0 (nodeF (pendingK 0 4) .z .z) :=
  eps0_le_threshA0.trans_lt threshA0_lt_nodeF_pendingK_four

theorem level_one_lt_nodeF_pendingK_four :
    L 1 < evalM 0 (nodeF (pendingK 0 4) .z .z) :=
  (index_level_le_psiN (by omega : 1 ≤ 1)).trans_lt psiN_one_capN_lt_nodeF_pendingK_four

/-- Direct corollaries bypassing floor-`0` descent past `ε₀`, `threshA0`, `psiN 1 0 (capN 1)`, and `L 1`. -/
theorem level_two_of_sStartAt_eps0 (h : SStartAt eps0) : L 2 < H 5 :=
  level_two_of_sStartAt eps0_lt_nodeF_pendingK_four h

theorem level_two_of_sStartAt_threshA0 (h : SStartAt threshA0) : L 2 < H 5 :=
  level_two_of_sStartAt threshA0_lt_nodeF_pendingK_four h

theorem level_two_of_sStartAt_psiN_one (h : SStartAt (psiN 1 0 (capN 1))) : L 2 < H 5 :=
  level_two_of_sStartAt psiN_one_capN_lt_nodeF_pendingK_four h

theorem level_two_of_sStartAt_level_one (h : SStartAt (L 1)) : L 2 < H 5 :=
  level_two_of_sStartAt level_one_lt_nodeF_pendingK_four h

theorem level_two_of_exists_sStartAt_le_psiN_one
    (h : ∃ r₀ ≤ psiN 1 0 (capN 1), SStartAt r₀) : L 2 < H 5 := by
  obtain ⟨r₀, hr₀, hs⟩ := h
  exact level_two_of_sStartAt (hr₀.trans_lt psiN_one_capN_lt_nodeF_pendingK_four) hs

theorem level_two_of_exists_sStartAt_le_level_one
    (h : ∃ r₀ ≤ L 1, SStartAt r₀) : L 2 < H 5 := by
  obtain ⟨r₀, hr₀, hs⟩ := h
  exact level_two_of_sStartAt (hr₀.trans_lt level_one_lt_nodeF_pendingK_four) hs

end LevelTwoFloorBypass

/-! ### Section 3: Floor-Indexed `SNodesBAt r₀` / `SNodesTAt r₀` & `[1, B]` Band Elimination at Every `r₀` -/

section FloorIndexedBandElimination

/-- Level-1 trees of floor-`r₀` strength at least `i`. -/
def aboveSAt (r₀ i : O) : Fam (Tree (sig 1)) := fun y => i ≤ sValAt r₀ y

/-- Floor-`r₀` measured body iteration law at `i`. -/
def SNodesBAt (r₀ i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃K : Fam (C (sig 1))⦄, (∀ c, K c → GExt c) → (gBodiesAt r₀).R p t K →
    (gBodiesAt r₀).R p (t + ω ^ i) (pair (algsK 1).b K (aboveSAt r₀ i))

/-- Floor-`r₀` measured stage-`m` iteration law at `i`. -/
def SNodesTAt (r₀ : O) (m : ℕ) (i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃P : Fam (Tree (sig 2))⦄, (stTAt r₀ m).R p t P →
    (stTAt r₀ m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveSAt r₀ i))

/-- At level-1 floors `≥ Ω₂`, the floor-`r₀` tower holds vacuously. -/
theorem sGroundAt_R_large {r₀ q t : O} {F : Fam (U (sig 1))} (hq : ΩN 2 ≤ q)
    (hF : ∀ g, F g → IncStage 0 g) : (sGroundAt r₀).R q t F :=
  ⟨fun _ hg => incStageAtR_of_incStage (hF _ hg),
   fun _ _ _ hx hlt => absurd (hx.trans_lt hlt) (not_lt.mpr hq),
   fun _ pa ha => absurd (pa.trans ha) (not_lt.mpr hq)⟩

theorem gBodiesAt_R_large {r₀ q t : O} {P : Fam (C (sig 1))} (hq : ΩN 2 ≤ q)
    (hP : ∀ c, P c → GExt c) : (gBodiesAt r₀).R q t P := by
  intro q' v G hq' hG _
  apply sGroundAt_R_large (hq.trans hq')
  rintro _ ⟨g, hg, c, hc, rfl⟩
  exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hP c hc) (hG g hg)

theorem stTAt_R_large (r₀ : O) : ∀ (m : ℕ) {q t : O} {P : Fam (Tree (sig 2))},
    ΩN 2 ≤ q → (stTAt r₀ m).R q t P
  | 0, _, _, _, hq => by
    intro q' v K hq' hK _
    apply gBodiesAt_R_large (hq.trans hq')
    rintro _ ⟨c, hc, T, _, rfl⟩
    exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
  | m + 1, _, _, _, hq => by
    intro q' v G hq' _
    exact stTAt_R_large r₀ m (hq.trans hq')

private theorem gBodiesAt_R_of_max_omegaN_one {r₀ q t : O} {K : Fam (C (sig 1))}
    (h : (gBodiesAt r₀).R (max q (ΩN 1)) t K) : (gBodiesAt r₀).R q t K := by
  rcases le_or_gt q (ΩN 1) with hq | hq
  · rw [max_eq_right hq] at h
    exact (gBodiesAt_R_iff_omegaN_one hq).mpr h
  · rwa [max_eq_left hq.le] at h

private theorem stTAt_R_of_max_omegaN_one (r₀ : O) (m : ℕ) {q t : O} {P : Fam (Tree (sig 2))}
    (h : (stTAt r₀ m).R (max q (ΩN 1)) t P) : (stTAt r₀ m).R q t P := by
  rcases le_or_gt q (ΩN 1) with hq | hq
  · rw [max_eq_right hq] at h
    exact (stTAt_R_iff_omegaN_one r₀ m hq).mpr h
  · rwa [max_eq_left hq.le] at h

/-- **Stage 0 of `SStartAt r₀` using ONLY `SNodesBAt r₀ i` strictly above `B`**, for ANY floor `r₀`
and ANY fixed `B < psiN 2 1 0`. -/
theorem sLiftGAt_zero_of_nodes_above_lt_psiN_zero (r₀ : O) {B : O} (hB_lt : B < psiN 2 1 0)
    (hB : ∀ i, B < i → i < ΩN 2 → SNodesBAt r₀ i) :
    SLiftGAt r₀ 0 (ΩN 2) (one .z) := by
  intro q v K _ hK d
  apply gBodiesAt_R_of_max_omegaN_one
  set q' : O := max q (ΩN 1)
  have hq1 : ΩN 1 ≤ q' := le_max_right q (ΩN 1)
  have d' : (gBodiesAt r₀).R q' v K := (gBodiesAt r₀).weaken d (le_max_left q (ΩN 1)) le_rfl
  rcases lt_or_ge q' (ΩN 2) with hq | hq
  swap
  · apply gBodiesAt_R_large hq
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)
  have sub0 : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
      (pair (readScoped (zeroK 1)) K (one .z)) q' (v + ω ^ (0 : O)) := by
    refine ⟨_, by simpa [opow_zero] using gBodiesAt_nodes_zero r₀ hK d', ?_⟩
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, trivial, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) :
      SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hB i hiB hi2 hK ((gBodiesAt r₀).weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  refine (gBodiesAt r₀).join ⟨q', le_rfl, _, sub0⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
  have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
  have hBa : B + 1 < a := add_one_lt_of_lt_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
  let i : O := max (B + 1) (max q' (y + 1))
  have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt hBa (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hiB hqi (hia.trans ha_lt)⟩

/-- **Stage `m + 1` of `SStartAt r₀` using ONLY `SNodesTAt r₀ m i` strictly above `B`**, for ANY
floor `r₀` and ANY fixed `B < psiN 2 1 0`. -/
theorem stTAt_succ_zero_of_nodes_above_lt_psiN_zero (r₀ : O) (m : ℕ) {B : O}
    (hB_lt : B < psiN 2 1 0) (hT : ∀ i, B < i → i < ΩN 2 → SNodesTAt r₀ m i) :
    (stTAt r₀ (m + 1)).R 0 (ΩN 2) (one .z) := by
  intro q v G _ d
  apply stTAt_R_of_max_omegaN_one r₀ m
  set q' : O := max q (ΩN 1)
  have hq1 : ΩN 1 ≤ q' := le_max_right q (ΩN 1)
  have d' : (stTAt r₀ m).R q' v G := (stTAt r₀ m).weaken d (le_max_left q (ΩN 1)) le_rfl
  rcases lt_or_ge q' (ΩN 2) with hq | hq
  swap
  · exact stTAt_R_large r₀ m hq
  have sub0 : SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
      (pair (algsK 2).i G (one .z)) q' (v + ω ^ (0 : O)) := by
    refine ⟨_, by simpa [opow_zero] using stTAt_nodes_zero r₀ m d', ?_⟩
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, trivial, rfl⟩, ?_⟩
    rw [stTAt_r]
    intro ds c _ g _ _ w _
    change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
      (evalStage 1 ds c g ((algsK 2).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) :
      SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
        (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hT i hiB hi2 ((stTAt r₀ m).weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
    rw [stTAt_r]
    intro ds c _ g _ _ w _
    change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
      (evalStage 1 ds c g ((algsK 2).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  refine (stTAt r₀ m).join ⟨q', le_rfl, _, sub0⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
  have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
  have hBa : B + 1 < a := add_one_lt_of_lt_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
  let i : O := max (B + 1) (max q' (y + 1))
  have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt hBa (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hiB hqi (hia.trans ha_lt)⟩

/-- **`SStartAt r₀` from `SNodesBAt r₀` and `SNodesTAt r₀` strictly above any `B < psiN 2 1 0`**,
at EVERY level-0 floor `r₀`. -/
theorem sStartAt_of_nodes_above_lt_psiN_zero (r₀ : O) {B : O} (hB_lt : B < psiN 2 1 0)
    (hB : ∀ i, B < i → i < ΩN 2 → SNodesBAt r₀ i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN 2 → SNodesTAt r₀ m i) :
    SStartAt r₀ := by
  intro m
  cases m with
  | zero => exact sLiftGAt_zero_of_nodes_above_lt_psiN_zero r₀ hB_lt hB
  | succ m => exact stTAt_succ_zero_of_nodes_above_lt_psiN_zero r₀ m hB_lt (hT m)

/-- **Combined Level-2 Bypass + Band Elimination:**
For ANY floor `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)` (e.g. `r₀ = eps0`, `threshA0`, or `L 1`)
and ANY fixed `B < psiN 2 1 0` (e.g. `B = ΩN 1 * 2`), `SNodesBAt r₀ i` and `SNodesTAt r₀ m i`
strictly above `B` yield `L 2 < H 5` directly. -/
theorem level_two_of_nodesAt_above_lt_psiN_zero {r₀ B : O}
    (hr : r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z))
    (hB_lt : B < psiN 2 1 0)
    (hB : ∀ i, B < i → i < ΩN 2 → SNodesBAt r₀ i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN 2 → SNodesTAt r₀ m i) :
    L 2 < H 5 :=
  level_two_of_sStartAt hr (sStartAt_of_nodes_above_lt_psiN_zero r₀ hB_lt hB hT)

end FloorIndexedBandElimination

/-! ### Section 4: `R1Calculator` `< ε₀` Verification & Axiom Audit -/

section R1ChecksAndAxioms

theorem r1_cone_down_floor_bypass_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.endpoint (ONote.add ONote.omega ONote.omega) =
      ONote.add (ONote.add ONote.omega ONote.omega) (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

#print axioms evalM_nodeF_iterate_eq
#print axioms psiN_le_evalM_nodeF_pendingK_extAt
#print axioms multiStrongKAt_upgrade_omegaN_top
#print axioms stepBAt_levelN_of_top_psiN_bridge
#print axioms down_of_topBridgeAt
#print axioms level_two_of_sStartAt
#print axioms evalM_nodeF_pendingK_strictMono
#print axioms threshA0_lt_psiN_one_capN
#print axioms threshA0_lt_howard
#print axioms psiN_one_capN_lt_nodeF_pendingK_four
#print axioms threshA0_lt_nodeF_pendingK_four
#print axioms eps0_lt_nodeF_pendingK_four
#print axioms level_one_lt_nodeF_pendingK_four
#print axioms level_two_of_sStartAt_eps0
#print axioms level_two_of_sStartAt_threshA0
#print axioms level_two_of_sStartAt_psiN_one
#print axioms level_two_of_sStartAt_level_one
#print axioms level_two_of_exists_sStartAt_le_psiN_one
#print axioms level_two_of_exists_sStartAt_le_level_one
#print axioms sStartAt_of_nodes_above_lt_psiN_zero
#print axioms level_two_of_nodesAt_above_lt_psiN_zero
#print axioms r1_cone_down_floor_bypass_check

end R1ChecksAndAxioms

end LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
