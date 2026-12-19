import LogicUnity.CrossRepo.ConeDownLaneSTower
import LogicUnity.CrossRepo.ConeDownSTowerNodes
import LogicUnity.CrossRepo.ConeDownSTowerAskObstructions
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Exact `≤ Ω₁` Floor-Collapse of the `STest` Tower,
# Elimination of the Degenerate `[1, Ω₁]` Band from `SStart`, and Repaired `FloorJoinPred'`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse`:

- **Section 1 (Exact `≤ Ω₁` Floor-Collapse across the Entire `STest` Tower):**
  Because `ΩN 1 ≤ sVal v` for every `v : Tree (sig 1)`, `SCof G a` is empty for every
  `0 < a ≤ ΩN 1` (`not_sCof_of_le_omegaN_one`). This yields unconditional ZFC equivalences
  for every floor `p ≤ ΩN 1`:
  - `incStageAt_iff_omegaN_one`: `IncStageAt p g ↔ IncStageAt (ΩN 1) g`
  - `sGround_R_iff_omegaN_one`: `sGround.R p t G ↔ sGround.R (ΩN 1) t G` (and `↔ sGround.R 0 t G`)
  - `gBodies_R_iff_omegaN_one`: `gBodies.R p t K ↔ gBodies.R (ΩN 1) t K` (and `↔ gBodies.R 0 t K`)
  - `stT_R_iff_omegaN_one`: `(stT m).R p t P ↔ (stT m).R (ΩN 1) t P` (and `↔ (stT m).R 0 t P`)
    for every stage `m : ℕ`.
- **Section 2 (Elimination of the Degenerate `[1, Ω₁]` Band from `SStart` and `level_two_of_nodes`):**
  In `ConeDownSTowerNodes`, `aboveS i = Set.univ` for all `i ≤ ΩN 1` (`aboveS_eq_univ_of_le_omegaN_one`),
  so requiring `SNodesB i` / `SNodesT m i` on `[1, ΩN 1]` forces `gBodies.R 0 (ω ^ i)` on the
  trivial `.z` tree (`sNodesB_le_omegaN_one_forces_zero`, and at `i = ΩN 1` forces
  `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1)) (nodeF ((algsK 1).b (muK 1) .z (pendingK 1 0)) .z .z)`).
  Using Section 1's floor-collapse together with the unconditional `sNodesB_zero` / `sNodesT_zero m`,
  we eliminate `[1, ΩN 1]` completely from `SStart`, `level_two_of_nodes`, and the truncated
  epsilon-`α` bridge:
  - `sStart_of_nodes_above` and `level_two_of_nodes_above`: only `ΩN 1 < i < ΩN 2` is needed.
  - `sNodesB_limit_above` and `sNodesT_limit_above`: limit closure strictly above `ΩN 1`.
  - `level_two_of_base_and_succ_above`: reduces `TopBridge 2 2 le_rfl ∧ L 2 < H 5` strictly to:
    (1) base at `ΩN 1 + 1` (`SNodesB (ΩN 1 + 1)`, `∀ m, SNodesT m (ΩN 1 + 1)`) and
    (2) successor step strictly above `ΩN 1` (`ΩN 1 < i < ΩN 2`).
  - `sMulti_zero_of_nodes_above_E` and `multiStrongK_pendingK_of_nodes_above_E`: truncated
    epsilon-`α` bridge for any `E α` with `ΩN 1 < α ≤ ΩN 2`, using only `ΩN 1 < i ≤ α, i < ΩN 2`.
- **Section 3 (Repaired Non-Vacuous `FloorJoinPred'` / `GoodF₀'` / `STestAskJoin'`):**
  Closes the vacuous-floor leak diagnosed in `ConeDownSTowerAskObstructions` (`floorJoinPred_omegaN_one`)
  by enforcing `p < ΩN 1` in `FloorJoinPred'`, `GoodF₀'`, and `STestAskJoin'`:
  - `exists_E_between_lt_omegaN_one`: for every `p < ΩN 1`, `nfp (ω ^ ·) (p + 1)` is an epsilon
    number strictly between `p` and `ΩN 1`.
  - `not_floorJoinPred'_of_ge_omegaN_one`: excludes every `p ≥ ΩN 1`.
  - `not_floorJoinPred'_const_lt`: for every `p` and every `c < ΩN 1` with `c < t`,
    `¬ FloorJoinPred' p (fun _ => c) t` (in particular, kills `g := fun _ => 0` for all `t > 0`).
  - `goodF0'_to_goodF0` and `sTest_nodes_goodF0'` / `stT_nodes_goodF0'_of_askJoin'`: full uniform
    iteration on any `STestNodesBase` (and `stT m`) under repaired `STestAskJoin'`.
- **Section 4 (`R1Calculator` `< ε₀` Kernel Verification):**
  Verifies concrete `< ε₀` `endpoint` / `intervalCheck` values by `decide`.

Note on scope: this file does NOT prove `SStart`, `SNodesB (ΩN 1 + 1)`, `SNodesT m (ΩN 1 + 1)`,
the successor step above `ΩN 1`, `STestAskJoin'`, `TopBridge 2 2`, `L 2 < H 5`, or `O ≤ Bheight`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse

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

private abbrev O := Ordinal.{0}

/-! ### Section 1: Exact `≤ Ω₁` Floor-Collapse across the Entire `STest` Tower -/

section FloorCollapse

/-- `SCof G a` is empty for every `0 < a ≤ ΩN 1`, because `ΩN 1 ≤ sVal (g x)` for all `g, x`. -/
theorem not_sCof_of_le_omegaN_one {G : Fam (U (sig 1))} {a : O}
    (ha_pos : 0 < a) (ha_le : a ≤ ΩN 1) : ¬ SCof G a := by
  intro hcof
  obtain ⟨g, _, x, _, hlt⟩ := hcof 0 ha_pos
  exact (omegaN_one_le_sVal (g x)).not_gt (hlt.trans_le ha_le)

/-- `IncStageAt p g` is independent of `p` throughout `[0, ΩN 1]`. -/
theorem incStageAt_iff_omegaN_one {p : O} (hp : p ≤ ΩN 1) {g : U (sig 1)} :
    IncStageAt p g ↔ IncStageAt (ΩN 1) g :=
  ⟨incStageAt_mono hp, fun hg v _ => hg (omegaN_one_le_sVal v)⟩

/-- **Exact `≤ Ω₁` floor-collapse for `sGround`:** for every `p ≤ ΩN 1`,
`sGround.R p t G ↔ sGround.R (ΩN 1) t G`. -/
theorem sGround_R_iff_omegaN_one {p t : O} (hp : p ≤ ΩN 1) {G : Fam (U (sig 1))} :
    sGround.R p t G ↔ sGround.R (ΩN 1) t G := by
  constructor
  · intro h
    exact sGround.weaken h hp le_rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact (incStageAt_iff_omegaN_one hp).mpr (h.1 hg)
    · intro g hg x _ hx_lt
      exact h.2.1 hg (omegaN_one_le_sVal x) hx_lt
    · intro a pa ha_lt hcof
      rcases le_or_gt a (ΩN 1) with ha1 | ha1
      · exact False.elim (not_sCof_of_le_omegaN_one ((zero_le (a := p)).trans_lt pa) ha1 hcof)
      · exact h.2.2 ha1 ha_lt hcof

/-- Corollary: `sGround.R p t G ↔ sGround.R 0 t G` for every `p ≤ ΩN 1`. -/
theorem sGround_R_iff_zero_of_le_omegaN_one {p t : O} (hp : p ≤ ΩN 1) {G : Fam (U (sig 1))} :
    sGround.R p t G ↔ sGround.R 0 t G :=
  (sGround_R_iff_omegaN_one hp).trans (sGround_R_iff_omegaN_one (zero_le (a := ΩN 1))).symm

/-- **Exact `≤ Ω₁` floor-collapse for `gBodies`:** for every `p ≤ ΩN 1`,
`gBodies.R p t K ↔ gBodies.R (ΩN 1) t K`. -/
theorem gBodies_R_iff_omegaN_one {p t : O} (hp : p ≤ ΩN 1) {K : Fam (C (sig 1))} :
    gBodies.R p t K ↔ gBodies.R (ΩN 1) t K := by
  constructor
  · intro h
    exact gBodies.weaken h hp le_rfl
  · intro h q v G pq hG d
    rcases le_or_gt q (ΩN 1) with hq | hq
    · have d' : sGround.R (ΩN 1) v G := (sGround_R_iff_omegaN_one hq).mp d
      exact (sGround_R_iff_omegaN_one hq).mpr (h le_rfl hG d')
    · exact h hq.le hG d

/-- Corollary: `gBodies.R p t K ↔ gBodies.R 0 t K` for every `p ≤ ΩN 1`. -/
theorem gBodies_R_iff_zero_of_le_omegaN_one {p t : O} (hp : p ≤ ΩN 1) {K : Fam (C (sig 1))} :
    gBodies.R p t K ↔ gBodies.R 0 t K :=
  (gBodies_R_iff_omegaN_one hp).trans (gBodies_R_iff_omegaN_one (zero_le (a := ΩN 1))).symm

/-- **Exact `≤ Ω₁` floor-collapse for `stT m` at every stage `m : ℕ`:**
for every `p ≤ ΩN 1`, `(stT m).R p t P ↔ (stT m).R (ΩN 1) t P`. -/
theorem stT_R_iff_omegaN_one : ∀ (m : ℕ) {p t : O}, p ≤ ΩN 1 → ∀ {P : Fam (Tree (sig 2))},
    (stT m).R p t P ↔ (stT m).R (ΩN 1) t P
  | 0, p, t, hp, P => by
    constructor
    · intro h
      exact (stT 0).weaken h hp le_rfl
    · intro h q v K pq hK d
      rcases le_or_gt q (ΩN 1) with hq | hq
      · have d' : gBodies.R (ΩN 1) v K := (gBodies_R_iff_omegaN_one hq).mp d
        exact (gBodies_R_iff_omegaN_one hq).mpr (h le_rfl hK d')
      · exact h hq.le hK d
  | m + 1, p, t, hp, P => by
    constructor
    · intro h
      exact (stT (m + 1)).weaken h hp le_rfl
    · intro h q v G pq d
      rcases le_or_gt q (ΩN 1) with hq | hq
      · have d' : (stT m).R (ΩN 1) v G := (stT_R_iff_omegaN_one m hq).mp d
        exact (stT_R_iff_omegaN_one m hq).mpr (h le_rfl d')
      · exact h hq.le d

/-- Corollary: `(stT m).R p t P ↔ (stT m).R 0 t P` for every `m : ℕ` and `p ≤ ΩN 1`. -/
theorem stT_R_iff_zero_of_le_omegaN_one (m : ℕ) {p t : O} (hp : p ≤ ΩN 1)
    {P : Fam (Tree (sig 2))} :
    (stT m).R p t P ↔ (stT m).R 0 t P :=
  (stT_R_iff_omegaN_one m hp).trans (stT_R_iff_omegaN_one m (zero_le (a := ΩN 1))).symm

/-- Pushing any floor `q` up to `max q (ΩN 1)` is reversible for `gBodies.R`. -/
theorem gBodies_R_of_max_omegaN_one {q t : O} {K : Fam (C (sig 1))}
    (h : gBodies.R (max q (ΩN 1)) t K) : gBodies.R q t K := by
  rcases le_or_gt q (ΩN 1) with hq | hq
  · rw [max_eq_right hq] at h
    exact (gBodies_R_iff_omegaN_one hq).mpr h
  · rwa [max_eq_left hq.le] at h

/-- Pushing any floor `q` up to `max q (ΩN 1)` is reversible for `(stT m).R`. -/
theorem stT_R_of_max_omegaN_one (m : ℕ) {q t : O} {P : Fam (Tree (sig 2))}
    (h : (stT m).R (max q (ΩN 1)) t P) : (stT m).R q t P := by
  rcases le_or_gt q (ΩN 1) with hq | hq
  · rw [max_eq_right hq] at h
    exact (stT_R_iff_omegaN_one m hq).mpr h
  · rwa [max_eq_left hq.le] at h

end FloorCollapse

/-! ### Section 2: Elimination of the Degenerate `[1, Ω₁]` Band from `SStart` and `level_two_of_nodes` -/

section EliminateDegenerateBand

/-- **Diagnostic consequence of `SNodesB i` on the degenerate band `i ≤ ΩN 1`:**
since `.z ∈ aboveS i` for all `i ≤ ΩN 1`, any `SNodesB i` with `i ≤ ΩN 1` immediately forces
`gBodies.R 0 (ω ^ i)` on the trivial `.z` body `(algsK 1).b (muK 1) .z`, `sGround.R 0 (ω ^ i)`
on `(algsK 1).b (muK 1) .z (pendingK 1 0)`, and `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ i))` on its
`nodeF` orbit. -/
theorem sNodesB_le_omegaN_one_forces_zero {i : O} (hi : i ≤ ΩN 1) (hB : SNodesB i) :
    gBodies.R 0 (ω ^ i) (one ((algsK 1).b (muK 1) .z)) ∧
    sGround.R 0 (ω ^ i) (one ((algsK 1).b (muK 1) .z (pendingK 1 0))) ∧
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω ^ i))
      (nodeF ((algsK 1).b (muK 1) .z (pendingK 1 0)) .z .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have h1 := hB hK gBodies_muK_one
  rw [zero_add] at h1
  have hgb : gBodies.R 0 (ω ^ i) (one ((algsK 1).b (muK 1) .z)) := by
    apply gBodies.project h1
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, .z, aboveS_eq_univ_of_le_omegaN_one hi .z, rfl⟩, gBodies.refl x _⟩
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg0 := hgb le_rfl hG sBase_pendingK_zero
  have hle : ω ^ i ≤ bill 0 (ω ^ i) := by
    rw [bill, zero_add]
    exact right_le_opow (ω ^ i) one_lt_omega0
  have hg1 : sGround.R 0 (ω ^ i) (one ((algsK 1).b (muK 1) .z (pendingK 1 0))) := by
    apply sGround.project (sGround.weaken hg0 le_rfl hle)
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) .z, rfl, rfl⟩, sGround.refl x _⟩
  exact ⟨hgb, hg1, sOrbit_reflect hg1⟩

/-- Specialization at `i = ΩN 1`: `SNodesB (ΩN 1)` forces `MultiStrongK 2 0 _ (psiN 2 1 (ΩN 1))`
on `nodeF ((algsK 1).b (muK 1) .z (pendingK 1 0)) .z .z`. -/
theorem sNodesB_omegaN_one_forces_psiN_omegaN_one (hB : SNodesB (ΩN 1)) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ΩN 1))
      (nodeF ((algsK 1).b (muK 1) .z (pendingK 1 0)) .z .z) := by
  have h := (sNodesB_le_omegaN_one_forces_zero le_rfl hB).2.2
  rwa [omegaN_succ_E 0] at h

/-- **Stage 0 of `SStart` using ONLY `SNodesB i` strictly above `ΩN 1`** (`ΩN 1 < i < ΩN 2`),
completely eliminating the degenerate `[1, ΩN 1]` band via `gBodies_R_of_max_omegaN_one` and the
unconditional `sNodesB_zero`. -/
theorem sLiftG_zero_of_nodes_above (hB : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i) :
    SLiftG 0 (ΩN 2) (one .z) := by
  intro q v K _ hK d
  apply gBodies_R_of_max_omegaN_one
  set q' : O := max q (ΩN 1)
  have hq1 : ΩN 1 ≤ q' := le_max_right q (ΩN 1)
  have d' : gBodies.R q' v K := gBodies.weaken d (le_max_left q (ΩN 1)) le_rfl
  rcases lt_or_ge q' (ΩN 2) with hq | hq
  swap
  · apply gBodies_R_large hq
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)
  have sub0 : SPart gBodies.r gBodies.R
      (pair (readScoped (zeroK 1)) K (one .z)) q' (v + ω ^ (0 : O)) := by
    refine ⟨_, sNodesB_zero hK d', ?_⟩
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, zero_le (a := sVal x), rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  have sub (i : O) (hi1 : ΩN 1 < i) (l : q' ≤ i) (hi2 : i < ΩN 2) : SPart gBodies.r gBodies.R
      (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hB i hi1 hi2 hK (gBodies.weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  refine gBodies.join ⟨q', le_rfl, _, sub0⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
  have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
  have h1a : ΩN 1 + 1 < a := plus e (hq1.trans_lt qa) (big e)
  let i : O := max (ΩN 1 + 1) (max q' (y + 1))
  have hi1 : ΩN 1 < i := (lt_add_one (ΩN 1)).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt h1a (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hi1 hqi (hia.trans ha_lt)⟩

/-- **Stage `m + 1` of `SStart` using ONLY `SNodesT m i` strictly above `ΩN 1`**
(`ΩN 1 < i < ΩN 2`), completely eliminating the degenerate `[1, ΩN 1]` band via
`stT_R_of_max_omegaN_one` and the unconditional `sNodesT_zero m`. -/
theorem stT_succ_zero_of_nodes_above (m : ℕ)
    (hT : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i) :
    (stT (m + 1)).R 0 (ΩN 2) (one .z) := by
  intro q v G _ d
  apply stT_R_of_max_omegaN_one m
  set q' : O := max q (ΩN 1)
  have hq1 : ΩN 1 ≤ q' := le_max_right q (ΩN 1)
  have d' : (stT m).R q' v G := (stT m).weaken d (le_max_left q (ΩN 1)) le_rfl
  rcases lt_or_ge q' (ΩN 2) with hq | hq
  swap
  · exact stT_R_large m hq
  have sub0 : SPart (stT m).r (stT m).R
      (pair (algsK 2).i G (one .z)) q' (v + ω ^ (0 : O)) := by
    refine ⟨_, sNodesT_zero m d', ?_⟩
    rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, zero_le (a := sVal x), rfl⟩, ?_⟩
    rw [stT_r]
    intro ds c _ g _ _ w
    change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
      (evalStage 1 ds c g ((algsK 2).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  have sub (i : O) (hi1 : ΩN 1 < i) (l : q' ≤ i) (hi2 : i < ΩN 2) : SPart (stT m).r (stT m).R
      (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hT i hi1 hi2 ((stT m).weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
    refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
    rw [stT_r]
    intro ds c _ g _ _ w
    change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
      (evalStage 1 ds c g ((algsK 2).i a .z) x)
    rw [evalStage_algsK_i_zero]
    exact fun _ _ _ _ _ _ _ => le_rfl
  refine (stT m).join ⟨q', le_rfl, _, sub0⟩ ?_
  intro a e qa ha_lt z hz c
  obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
  have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
  have h1a : ΩN 1 + 1 < a := plus e (hq1.trans_lt qa) (big e)
  let i : O := max (ΩN 1 + 1) (max q' (y + 1))
  have hi1 : ΩN 1 < i := (lt_add_one (ΩN 1)).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt h1a (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hi1 hqi (hia.trans ha_lt)⟩

/-- **`SStart` strictly above `ΩN 1`.** -/
theorem sStart_of_nodes_above
    (hB : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i) : SStart
  | 0 => sLiftG_zero_of_nodes_above hB
  | m + 1 => stT_succ_zero_of_nodes_above m (hT m)

/-- **Level 2 of Down (`TopBridge 2 2 ∧ L 2 < H 5`) strictly above `ΩN 1`.** -/
theorem level_two_of_nodes_above
    (hB : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_sStart (sStart_of_nodes_above hB hT)

/-- **Unconditional limit closure for `SNodesB` strictly above `ΩN 1`.** -/
theorem sNodesB_limit_above {i : O} (hi1 : ΩN 1 < i) (hi : Order.IsSuccLimit i)
    (ih : ∀ j, ΩN 1 < j → j < i → SNodesB j) : SNodesB i := by
  intro p t K hK d
  have sub0 : SPart gBodies.r gBodies.R (pair (algsK 1).b K (aboveS i)) p (t + ω ^ (0 : O)) := by
    refine ⟨_, sNodesB_zero hK d, ?_⟩
    rintro x _ _ ⟨c, hc, y, _, rfl⟩
    exact ⟨_, ⟨c, hc, y, zero_le (a := sVal y), rfl⟩, gBodies.refl x _⟩
  have sub (j : O) (hj1 : ΩN 1 < j) (hji : j < i) :
      SPart gBodies.r gBodies.R (pair (algsK 1).b K (aboveS i)) p (t + ω ^ j) := by
    refine ⟨_, ih j hj1 hji hK d, ?_⟩
    rintro x _ _ ⟨c, hc, y, hy, rfl⟩
    exact ⟨_, ⟨c, hc, y, hji.le.trans hy, rfl⟩, gBodies.refl x _⟩
  refine gBodies.join ⟨p, le_rfl, _, sub0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
  let j : O := max (ΩN 1 + 1) (y + 1)
  have hj1 : ΩN 1 < j := (lt_add_one (ΩN 1)).trans_le (le_max_left _ _)
  have hji : j < i := max_lt (hi.add_one_lt hi1) (hi.add_one_lt hy)
  have hyj : y < j := (lt_add_one y).trans_le (le_max_right _ _)
  exact ⟨p, pa, _, b j hyj, sub j hj1 hji⟩

/-- **Unconditional limit closure for `SNodesT m` strictly above `ΩN 1`.** -/
theorem sNodesT_limit_above (m : ℕ) {i : O} (hi1 : ΩN 1 < i) (hi : Order.IsSuccLimit i)
    (ih : ∀ j, ΩN 1 < j → j < i → SNodesT m j) : SNodesT m i := by
  intro p t P d
  have sub0 : SPart (stT m).r (stT m).R
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveS i))
      p (t + ω ^ (0 : O)) := by
    refine ⟨_, sNodesT_zero m d, ?_⟩
    rintro x _ _ ⟨a, ha, y, _, rfl⟩
    exact ⟨_, ⟨a, ha, y, zero_le (a := sVal y), rfl⟩, (stT m).refl x _⟩
  have sub (j : O) (hj1 : ΩN 1 < j) (hji : j < i) :
      SPart (stT m).r (stT m).R
        (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveS i))
        p (t + ω ^ j) := by
    refine ⟨_, ih j hj1 hji d, ?_⟩
    rintro x _ _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨_, ⟨a, ha, y, hji.le.trans hy, rfl⟩, (stT m).refl x _⟩
  refine (stT m).join ⟨p, le_rfl, _, sub0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
  let j : O := max (ΩN 1 + 1) (y + 1)
  have hj1 : ΩN 1 < j := (lt_add_one (ΩN 1)).trans_le (le_max_left _ _)
  have hji : j < i := max_lt (hi.add_one_lt hi1) (hi.add_one_lt hy)
  have hyj : y < j := (lt_add_one y).trans_le (le_max_right _ _)
  exact ⟨p, pa, _, b j hyj, sub j hj1 hji⟩

/-- Transfinite induction strictly above `ΩN 1` for `SNodesB`:
reduces `∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i` to the base `SNodesB (ΩN 1 + 1)` and the
successor step strictly above `ΩN 1`. -/
theorem sNodesB_above_of_base_and_succ
    (hbase : SNodesB (ΩN 1 + 1))
    (hsucc : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i → SNodesB (i + 1)) :
    ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (not_lt.mpr (zero_le (a := ΩN 1)))
  | add_one i ih =>
    intro hi1 hi2
    rcases lt_or_eq_of_le (Order.le_of_lt_add_one hi1) with hlt | heq
    · have hi2' : i < ΩN 2 := (lt_add_one i).trans hi2
      exact hsucc i hlt hi2' (ih hlt hi2')
    · rw [← heq]; exact hbase
  | limit i hlim ih =>
    intro hi1 hi2
    exact sNodesB_limit_above hi1 hlim (fun j hj1 hji => ih j hji hj1 (hji.trans hi2))

/-- Transfinite induction strictly above `ΩN 1` for `SNodesT m`:
reduces `∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i` to the base `SNodesT m (ΩN 1 + 1)` and the
successor step strictly above `ΩN 1`. -/
theorem sNodesT_above_of_base_and_succ (m : ℕ)
    (hbase : SNodesT m (ΩN 1 + 1))
    (hsucc : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i → SNodesT m (i + 1)) :
    ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (not_lt.mpr (zero_le (a := ΩN 1)))
  | add_one i ih =>
    intro hi1 hi2
    rcases lt_or_eq_of_le (Order.le_of_lt_add_one hi1) with hlt | heq
    · have hi2' : i < ΩN 2 := (lt_add_one i).trans hi2
      exact hsucc i hlt hi2' (ih hlt hi2')
    · rw [← heq]; exact hbase
  | limit i hlim ih =>
    intro hi1 hi2
    exact sNodesT_limit_above m hi1 hlim (fun j hj1 hji => ih j hji hj1 (hji.trans hi2))

/-- **Exact two-obligation reduction for Level 2 of Down strictly above `ΩN 1`:**
`TopBridge 2 2 ∧ L 2 < H 5` reduces strictly to:
1. Base at `ΩN 1 + 1`: `SNodesB (ΩN 1 + 1)` and `∀ m, SNodesT m (ΩN 1 + 1)`;
2. Successor step strictly above `ΩN 1` (`ΩN 1 < i < ΩN 2`).
No `SNodesB i` or `SNodesT m i` is ever needed on the degenerate band `i ∈ [1, ΩN 1]`. -/
theorem level_two_of_base_and_succ_above
    (hB_base : SNodesB (ΩN 1 + 1))
    (hB_succ : ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesB i → SNodesB (i + 1))
    (hT_base : ∀ m, SNodesT m (ΩN 1 + 1))
    (hT_succ : ∀ m, ∀ i, ΩN 1 < i → i < ΩN 2 → SNodesT m i → SNodesT m (i + 1)) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_nodes_above
    (sNodesB_above_of_base_and_succ hB_base hB_succ)
    (fun m => sNodesT_above_of_base_and_succ m (hT_base m) (hT_succ m))

/-- **Truncated stage-0 `SStart` bridge strictly above `ΩN 1`** for any epsilon number
`ΩN 1 < α ≤ ΩN 2`. -/
theorem sLiftG_zero_of_nodes_above_E {α : O} (hE : E α) (hα1 : ΩN 1 < α) (hα2 : α ≤ ΩN 2)
    (hB : ∀ i, ΩN 1 < i → i ≤ α → i < ΩN 2 → SNodesB i) :
    SLiftG 0 α (one .z) := by
  intro q v K _ hK d
  apply gBodies_R_of_max_omegaN_one
  set q' : O := max q (ΩN 1)
  have hq1 : ΩN 1 ≤ q' := le_max_right q (ΩN 1)
  have d' : gBodies.R q' v K := gBodies.weaken d (le_max_left q (ΩN 1)) le_rfl
  rcases lt_or_ge q' α with hq | hq
  · have sub0 : SPart gBodies.r gBodies.R
        (pair (readScoped (zeroK 1)) K (one .z)) q' (v + ω ^ (0 : O)) := by
      refine ⟨_, sNodesB_zero hK d', ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, zero_le (a := sVal x), rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    have sub (i : O) (hi1 : ΩN 1 < i) (l : q' ≤ i) (hiα : i < α) : SPart gBodies.r gBodies.R
        (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hB i hi1 hiα.le (hiα.trans_le hα2) hK (gBodies.weaken d' l le_rfl), ?_⟩
      rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    refine gBodies.join ⟨q', le_rfl, _, sub0⟩ ?_
    intro a e qa _ z hz c
    have hα_pos : 0 < α := zero_lt_one.trans (big hE)
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c hα_pos v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e (hy.trans_le hα2) fy) (big e)
    have yα : y + 1 < α := plus hE hy (big hE)
    have h1a : ΩN 1 + 1 < a := plus e (hq1.trans_lt qa) (big e)
    have h1α : ΩN 1 + 1 < α := plus hE hα1 (big hE)
    let i : O := max (ΩN 1 + 1) (max q' (y + 1))
    have hi1 : ΩN 1 < i := (lt_add_one (ΩN 1)).trans_le (le_max_left _ _)
    have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
    have hia : i < a := max_lt h1a (max_lt qa ya)
    have hiα : i < α := max_lt h1α (max_lt hq yα)
    have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨i, hia, v + ω ^ i,
      b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
      sub i hi1 hqi hiα⟩
  · rcases lt_or_ge α (ΩN 2) with hα_lt | hα_ge
    · have hstep := hB α hα1 le_rfl hα_lt hK d'
      apply gBodies.project hstep
      rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, hq.trans hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    · apply gBodies_R_large (hα_ge.trans hq)
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)

/-- **Truncated stage-`m + 1` `SStart` bridge strictly above `ΩN 1`** for any epsilon number
`ΩN 1 < α ≤ ΩN 2`. -/
theorem stT_succ_zero_of_nodes_above_E (m : ℕ) {α : O} (hE : E α) (hα1 : ΩN 1 < α) (hα2 : α ≤ ΩN 2)
    (hT : ∀ i, ΩN 1 < i → i ≤ α → i < ΩN 2 → SNodesT m i) :
    (stT (m + 1)).R 0 α (one .z) := by
  intro q v G _ d
  apply stT_R_of_max_omegaN_one m
  set q' : O := max q (ΩN 1)
  have hq1 : ΩN 1 ≤ q' := le_max_right q (ΩN 1)
  have d' : (stT m).R q' v G := (stT m).weaken d (le_max_left q (ΩN 1)) le_rfl
  rcases lt_or_ge q' α with hq | hq
  · have sub0 : SPart (stT m).r (stT m).R
        (pair (algsK 2).i G (one .z)) q' (v + ω ^ (0 : O)) := by
      refine ⟨_, sNodesT_zero m d', ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, zero_le (a := sVal x), rfl⟩, ?_⟩
      rw [stT_r]
      intro ds c _ g _ _ w
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    have sub (i : O) (hi1 : ΩN 1 < i) (l : q' ≤ i) (hiα : i < α) : SPart (stT m).r (stT m).R
        (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hT i hi1 hiα.le (hiα.trans_le hα2) ((stT m).weaken d' l le_rfl), ?_⟩
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
      rw [stT_r]
      intro ds c _ g _ _ w
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    refine (stT m).join ⟨q', le_rfl, _, sub0⟩ ?_
    intro a e qa _ z hz c
    have hα_pos : 0 < α := zero_lt_one.trans (big hE)
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c hα_pos v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e (hy.trans_le hα2) fy) (big e)
    have yα : y + 1 < α := plus hE hy (big hE)
    have h1a : ΩN 1 + 1 < a := plus e (hq1.trans_lt qa) (big e)
    have h1α : ΩN 1 + 1 < α := plus hE hα1 (big hE)
    let i : O := max (ΩN 1 + 1) (max q' (y + 1))
    have hi1 : ΩN 1 < i := (lt_add_one (ΩN 1)).trans_le (le_max_left _ _)
    have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
    have hia : i < a := max_lt h1a (max_lt qa ya)
    have hiα : i < α := max_lt h1α (max_lt hq yα)
    have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨i, hia, v + ω ^ i,
      b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
      sub i hi1 hqi hiα⟩
  · rcases lt_or_ge α (ΩN 2) with hα_lt | hα_ge
    · have hstep := hT α hα1 le_rfl hα_lt d'
      apply (stT m).project hstep
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hq.trans hx, rfl⟩, ?_⟩
      rw [stT_r]
      intro ds c _ g _ _ w
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    · exact stT_R_large m (hα_ge.trans hq)

/-- **Truncated multi-stage `SStart` strictly above `ΩN 1`** for any epsilon number
`ΩN 1 < α ≤ ΩN 2`. -/
theorem sMulti_zero_of_nodes_above_E {α : O} (hE : E α) (hα1 : ΩN 1 < α) (hα2 : α ≤ ΩN 2)
    (hB : ∀ i, ΩN 1 < i → i ≤ α → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, ΩN 1 < i → i ≤ α → i < ΩN 2 → SNodesT m i) :
    SMulti α .z
  | 0 => sLiftG_zero_of_nodes_above_E hE hα1 hα2 hB
  | m + 1 => stT_succ_zero_of_nodes_above_E m hE hα1 hα2 (hT m)

/-- **Truncated `pendingK 1 2 .z` reflection strictly above `ΩN 1`** for any epsilon number
`ΩN 1 < α ≤ ΩN 2`. -/
theorem multiStrongK_pendingK_of_nodes_above_E {α : O} (hE : E α) (hα1 : ΩN 1 < α) (hα2 : α ≤ ΩN 2)
    (hB : ∀ i, ΩN 1 < i → i ≤ α → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, ΩN 1 < i → i ≤ α → i < ΩN 2 → SNodesT m i) :
    MultiStrongK 2 0 (by omega)
      (psiN 2 1 (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))) (pendingK 1 2 .z) :=
  (multiStrongK_pendingK_of_sMulti_E hα2 (sMulti_zero_of_nodes_above_E hE hα1 hα2 hB hT)).2

end EliminateDegenerateBand

/-! ### Section 3: Repaired Non-Vacuous `FloorJoinPred'` / `GoodF₀'` / `STestAskJoin'` -/

section RepairedFloorJoin

/-- **Repaired level-0 `join` predicate:** enforces `p < ΩN 1` so the quantifier
`∀ a, E a → p < a → a < ΩN 1 → ...` is never vacuous. -/
def FloorJoinPred' (p : O) (g : O → O) (t : O) : Prop :=
  p < ΩN 1 ∧ FloorJoinPred p g t

/-- **Non-vacuity of `FloorJoinPred'`:** for every `p < ΩN 1`,
`a := nfp (ω ^ ·) (p + 1)` is an epsilon number strictly between `p` and `ΩN 1`. -/
theorem exists_E_between_lt_omegaN_one {p : O} (hp : p < ΩN 1) :
    ∃ a : O, E a ∧ p < a ∧ a < ΩN 1 := by
  let a : O := Ordinal.nfp (fun x : O => ω ^ x) (p + 1)
  have haE : E a := by
    dsimp only [a]
    rw [← phiStep_one_eq_nfp_opow]
    exact phiStep_E 0 p
  have hpa : p < a :=
    (lt_add_one p).trans_le (Ordinal.le_nfp (fun x : O => ω ^ x) (p + 1))
  have hiter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] (p + 1) < ΩN 1 := by
    intro n
    induction n with
    | zero =>
      simpa using plus (omegaN_succ_E 0) hp (big (omegaN_succ_E 0))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact pow (omegaN_succ_E 0) ih
  have ha_lt : a < ΩN 1 := by
    have hle : a ≤ ⨆ n : ℕ, (fun x : O => ω ^ x)^[n] (p + 1) :=
      Ordinal.nfp_le (fun n => Ordinal.le_iSup (fun k : ℕ => (fun x : O => ω ^ x)^[k] (p + 1)) n)
    refine hle.trans_lt ?_
    have hΩ1 : ΩN 1 = (Cardinal.aleph 1).ord := by simp [ΩN]
    rw [hΩ1]
    apply Ordinal.lift_iSup_lt_of_lt_cof
    · rw [Cardinal.lift_id, Ordinal.lift_id, Cardinal.mk_nat]
      rw [Cardinal.isRegular_aleph_one.cof_ord]
      exact Cardinal.aleph0_lt_aleph_one
    · intro n
      simpa [hΩ1] using hiter n
  exact ⟨a, haE, hpa, ha_lt⟩

/-- **Exclusion of `p ≥ ΩN 1`:** directly kills `0113`'s `floorJoinPred_omegaN_one` vacuous leak. -/
theorem not_floorJoinPred'_of_ge_omegaN_one {p : O} (hp : ΩN 1 ≤ p) (g : O → O) (t : O) :
    ¬ FloorJoinPred' p g t :=
  fun h => hp.not_gt h.1

/-- **Exclusion of constant-branch inflation below `ΩN 1`:** for every floor `p`, every constant
branch strength `c < ΩN 1`, and every `t > c`, `¬ FloorJoinPred' p (fun _ => c) t`. -/
theorem not_floorJoinPred'_const_lt {p c t : O} (hc : c < ΩN 1) (hct : c < t) :
    ¬ FloorJoinPred' p (fun _ => c) t := by
  intro ⟨hp, _, _, hco⟩
  obtain ⟨a, haE, hma, ha1⟩ := exists_E_between_lt_omegaN_one (max_lt hp hc)
  have hpa : p < a := (le_max_left p c).trans_lt hma
  have hca : c < a := (le_max_right p c).trans_lt hma
  obtain ⟨q, _, hcc⟩ := hco a haE hpa ha1 c hct (GenHull.old hca)
  exact lt_irrefl c hcc

/-- Specialization at `c = 0`: `¬ FloorJoinPred' p (fun _ => 0) t` for every `p` and every `0 < t`. -/
theorem not_floorJoinPred'_zero_pos (p : O) {t : O} (ht : 0 < t) :
    ¬ FloorJoinPred' p (fun _ => 0) t :=
  not_floorJoinPred'_const_lt (omegaN_pos 1) ht

/-- **Repaired inductive floor-indexed family predicate `GoodF₀' p i Y`** on `Fam (Tree (sig 1))`,
requiring `FloorJoinPred'` (so `p < ΩN 1`) at `.ask 0` joins. -/
inductive GoodF₀' : O → O → Fam (Tree (sig 1)) → Prop where
  | zero (p : O) (Y : Fam (Tree (sig 1))) : GoodF₀' p 0 Y
  | weaken {p q i j : O} {Y : Fam (Tree (sig 1))} :
      GoodF₀' p i Y → p ≤ q → j ≤ i → GoodF₀' q j Y
  | subset {p i : O} {Y Z : Fam (Tree (sig 1))} :
      GoodF₀' p i Y → (∀ y, Z y → Y y) → GoodF₀' p i Z
  | union {p i : O} {Y₁ Y₂ : Fam (Tree (sig 1))} :
      GoodF₀' p i Y₁ → GoodF₀' p i Y₂ → GoodF₀' p i (unionFam Y₁ Y₂)
  | succ {p i : O} {Y : Fam (Tree (sig 1))} :
      GoodF₀' p i Y → GoodF₀' p (i + 1) (succFam .s Y)
  | lim {p : O} {f : ℕ → O} {Fs : ℕ → Fam (Tree (sig 1))} :
      (∀ n : ℕ, GoodF₀' p (f n) (Fs n)) → GoodF₀' p (⨆ n : ℕ, f (n + 1)) (limFam .lim Fs)
  | ask_join {p t : O} {F : Tree (sig 0) → Fam (Tree (sig 1))} {g : O → O} :
      (∀ q : O, GoodF₀' q (g q) (branchFam F q)) →
      FloorJoinPred' p g t →
      GoodF₀' p t (askFam F)

/-- `GoodF₀'` refines `0046`'s `GoodF₀`. -/
theorem goodF0'_to_goodF0 {p i : O} {Y : Fam (Tree (sig 1))} (h : GoodF₀' p i Y) :
    GoodF₀ p i Y := by
  induction h with
  | zero p Y => exact GoodF₀.zero p Y
  | weaken _ hpq hji ih => exact GoodF₀.weaken ih hpq hji
  | subset _ hsub ih => exact GoodF₀.subset ih hsub
  | union _ _ ih₁ ih₂ => exact GoodF₀.union ih₁ ih₂
  | succ _ ih => exact GoodF₀.succ ih
  | lim _ ih => exact GoodF₀.lim ih
  | ask_join _ hfj ih => exact GoodF₀.ask_join ih hfj.2

/-- **Repaired `.ask 0` join hypothesis for a test `A` and operator `op`:**
takes `FloorJoinPred' q g r` (so `q < ΩN 1` is enforced, blocking the vacuous `q = ΩN 1` leak). -/
def STestAskJoin' {α : Type} (A : STest α) (Inv : α → Prop) (op : α → Tree (sig 1) → α) : Prop :=
  ∀ ⦃p t q r : O⦄ ⦃P : Fam α⦄ ⦃F : Tree (sig 0) → Fam (Tree (sig 1))⦄ ⦃g : O → O⦄,
    (∀ a, P a → Inv a) → A.R p t P →
    (∀ q', A.R p (t + ω ^ (g q')) (pair op P (branchFam F q'))) →
    FloorJoinPred' q g r →
    A.R p (t + ω ^ r) (pair op P (askFam F))

/-- **Uniform `GoodF₀'`-indexed iteration on any `STestNodesBase` given repaired `STestAskJoin'`.** -/
theorem sTest_nodes_goodF0' {α : Type} (S : STestNodesBase α)
    (hAsk : STestAskJoin' S.A S.Inv S.op)
    {q i : O} {Y : Fam (Tree (sig 1))} (hY : GoodF₀' q i Y) :
    ∀ ⦃p t : O⦄ ⦃P : Fam α⦄, (∀ a, P a → S.Inv a) → S.A.R p t P →
      S.A.R p (t + ω ^ i) (pair S.op P Y) := by
  induction hY with
  | zero _ Y =>
    intro p t P hP d
    simpa [opow_zero] using S.zero_step (Y := Y) hP d
  | weaken _ _ hji ih =>
    intro p t P hP d
    exact S.A.weaken (ih hP d) le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos hji))
  | subset _ hsub ih =>
    intro p t P hP d
    apply S.A.project (ih hP d)
    rintro x _ _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨S.op a y, ⟨a, ha, y, hsub y hy, rfl⟩, S.A.refl x _⟩
  | union _ _ ih₁ ih₂ =>
    intro p t P hP d
    have hu := S.union (ih₁ hP d) (ih₂ hP d)
    apply S.A.project hu
    rintro x _ _ ⟨a, ha, y, hy | hy, rfl⟩
    · exact ⟨S.op a y, Or.inl ⟨a, ha, y, hy, rfl⟩, S.A.refl x _⟩
    · exact ⟨S.op a y, Or.inr ⟨a, ha, y, hy, rfl⟩, S.A.refl x _⟩
  | @succ q' j Y₀ _ ih =>
    intro p t P hP d
    rw [opow_add_one]
    have haux : ∀ n : ℕ, ∃ H : Fam α, (∀ a, H a → S.Inv a) ∧
        S.A.R p (t + ω ^ j * (n : O)) H ∧
        ∀ a, P a → ∀ y, Y₀ y → H ((fun d => S.op d y)^[n] a) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, hP, d, fun _ ha _ _ => ha⟩
      | succ n ihn =>
        obtain ⟨H, hHinv, rH, hH⟩ := ihn
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ?_, ih hHinv rH, fun a ha y hy => ?_⟩
        · rintro _ ⟨a, ha, y, _, rfl⟩; exact S.inv_op a (hHinv a ha) y
        · rw [Function.iterate_succ_apply']; exact ⟨_, hH a ha y hy, y, hy, rfl⟩
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (succFam .s Y₀)) p
        (t + ω ^ j * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := haux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, hH a ha y hy, S.s_rel x a (hP a ha) y n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos j omega0_pos))
    obtain ⟨k, hk⟩ := O11Gain2.dyCof hnorm hz
    have hk' : z < t + ω ^ j * ((2 ^ (k + 1) : ℕ) : O) :=
      hk.trans (hnorm.strictMono (by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
    exact ⟨p, pa, _, hk', sub k⟩
  | @lim q' f Fs _ ih =>
    intro p t P hP d
    have sub (n : ℕ) : SPart S.A.r S.A.R (pair S.op P (limFam .lim Fs)) p
        (t + ω ^ f (n + 1)) := by
      refine ⟨pair S.op P (Fs (n + 1)), ih (n + 1) hP d, ?_⟩
      rintro x _ _ ⟨a, ha, _, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, g (n + 1), hg (n + 1), rfl⟩, S.lim_rel x a (hP a ha) g n⟩
    refine S.A.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a ea pa _ z hz hc
    rcases eq_zero_or_pos (⨆ n : ℕ, f (n + 1)) with hsup | hsup
    · exact ⟨p, pa, _, by
        rw [hsup] at hz
        exact hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := _)))),
        sub 0⟩
    obtain ⟨y, hy, _, hzy⟩ := interpolate_gen (N := 2) (k := 1) (by omega) ea hc hsup t hz
    obtain ⟨n, hyn⟩ := Ordinal.lt_iSup_iff.mp hy
    exact ⟨p, pa, t + ω ^ f (n + 1),
      hzy.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hyn))),
      sub n⟩
  | @ask_join q' r F g _ hfj ih =>
    intro p t P hP d
    exact hAsk hP d (fun q'' => ih q'' hP d) hfj

/-- Repaired `GoodF₀'`-indexed iteration at every stage `m : ℕ`, conditional on `STestAskJoin'`. -/
theorem stT_nodes_goodF0'_of_askJoin' (m : ℕ)
    (hAsk : STestAskJoin' (stT m) (fun _ => True) (fun a y => (innerAlgK 1).i a (weaken y)))
    {q i : O} {Y : Fam (Tree (sig 1))} (hY : GoodF₀' q i Y)
    {p t : O} {P : Fam (Tree (sig 2))} (d : (stT m).R p t P) :
    (stT m).R p (t + ω ^ i)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P Y) :=
  sTest_nodes_goodF0' (stTNodesBase m) hAsk hY (fun _ _ => trivial) d

end RepairedFloorJoin

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Verification -/

section R1Checks

/-- `R1Calculator` kernel verification for `< ε₀` base ordinals (`by decide`). -/
theorem r1_cone_down_stower_floor_collapse_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1Checks

#print axioms not_sCof_of_le_omegaN_one
#print axioms incStageAt_iff_omegaN_one
#print axioms sGround_R_iff_omegaN_one
#print axioms sGround_R_iff_zero_of_le_omegaN_one
#print axioms gBodies_R_iff_omegaN_one
#print axioms gBodies_R_iff_zero_of_le_omegaN_one
#print axioms stT_R_iff_omegaN_one
#print axioms stT_R_iff_zero_of_le_omegaN_one
#print axioms gBodies_R_of_max_omegaN_one
#print axioms stT_R_of_max_omegaN_one
#print axioms sNodesB_le_omegaN_one_forces_zero
#print axioms sNodesB_omegaN_one_forces_psiN_omegaN_one
#print axioms sLiftG_zero_of_nodes_above
#print axioms stT_succ_zero_of_nodes_above
#print axioms sStart_of_nodes_above
#print axioms level_two_of_nodes_above
#print axioms sNodesB_limit_above
#print axioms sNodesT_limit_above
#print axioms sNodesB_above_of_base_and_succ
#print axioms sNodesT_above_of_base_and_succ
#print axioms level_two_of_base_and_succ_above
#print axioms sLiftG_zero_of_nodes_above_E
#print axioms stT_succ_zero_of_nodes_above_E
#print axioms sMulti_zero_of_nodes_above_E
#print axioms multiStrongK_pendingK_of_nodes_above_E
#print axioms exists_E_between_lt_omegaN_one
#print axioms not_floorJoinPred'_of_ge_omegaN_one
#print axioms not_floorJoinPred'_const_lt
#print axioms not_floorJoinPred'_zero_pos
#print axioms goodF0'_to_goodF0
#print axioms sTest_nodes_goodF0'
#print axioms stT_nodes_goodF0'_of_askJoin'
#print axioms r1_cone_down_stower_floor_collapse_check

end LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
