import LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
import LogicUnity.CrossRepo.ConeDownTransfer2
import LogicUnity.CrossRepo.ConeDownGoodFFloorInvariance
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Ask-Free `SNodesB`/`SNodesT` Inflation Diagnosis,
# `[1, B]` Band Elimination Below `ψ₁(0)`, and `STestAskJoin'` Threshold-Step Leak

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStart`)
under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerBandElimination`:

- **Section 1 (Ask-Free `sVal` Lower Bound & `SNodesB (Ω₁ + 1)` / `[Ω₁ + 1, Ω₁ · 2)` Inflation):**
  Proves unconditionally in ZFC that every ask-free level-1 tree `y : Tree (sig 1)` satisfies
  `ΩN 1 + evalM 1 y ≤ sVal y` (`omegaN_one_add_evalM_le_sVal`), and that every countable ordinal
  `α < ΩN 1` is realized by an ask-free `y : Tree (sig 1)` with `evalM 1 y = α`
  (`exists_askFree1_evalM_eq`). Consequently:
  - `.s .z ∈ aboveS (ΩN 1 + 1)` (and `y_α ∈ aboveS (ΩN 1 + α)` for every `α < ΩN 1`).
  - `SNodesB (ΩN 1 + 1)` (the base obligation of `ConeDownSTowerFloorCollapse.level_two_of_base_and_succ_above`)
    forces `gBodies.R 0 (ω ^ (ΩN 1 + 1)) (one ((algsK 1).b (muK 1) (.s .z)))` and
    `MultiStrongK 2 0 _ (psiN 2 1 (bill 0 (ω ^ (ΩN 1 + 1)))) (nodeF ((algsK 1).b (muK 1) (.s .z) (pendingK 1 0)) .z .z)`,
    and `SNodesT m (ΩN 1 + 1)` forces `(stT m).R 0 (ω ^ (ΩN 1 + 1))` on `(innerAlgK 1).i a (weaken (.s .z))`,
    inflating the true `ω = ω ^ 1` ask-free strength of `.s .z` by an entire `ΩN 1` exponent.
- **Section 2 (Elimination of Every Initial Band `[1, B]` with `B < psiN 2 1 0 = ε_{Ω₁+1}`):**
  Proves `psiN_two_one_zero_le_of_E_gt_omegaN_one`: every epsilon number `a > ΩN 1` satisfies
  `psiN 2 1 0 ≤ a`. Using this together with `ConeDownSTowerFloorCollapse`'s `≤ ΩN 1` floor-collapse,
  sharpens `sStart_of_nodes_above`, `level_two_of_base_and_succ_above`, and the truncated
  epsilon-`α` bridge from `B = ΩN 1` to **any `B < psiN 2 1 0`**:
  - `sStart_of_nodes_above_lt_psiN_zero` and `level_two_of_base_and_succ_above_lt_psiN_zero`:
    `SStart` and `TopBridge 2 2 ∧ L 2 < H 5` reduce strictly to base `B + 1` and successor strictly
    above `B`, for any chosen `B < psiN 2 1 0` (in particular `B = ΩN 1 * 2`, completely
    eliminating the entire ask-free band `[1, ΩN 1 * 2]`).
- **Section 3 (Non-Vacuous Threshold-Step Leak in `ConeDownSTowerFloorCollapse`'s Repaired
  `STestAskJoin'` and Its `< ε₀` Floor-Restricted Repair):**
  Proves that `ConeDownSTowerFloorCollapse`'s repaired `FloorJoinPred'` / `STestAskJoin'` (which
  only enforces `q < ΩN 1`) still suffers a non-vacuous threshold-step leak at EVERY `q₀ < ΩN 1`:
  - `floorJoinPred'_step`: for every `q₀ < ΩN 1` and every `R < ΩN 2`,
    `FloorJoinPred' q₀ (stepG q₀ R) R` holds (witnessed by `q' = q₀ < a`).
  - `goodF0'_threshStep_of_askFree`: for every `q₀ < ΩN 1` and every ask-free `T₀ : Tree (sig 1)`,
    `GoodF₀' q₀ (evalM 1 T₀) (one (threshStepTree q₀ T₀))` holds.
  - `sTestAskJoin'_threshStep_leak`: `STestAskJoin'` on any `STestNodesBase` (both `gBodies` and
    `stT m`) discards the floor `q₀` and forces `S.A.R 0 (ω ^ evalM 1 T₀)` at `p = 0` on
    `threshStepTree q₀ T₀` for every `q₀ < ΩN 1` and every ask-free `T₀` (every `R < ΩN 1`).
  - `sTestAskJoin'_threshA0_contrast`: specializing to `q₀ = threshA0 < ΩN 1`,
    `threshStepTree threshA0 T₀ = .ask (newSlot (sig 0)) (threshFam T₀)` is unconditionally capped
    by `psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 < psiN 2 0 (capN 2)`
    (`ConeDownTransfer2.strM_mono_threshold_bound`), yet `STestAskJoin'` forces `gBodies.R 0 (ω ^ R)`
    and `(stT m).R 0 (ω ^ R)` on it at `p = 0` for all `R < ΩN 1`.
  - Introduces the `< ε₀`-restricted repair `FloorJoinPredEps0` / `GoodF₀Eps0` / `STestAskJoinEps0`,
    proves `eps0 ≤ threshA0` and `¬ FloorJoinPredEps0 threshA0 (stepG threshA0 R) R` (blocking the
    `threshA0` leak), and proves uniform `sTest_nodes_goodF0Eps0`.
- **Section 4 (`R1Calculator` `< ε₀` Kernel Verification & `#print axioms`).**

Note on scope: this file does NOT prove `SStart`, `SNodesB (B + 1)`, `SNodesT m (B + 1)`, or
`STestAskJoinEps0`. It diagnoses why the `SNodesB (ΩN 1 + 1)` base and `STestAskJoin'` are
over-strong / leaky, eliminates every `[1, B]` band with `B < psiN 2 1 0` from `SStart`, and
sharpens the floor-guarded `.ask 0` interface to `< ε₀`.
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerBandElimination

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
open LogicUnity.CrossRepo.ConeDownTransfer2

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

/-! ### Section 1: Ask-Free `sVal` Lower Bound & `SNodesB (Ω₁ + 1)` / `[Ω₁ + 1, Ω₁ · 2)` Inflation -/

section AskFreeInflation

/-- Unconditional ask-free lower bound on `sVal`: for every ask-free `y : Tree (sig 1)`,
`ΩN 1 + evalM 1 y ≤ sVal y`. -/
theorem omegaN_one_add_evalM_le_sVal {y : Tree (sig 1)} (hy : AF1 y) :
    ΩN 1 + evalM 1 y ≤ sVal y := by
  induction y with
  | z =>
    rw [evalM_zero_tree, add_zero]
    exact omegaN_one_le_sVal .z
  | s y ih =>
    rw [evalM_succ_tree, ← add_assoc]
    have hlt0 : ΩN 1 + evalM 1 y < ΩN 2 :=
      plus (omegaN_succ_E 1) (omegaN_strictMono (by omega : 1 < 2)) (evalM_lt_omegaN_succ 1 y)
    have hlt1 : ΩN 1 + evalM 1 y + 1 < ΩN 2 :=
      plus (omegaN_succ_E 1) hlt0 (big (omegaN_succ_E 1))
    have hm : MultiStrongK 2 0 (by omega) (ΩN 1 + evalM 1 y) y :=
      (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega) hlt0 y).mpr (ih hy)
    exact (multiStrongK_iff_le_strM (N := 2) (k := 0) (by omega) hlt1 (.s y)).mp
      (multiStrongK_succ hm)
  | lim f ih =>
    rw [evalM_lim_tree]
    have hsup : ΩN 1 + ⨆ n : ℕ, evalM 1 (f (n + 1)) =
        ⨆ n : ℕ, (ΩN 1 + evalM 1 (f (n + 1))) :=
      Ordinal.add_iSup (ΩN 1) (fun n : ℕ => evalM 1 (f (n + 1)))
    rw [hsup]
    refine (Ordinal.iSup_le fun n => ?_).trans (strM_lim_ge (N := 2) (k := 0) (by omega) f)
    exact (ih (n + 1) (hy (n + 1))).trans
      (Ordinal.le_iSup (fun k : ℕ => sVal (f (k + 1))) n)
  | ask _ _ => exact False.elim hy

/-- Concrete specialization: `.s .z` belongs to `aboveS (ΩN 1 + 1)`. -/
theorem succ_zero_mem_aboveS_omegaN_one_add_one : aboveS (ΩN 1 + 1) (.s .z) := by
  have h := omegaN_one_add_evalM_le_sVal (y := .s .z) trivial
  simpa [aboveS, evalM_succ_tree, evalM_zero_tree] using h

/-- Every countable ordinal `α < ΩN 1` is realized as `evalM 1 y` for an ask-free `y : Tree (sig 1)`. -/
theorem exists_askFree1_evalM_eq : ∀ α : O, α < ΩN 1 → ∃ y : Tree (sig 1), AF1 y ∧ evalM 1 y = α := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _
    exact ⟨.z, trivial, evalM_zero_tree 1⟩
  | add_one β ih =>
    intro hβ
    obtain ⟨y, hy, heq⟩ := ih ((lt_add_one β).trans hβ)
    exact ⟨.s y, hy, by rw [evalM_succ_tree, heq]⟩
  | limit β hlim ih =>
    intro hβ
    have hβ_lt_aleph1 : β.card < Cardinal.aleph 1 := by
      have hΩ1 : ΩN 1 = (Cardinal.aleph 1).ord := by simp [ΩN]
      rw [hΩ1] at hβ
      exact Cardinal.lt_ord.mp hβ
    have hβ_le_aleph0 : β.card ≤ Cardinal.aleph0 := by
      rw [← Cardinal.succ_aleph0] at hβ_lt_aleph1
      exact Order.le_of_lt_succ hβ_lt_aleph1
    haveI : Nonempty (Set.Iio β) := ⟨⟨0, hlim.pos⟩⟩
    have hcnt : (Set.Iio β).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Ordinal.lift_card]
      simpa using Cardinal.lift_le.{1, 0}.mpr hβ_le_aleph0
    haveI : Countable (Set.Iio β) := hcnt.to_subtype
    obtain ⟨e, he_surj⟩ := exists_surjective_nat (Set.Iio β)
    have hstep : ∀ n : ℕ, ∃ y : Tree (sig 1), AF1 y ∧ evalM 1 y = (e n).val :=
      fun n => ih (e n).val (e n).prop ((e n).prop.trans hβ)
    choose f hf_af hf_eq using hstep
    refine ⟨.lim (fun n => match n with | 0 => .z | k + 1 => f k), ?_, ?_⟩
    · intro n
      cases n with
      | zero => trivial
      | succ k => exact hf_af k
    · rw [evalM_lim_tree]
      have hrew : (fun n : ℕ => evalM 1 (match n + 1 with | 0 => .z | k + 1 => f k)) =
          fun n : ℕ => (e n).val := by
        funext n
        exact hf_eq n
      rw [hrew]
      apply le_antisymm
      · exact Ordinal.iSup_le fun n => (e n).prop.le
      · by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := he_surj ⟨⨆ k : ℕ, (e k).val, hlt⟩
        have hval : (e n).val = ⨆ k : ℕ, (e k).val := congrArg Subtype.val hn
        have hsucc_lt : (e n).val + 1 < β := hlim.add_one_lt (e n).prop
        obtain ⟨m, hm⟩ := he_surj ⟨(e n).val + 1, hsucc_lt⟩
        have hmval : (e m).val = (e n).val + 1 := congrArg Subtype.val hm
        have hle : (e n).val + 1 ≤ ⨆ k : ℕ, (e k).val :=
          hmval ▸ Ordinal.le_iSup (fun k : ℕ => (e k).val) m
        exact (lt_add_one (e n).val).not_ge (hval ▸ hle)

/-- Every `α < ΩN 1` has an ask-free witness `y ∈ aboveS (ΩN 1 + α)` with `evalM 1 y = α`. -/
theorem exists_askFree1_mem_aboveS {α : O} (hα : α < ΩN 1) :
    ∃ y : Tree (sig 1), AF1 y ∧ evalM 1 y = α ∧ aboveS (ΩN 1 + α) y := by
  obtain ⟨y, hy, heq⟩ := exists_askFree1_evalM_eq α hα
  exact ⟨y, hy, heq, by rw [aboveS, ← heq]; exact omegaN_one_add_evalM_le_sVal hy⟩

/-- **`SNodesB (ΩN 1 + 1)` inflation on `.s .z`:**
`SNodesB (ΩN 1 + 1)` (the base obligation of `level_two_of_base_and_succ_above`) forces
`gBodies.R 0 (ω ^ (ΩN 1 + 1))` on the single ask-free tree `.s .z` (whose unconditional ask-free
strength is only `ω = ω ^ 1`), and hence forces
`MultiStrongK 2 0 _ (psiN 2 1 (bill 0 (ω ^ (ΩN 1 + 1))))` on its `nodeF` orbit. -/
theorem sNodesB_omegaN_one_add_one_forces_succ_zero (h : SNodesB (ΩN 1 + 1)) :
    gBodies.R 0 (ω ^ (ΩN 1 + 1)) (one ((algsK 1).b (muK 1) (.s .z))) ∧
    MultiStrongK 2 0 (by omega) (psiN 2 1 (bill 0 (ω ^ (ΩN 1 + 1))))
      (nodeF ((algsK 1).b (muK 1) (.s .z) (pendingK 1 0)) .z .z) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hstep := h hK gBodies_muK_one
  rw [zero_add] at hstep
  have hbody : gBodies.R 0 (ω ^ (ΩN 1 + 1)) (one ((algsK 1).b (muK 1) (.s .z))) := by
    apply gBodies.project hstep
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, .s .z, succ_zero_mem_aboveS_omegaN_one_add_one, rfl⟩, gBodies.refl x _⟩
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hg := hbody le_rfl hG sBase_pendingK_zero
  have hg1 : sGround.R 0 (bill 0 (ω ^ (ΩN 1 + 1))) (one ((algsK 1).b (muK 1) (.s .z) (pendingK 1 0))) := by
    apply sGround.project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) (.s .z), rfl, rfl⟩, sGround.refl x _⟩
  exact ⟨hbody, sOrbit_reflect hg1⟩

/-- **`SNodesT m (ΩN 1 + 1)` inflation on `.s .z`:**
for every stage `m` and any `a` with `(stT m).R 0 0 (one a)`, `SNodesT m (ΩN 1 + 1)` forces
`(stT m).R 0 (ω ^ (ΩN 1 + 1))` on `(innerAlgK 1).i a (weaken (.s .z))`. -/
theorem sNodesT_omegaN_one_add_one_forces_succ_zero (m : ℕ) (h : SNodesT m (ΩN 1 + 1))
    {a : Tree (sig 2)} (ha : (stT m).R 0 0 (one a)) :
    (stT m).R 0 (ω ^ (ΩN 1 + 1)) (one ((innerAlgK 1).i a (weaken (.s .z)))) := by
  have hstep := h ha
  rw [zero_add] at hstep
  apply (stT m).project hstep
  rintro x _ _ rfl
  exact ⟨_, ⟨a, rfl, .s .z, succ_zero_mem_aboveS_omegaN_one_add_one, rfl⟩, (stT m).refl x _⟩

/-- **Full ask-free band `[ΩN 1 + 1, ΩN 1 * 2)` inflation:**
for every `α < ΩN 1`, `SNodesB (ΩN 1 + α)` forces `gBodies.R 0 (ω ^ (ΩN 1 + α))` on an ask-free
tree `y` of height `evalM 1 y = α`. -/
theorem sNodesB_askFree_band_inflation {α : O} (hα : α < ΩN 1) (h : SNodesB (ΩN 1 + α)) :
    ∃ y : Tree (sig 1), AF1 y ∧ evalM 1 y = α ∧
      gBodies.R 0 (ω ^ (ΩN 1 + α)) (one ((algsK 1).b (muK 1) y)) := by
  obtain ⟨y, hy_af, hy_eq, hy_mem⟩ := exists_askFree1_mem_aboveS hα
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hstep := h hK gBodies_muK_one
  rw [zero_add] at hstep
  refine ⟨y, hy_af, hy_eq, ?_⟩
  apply gBodies.project hstep
  rintro x _ _ rfl
  exact ⟨_, ⟨muK 1, rfl, y, hy_mem, rfl⟩, gBodies.refl x _⟩

end AskFreeInflation

/-! ### Section 2: Elimination of Every Initial Band `[1, B]` Below `psiN 2 1 0 = ε_{Ω₁+1}` -/

section BandEliminationBelowPsi1Zero

/-- Every epsilon number `a` strictly above `ΩN 1` satisfies `psiN 2 1 0 ≤ a`.
In particular, there are no epsilon numbers in the open interval `(ΩN 1, psiN 2 1 0)`. -/
theorem psiN_two_one_zero_le_of_E_gt_omegaN_one {a : O} (haE : E a) (h1a : ΩN 1 < a) :
    psiN 2 1 0 ≤ a := by
  apply genPsi_le (by simpa [baseN] using h1a)
  rw [GenReflect]
  exact ⟨haE, fun _ hz => False.elim ((zero_le (a := _)).not_gt hz)⟩

/-- `ΩN 1 < psiN 2 1 0` and `ΩN 1 * 2 < psiN 2 1 0`. -/
theorem omegaN_one_mul_two_lt_psiN_two_one_zero : ΩN 1 * 2 < psiN 2 1 0 := by
  have hE : E (psiN 2 1 0) := psiN_E 2 1 0
  have h1 : ΩN 1 < psiN 2 1 0 := by simpa [baseN] using (psiN_spec 2 1 0).1
  have h2 : ΩN 1 + ΩN 1 < psiN 2 1 0 := plus hE h1 h1
  have hmul : ΩN 1 * (2 : O) = ΩN 1 + ΩN 1 := by
    have h2eq : (2 : O) = 1 + 1 := by norm_num
    rw [h2eq, mul_add, mul_one]
  simpa [hmul] using h2

/-- Helper: for any `B < psiN 2 1 0` and any epsilon number `a` with `ΩN 1 < a`, `B + 1 < a`. -/
theorem add_one_lt_of_lt_psiN_two_one_zero {B a : O} (hB : B < psiN 2 1 0)
    (haE : E a) (h1a : ΩN 1 < a) : B + 1 < a :=
  plus haE (hB.trans_le (psiN_two_one_zero_le_of_E_gt_omegaN_one haE h1a)) (big haE)

/-- **Stage 0 of `SStart` using ONLY `SNodesB i` strictly above `B`**, for any fixed
`B < psiN 2 1 0` (eliminating the entire initial band `[1, B]`). -/
theorem sLiftG_zero_of_nodes_above_lt_psiN_zero {B : O} (hB_lt : B < psiN 2 1 0)
    (hB : ∀ i, B < i → i < ΩN 2 → SNodesB i) :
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
  have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) : SPart gBodies.r gBodies.R
      (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hB i hiB hi2 hK (gBodies.weaken d' l le_rfl), ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  refine gBodies.join ⟨q', le_rfl, _, sub0⟩ ?_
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

/-- **Stage `m + 1` of `SStart` using ONLY `SNodesT m i` strictly above `B`**, for any fixed
`B < psiN 2 1 0`. -/
theorem stT_succ_zero_of_nodes_above_lt_psiN_zero (m : ℕ) {B : O} (hB_lt : B < psiN 2 1 0)
    (hT : ∀ i, B < i → i < ΩN 2 → SNodesT m i) :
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
  have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) : SPart (stT m).r (stT m).R
      (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
    refine ⟨_, hT i hiB hi2 ((stT m).weaken d' l le_rfl), ?_⟩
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
  have hBa : B + 1 < a := add_one_lt_of_lt_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
  let i : O := max (B + 1) (max q' (y + 1))
  have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
  have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
  have hia : i < a := max_lt hBa (max_lt qa ya)
  have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨i, hia, v + ω ^ i,
    b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
    sub i hiB hqi (hia.trans ha_lt)⟩

/-- **`SStart` strictly above any fixed `B < psiN 2 1 0`.** -/
theorem sStart_of_nodes_above_lt_psiN_zero {B : O} (hB_lt : B < psiN 2 1 0)
    (hB : ∀ i, B < i → i < ΩN 2 → SNodesB i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN 2 → SNodesT m i) : SStart
  | 0 => sLiftG_zero_of_nodes_above_lt_psiN_zero hB_lt hB
  | m + 1 => stT_succ_zero_of_nodes_above_lt_psiN_zero m hB_lt (hT m)

/-- Unconditional limit closure for `SNodesB` strictly above any `B`. -/
theorem sNodesB_limit_above_of {B i : O} (hiB : B < i) (hi : Order.IsSuccLimit i)
    (ih : ∀ j, B < j → j < i → SNodesB j) : SNodesB i := by
  intro p t K hK d
  have sub0 : SPart gBodies.r gBodies.R (pair (algsK 1).b K (aboveS i)) p (t + ω ^ (0 : O)) := by
    refine ⟨_, sNodesB_zero hK d, ?_⟩
    rintro x _ _ ⟨c, hc, y, _, rfl⟩
    exact ⟨_, ⟨c, hc, y, zero_le (a := sVal y), rfl⟩, gBodies.refl x _⟩
  have sub (j : O) (hjB : B < j) (hji : j < i) :
      SPart gBodies.r gBodies.R (pair (algsK 1).b K (aboveS i)) p (t + ω ^ j) := by
    refine ⟨_, ih j hjB hji hK d, ?_⟩
    rintro x _ _ ⟨c, hc, y, hy, rfl⟩
    exact ⟨_, ⟨c, hc, y, hji.le.trans hy, rfl⟩, gBodies.refl x _⟩
  refine gBodies.join ⟨p, le_rfl, _, sub0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
  let j : O := max (B + 1) (y + 1)
  have hjB : B < j := (lt_add_one B).trans_le (le_max_left _ _)
  have hji : j < i := max_lt (hi.add_one_lt hiB) (hi.add_one_lt hy)
  have hyj : y < j := (lt_add_one y).trans_le (le_max_right _ _)
  exact ⟨p, pa, _, b j hyj, sub j hjB hji⟩

/-- Unconditional limit closure for `SNodesT m` strictly above any `B`. -/
theorem sNodesT_limit_above_of (m : ℕ) {B i : O} (hiB : B < i) (hi : Order.IsSuccLimit i)
    (ih : ∀ j, B < j → j < i → SNodesT m j) : SNodesT m i := by
  intro p t P d
  have sub0 : SPart (stT m).r (stT m).R
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveS i))
      p (t + ω ^ (0 : O)) := by
    refine ⟨_, sNodesT_zero m d, ?_⟩
    rintro x _ _ ⟨a, ha, y, _, rfl⟩
    exact ⟨_, ⟨a, ha, y, zero_le (a := sVal y), rfl⟩, (stT m).refl x _⟩
  have sub (j : O) (hjB : B < j) (hji : j < i) :
      SPart (stT m).r (stT m).R
        (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveS i))
        p (t + ω ^ j) := by
    refine ⟨_, ih j hjB hji d, ?_⟩
    rintro x _ _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨_, ⟨a, ha, y, hji.le.trans hy, rfl⟩, (stT m).refl x _⟩
  refine (stT m).join ⟨p, le_rfl, _, sub0⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
  let j : O := max (B + 1) (y + 1)
  have hjB : B < j := (lt_add_one B).trans_le (le_max_left _ _)
  have hji : j < i := max_lt (hi.add_one_lt hiB) (hi.add_one_lt hy)
  have hyj : y < j := (lt_add_one y).trans_le (le_max_right _ _)
  exact ⟨p, pa, _, b j hyj, sub j hjB hji⟩

/-- Transfinite induction strictly above any `B` for `SNodesB`. -/
theorem sNodesB_above_of_base_and_succ_at (B : O)
    (hbase : SNodesB (B + 1))
    (hsucc : ∀ i, B < i → i < ΩN 2 → SNodesB i → SNodesB (i + 1)) :
    ∀ i, B < i → i < ΩN 2 → SNodesB i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (not_lt.mpr (zero_le (a := B)))
  | add_one i ih =>
    intro hiB hi2
    rcases lt_or_eq_of_le (Order.le_of_lt_add_one hiB) with hlt | heq
    · have hi2' : i < ΩN 2 := (lt_add_one i).trans hi2
      exact hsucc i hlt hi2' (ih hlt hi2')
    · rw [← heq]; exact hbase
  | limit i hlim ih =>
    intro hiB hi2
    exact sNodesB_limit_above_of hiB hlim (fun j hjB hji => ih j hji hjB (hji.trans hi2))

/-- Transfinite induction strictly above any `B` for `SNodesT m`. -/
theorem sNodesT_above_of_base_and_succ_at (m : ℕ) (B : O)
    (hbase : SNodesT m (B + 1))
    (hsucc : ∀ i, B < i → i < ΩN 2 → SNodesT m i → SNodesT m (i + 1)) :
    ∀ i, B < i → i < ΩN 2 → SNodesT m i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro h; exact absurd h (not_lt.mpr (zero_le (a := B)))
  | add_one i ih =>
    intro hiB hi2
    rcases lt_or_eq_of_le (Order.le_of_lt_add_one hiB) with hlt | heq
    · have hi2' : i < ΩN 2 := (lt_add_one i).trans hi2
      exact hsucc i hlt hi2' (ih hlt hi2')
    · rw [← heq]; exact hbase
  | limit i hlim ih =>
    intro hiB hi2
    exact sNodesT_limit_above_of m hiB hlim (fun j hjB hji => ih j hji hjB (hji.trans hi2))

/-- **Sharpened two-obligation reduction for Level 2 of Down strictly above ANY `B < psiN 2 1 0`:**
`TopBridge 2 2 ∧ L 2 < H 5` reduces strictly to base `B + 1` and successor strictly above `B`.
In particular, taking `B = ΩN 1 * 2` eliminates the entire ask-free band `[1, ΩN 1 * 2]`. -/
theorem level_two_of_base_and_succ_above_lt_psiN_zero {B : O} (hB_lt : B < psiN 2 1 0)
    (hB_base : SNodesB (B + 1))
    (hB_succ : ∀ i, B < i → i < ΩN 2 → SNodesB i → SNodesB (i + 1))
    (hT_base : ∀ m, SNodesT m (B + 1))
    (hT_succ : ∀ m, ∀ i, B < i → i < ΩN 2 → SNodesT m i → SNodesT m (i + 1)) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_sStart
    (sStart_of_nodes_above_lt_psiN_zero hB_lt
      (sNodesB_above_of_base_and_succ_at B hB_base hB_succ)
      (fun m => sNodesT_above_of_base_and_succ_at m B (hT_base m) (hT_succ m)))

/-- Concrete specialization at `B = ΩN 1 * 2`: completely eliminates the ask-free band `[1, ΩN 1 * 2]`. -/
theorem level_two_of_base_and_succ_above_omegaN_one_mul_two
    (hB_base : SNodesB (ΩN 1 * 2 + 1))
    (hB_succ : ∀ i, ΩN 1 * 2 < i → i < ΩN 2 → SNodesB i → SNodesB (i + 1))
    (hT_base : ∀ m, SNodesT m (ΩN 1 * 2 + 1))
    (hT_succ : ∀ m, ∀ i, ΩN 1 * 2 < i → i < ΩN 2 → SNodesT m i → SNodesT m (i + 1)) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_base_and_succ_above_lt_psiN_zero omegaN_one_mul_two_lt_psiN_two_one_zero
    hB_base hB_succ hT_base hT_succ

end BandEliminationBelowPsi1Zero

/-! ### Section 3: Non-Vacuous Threshold-Step Leak in `STestAskJoin'` & `< ε₀` Repair -/

section ThresholdStepLeakAndRepair

private def uncast0' (w : (extend (sig 0)).get (newSlot (sig 0))) : Tree (sig 0) :=
  cast (newSlot_get (sig 0)) w

private theorem uncast0'_cast (x : Tree (sig 0)) :
    uncast0' (cast (newSlot_get (sig 0)).symm x) = x :=
  cast_cast _ _ x

/-- Threshold-step branch family at floor `q₀`: `.z` below `q₀`, `T₀` from `q₀` onward. -/
noncomputable def threshStepFam (q₀ : O) (T₀ : Tree (sig 1)) : Tree (sig 0) → Fam (Tree (sig 1)) :=
  fun x => @ite _ (evalM 0 x < q₀) (Classical.dec _) (one .z) (one T₀)

/-- Threshold-step `.ask 0` witness tree belonging to `askFam (threshStepFam q₀ T₀)`. -/
noncomputable def threshStepTree (q₀ : O) (T₀ : Tree (sig 1)) : Tree (sig 1) :=
  .ask (newSlot (sig 0)) (fun w => @ite _ (evalM 0 (uncast0' w) < q₀) (Classical.dec _) .z T₀)

/-- Step strength profile `stepG q₀ R`: `0` below `q₀`, `R` from `q₀` onward. -/
noncomputable def stepG (q₀ R : O) : O → O :=
  fun q' => @ite _ (q' < q₀) (Classical.dec _) 0 R

theorem threshStepTree_mem_askFam (q₀ : O) (T₀ : Tree (sig 1)) :
    askFam (threshStepFam q₀ T₀) (threshStepTree q₀ T₀) := by
  refine ⟨fun w => @ite _ (evalM 0 (uncast0' w) < q₀) (Classical.dec _) .z T₀, ?_, rfl⟩
  intro x
  dsimp only [threshStepFam]
  erw [uncast0'_cast]
  split_ifs <;> rfl

theorem threshStepTree_threshA0_eq (T₀ : Tree (sig 1)) :
    threshStepTree threshA0 T₀ = .ask (newSlot (sig 0)) (threshFam T₀) := rfl

/-- **Non-vacuous `FloorJoinPred'` witness for every `q₀ < ΩN 1` and every `R < ΩN 2`:**
`FloorJoinPred' q₀ (stepG q₀ R) R` holds unconditionally (picking `q' = q₀ < a`). -/
theorem floorJoinPred'_step {q₀ R : O} (hq₀ : q₀ < ΩN 1) (hR : R < ΩN 2) :
    FloorJoinPred' q₀ (stepG q₀ R) R := by
  refine ⟨hq₀, hR, ⟨0, zero_le (a := q₀), 0, zero_le (a := stepG q₀ R 0)⟩, ?_⟩
  intro a _ hq₀a _ z hz _
  refine ⟨q₀, hq₀a, ?_⟩
  dsimp only [stepG]
  rw [if_neg (lt_irrefl q₀)]
  exact hz

/-- Every ask-free `y : Tree (sig 1)` satisfies `GoodF₀' p (evalM 1 y) (one y)` for every `p`. -/
theorem goodF0'_of_askFree1 {y : Tree (sig 1)} (hy : AF1 y) (p : O) :
    GoodF₀' p (evalM 1 y) (one y) := by
  induction y with
  | z =>
    rw [evalM_zero_tree]
    exact GoodF₀'.zero p (one .z)
  | s y ih =>
    rw [evalM_succ_tree]
    apply GoodF₀'.subset (GoodF₀'.succ (ih hy))
    rintro _ rfl
    exact ⟨y, rfl, rfl⟩
  | lim f ih =>
    rw [evalM_lim_tree]
    apply GoodF₀'.subset (GoodF₀'.lim (fun n => ih n (hy n)))
    rintro _ rfl
    exact ⟨f, fun _ => rfl, rfl⟩
  | ask _ _ => exact False.elim hy

/-- For every `q₀ < ΩN 1` and every ask-free `T₀ : Tree (sig 1)`,
`GoodF₀' q₀ (evalM 1 T₀) (one (threshStepTree q₀ T₀))` holds unconditionally. -/
theorem goodF0'_threshStep_of_askFree {q₀ : O} (hq₀ : q₀ < ΩN 1)
    {T₀ : Tree (sig 1)} (hT₀ : AF1 T₀) :
    GoodF₀' q₀ (evalM 1 T₀) (one (threshStepTree q₀ T₀)) := by
  have hR : evalM 1 T₀ < ΩN 2 := evalM_lt_omegaN_succ 1 T₀
  apply GoodF₀'.subset (Y := askFam (threshStepFam q₀ T₀))
  · refine GoodF₀'.ask_join (g := stepG q₀ (evalM 1 T₀)) ?_ (floorJoinPred'_step hq₀ hR)
    intro q'
    dsimp only [stepG]
    split_ifs with hlt
    · exact GoodF₀'.zero q' _
    · apply GoodF₀'.subset (goodF0'_of_askFree1 hT₀ q')
      rintro y ⟨x, hqx, hx⟩
      dsimp only [threshStepFam] at hx
      have hge : q₀ ≤ evalM 0 x := (not_lt.mp hlt).trans hqx
      rw [if_neg (not_lt.mpr hge)] at hx
      exact hx
  · rintro _ rfl
    exact threshStepTree_mem_askFam q₀ T₀

/-- Adapter lifting `ConeDownGoodFFloorInvariance.gBodiesNodesBase` into
`ConeDownSTowerAskObstructions.STestNodesBase`. -/
def gBodiesNodesBase' : STestNodesBase (C (sig 1)) where
  A := gBodies
  Inv := GExt
  op := (algsK 1).b
  inv_op := ConeDownGoodFFloorInvariance.gBodiesNodesBase.inv_op
  union := fun h₁ h₂ => ConeDownSTowerAskObstructions.gBodies_union h₁ h₂
  zero_step := ConeDownGoodFFloorInvariance.gBodiesNodesBase.zero_step
  s_rel := ConeDownGoodFFloorInvariance.gBodiesNodesBase.s_rel
  lim_rel := ConeDownGoodFFloorInvariance.gBodiesNodesBase.lim_rel

/-- **Threshold-Step Leak of `ConeDownSTowerFloorCollapse`'s Repaired `STestAskJoin'`:**
On ANY `STestNodesBase α` (in particular BOTH `gBodies` and `stT m`), `STestAskJoin'` discards the
floor `q₀ < ΩN 1` and forces `S.A.R p (t + ω ^ evalM 1 T₀)` at `p = 0` on `threshStepTree q₀ T₀`
for EVERY `q₀ < ΩN 1` and EVERY ask-free `T₀ : Tree (sig 1)` (hence every `R < ΩN 1`). -/
theorem sTestAskJoin'_threshStep_leak {α : Type} (S : STestNodesBase α)
    (hAsk : STestAskJoin' S.A S.Inv S.op)
    {q₀ : O} (hq₀ : q₀ < ΩN 1) {T₀ : Tree (sig 1)} (hT₀ : AF1 T₀)
    {p t : O} {P : Fam α} (hP : ∀ a, P a → S.Inv a) (d : S.A.R p t P) :
    S.A.R p (t + ω ^ evalM 1 T₀) (pair S.op P (one (threshStepTree q₀ T₀))) :=
  sTest_nodes_goodF0' S hAsk (goodF0'_threshStep_of_askFree hq₀ hT₀) hP d

/-- Concrete `threshA0` contrast:
1. Unconditionally, for EVERY `T₀`, `threshStepTree threshA0 T₀` is capped by
   `psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 < psiN 2 0 (capN 2)`.
2. Yet `STestAskJoin'` on `gBodies` forces `gBodies.R 0 (ω ^ R)` on
   `(algsK 1).b (muK 1) (threshStepTree threshA0 T₀)` for EVERY `R < ΩN 1` (via ask-free `T₀`),
   and `STestAskJoin'` on `stT m` forces `(stT m).R 0 (ω ^ R)` on
   `(innerAlgK 1).i a (weaken (threshStepTree threshA0 T₀))` for EVERY `R < ΩN 1`. -/
theorem sTestAskJoin'_threshA0_contrast_stT (m : ℕ)
    (hAsk : STestAskJoin' (stT m) (fun _ => True) (fun a y => (innerAlgK 1).i a (weaken y)))
    {a : Tree (sig 2)} (ha : (stT m).R 0 0 (one a)) {R : O} (hR : R < ΩN 1) :
    ∃ T₀ : Tree (sig 1), AF1 T₀ ∧ evalM 1 T₀ = R ∧
      psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 ∧
      threshA0 < psiN 2 0 (capN 2) ∧
      (stT m).R 0 (ω ^ R) (one ((innerAlgK 1).i a (weaken (threshStepTree threshA0 T₀)))) := by
  obtain ⟨T₀, hT₀_af, hT₀_eq⟩ := exists_askFree1_evalM_eq R hR
  have hq₀ : threshA0 < ΩN 1 := evalM_lt_omegaN_succ 0 _
  have hleak := sTestAskJoin'_threshStep_leak (stTNodesBase m) hAsk hq₀ hT₀_af
    (fun _ _ => trivial) ha
  rw [zero_add, hT₀_eq] at hleak
  have hcap := strM_mono_threshold_bound T₀
  refine ⟨T₀, hT₀_af, hT₀_eq, hcap.2.2.1, hcap.2.2.2, ?_⟩
  apply (stT m).project hleak
  rintro x _ _ rfl
  exact ⟨_, ⟨a, rfl, threshStepTree threshA0 T₀, rfl, rfl⟩, (stT m).refl x _⟩

/-- Exact same `threshA0` contrast on `gBodies` via `gBodiesNodesBase'`. -/
theorem sTestAskJoin'_threshA0_contrast_gBodies
    (hAsk : STestAskJoin' gBodies GExt (algsK 1).b) {R : O} (hR : R < ΩN 1) :
    ∃ T₀ : Tree (sig 1), AF1 T₀ ∧ evalM 1 T₀ = R ∧
      psiN 2 0 (sVal (threshStepTree threshA0 T₀)) ≤ threshA0 ∧
      threshA0 < psiN 2 0 (capN 2) ∧
      gBodies.R 0 (ω ^ R) (one ((algsK 1).b (muK 1) (threshStepTree threshA0 T₀))) := by
  obtain ⟨T₀, hT₀_af, hT₀_eq⟩ := exists_askFree1_evalM_eq R hR
  have hq₀ : threshA0 < ΩN 1 := evalM_lt_omegaN_succ 0 _
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hleak := sTestAskJoin'_threshStep_leak
    gBodiesNodesBase' hAsk hq₀ hT₀_af hK gBodies_muK_one
  rw [zero_add, hT₀_eq] at hleak
  have hcap := strM_mono_threshold_bound T₀
  refine ⟨T₀, hT₀_af, hT₀_eq, hcap.2.2.1, hcap.2.2.2, ?_⟩
  apply gBodies.project hleak
  rintro x _ _ rfl
  exact ⟨_, ⟨muK 1, rfl, threshStepTree threshA0 T₀, rfl, rfl⟩, gBodies.refl x _⟩

/-- Unconditional lower bound `eps0 ≤ threshA0` (showing `threshA0` lies outside the `< ε₀`
floor-invariance band of `ConeDownSTowerAskObstructions.strAt_eq_sVal_of_lt_eps0`). -/
theorem eps0_le_threshA0 : eps0 ≤ threshA0 := by
  have hstr : StrongExtK 2 0 (by omega) (ΩN 1) .z :=
    multiStrongK_omegaN_all (N := 2) (k := 0) (by omega) .z 0
  have hb : (extBodiesK 2 0 (by omega)).R 0 (bill (ΩN 1) (ΩN 1))
      (pair (readScoped (zeroK 0)) (one (muK 0)) (one .z)) :=
    hstr le_rfl (muK_rank_ext 2 0 (by omega))
  have hg : BaseK 2 0 0 (bill 0 (bill (ΩN 1) (ΩN 1)))
      (pair (fun g b => b g) (one (seedK 0))
        (pair (readScoped (zeroK 0)) (one (muK 0)) (one .z))) :=
    hb.2 le_rfl (seedK_base 2 0)
  have hmem : pair (fun g b => b g) (one (seedK 0))
      (pair (readScoped (zeroK 0)) (one (muK 0)) (one .z)) (zeroK 0 (muK 0) (seedK 0)) :=
    ⟨seedK 0, rfl, readScoped (zeroK 0) (muK 0) .z, ⟨muK 0, rfl, .z, rfl, rfl⟩, rfl⟩
  have horb := orbitK_nodeF hg hmem (x := .z) (zero_le (a := _))
  have hpos : baseN 0 < threshA0 := by
    simpa [baseN, evalM_zero_tree, threshA0] using horb.1
  have hlow : (0 : O) ≤ bill 0 (bill (ΩN 1) (ΩN 1)) := zero_le (a := _)
  have hpsi : psiN 2 0 0 ≤ threshA0 := genPsi_le hpos (horb.2.down hlow)
  exact (eps0_le_of_E (psiN_E 2 0 0)).trans hpsi

/-- **Floor-guarded `< ε₀` join predicate:** restricts the floor `p` to `p < eps0`, the exact
domain of floor-invariance (`multiStrongKF_iff_zero_of_lt_eps0`). -/
def FloorJoinPredEps0 (p : O) (g : O → O) (t : O) : Prop :=
  p < eps0 ∧ FloorJoinPred p g t

theorem floorJoinPredEps0_to_floorJoinPred' {p : O} {g : O → O} {t : O}
    (h : FloorJoinPredEps0 p g t) : FloorJoinPred' p g t :=
  ⟨h.1.trans_le (eps0_le_of_E (omegaN_succ_E 0)), h.2⟩

/-- `FloorJoinPredEps0` blocks the `threshA0` threshold-step leak for every `R`. -/
theorem not_floorJoinPredEps0_threshA0 (R : O) :
    ¬ FloorJoinPredEps0 threshA0 (stepG threshA0 R) R :=
  fun h => eps0_le_threshA0.not_gt h.1

/-- Inductive `< ε₀`-floor-guarded family predicate `GoodF₀Eps0`. -/
inductive GoodF₀Eps0 : O → O → Fam (Tree (sig 1)) → Prop where
  | zero (p : O) (Y : Fam (Tree (sig 1))) : GoodF₀Eps0 p 0 Y
  | weaken {p q i j : O} {Y : Fam (Tree (sig 1))} :
      GoodF₀Eps0 p i Y → p ≤ q → j ≤ i → GoodF₀Eps0 q j Y
  | subset {p i : O} {Y Z : Fam (Tree (sig 1))} :
      GoodF₀Eps0 p i Y → (∀ y, Z y → Y y) → GoodF₀Eps0 p i Z
  | union {p i : O} {Y₁ Y₂ : Fam (Tree (sig 1))} :
      GoodF₀Eps0 p i Y₁ → GoodF₀Eps0 p i Y₂ → GoodF₀Eps0 p i (unionFam Y₁ Y₂)
  | succ {p i : O} {Y : Fam (Tree (sig 1))} :
      GoodF₀Eps0 p i Y → GoodF₀Eps0 p (i + 1) (succFam .s Y)
  | lim {p : O} {f : ℕ → O} {Fs : ℕ → Fam (Tree (sig 1))} :
      (∀ n : ℕ, GoodF₀Eps0 p (f n) (Fs n)) → GoodF₀Eps0 p (⨆ n : ℕ, f (n + 1)) (limFam .lim Fs)
  | ask_join {p t : O} {F : Tree (sig 0) → Fam (Tree (sig 1))} {g : O → O} :
      (∀ q : O, GoodF₀Eps0 q (g q) (branchFam F q)) →
      FloorJoinPredEps0 p g t →
      GoodF₀Eps0 p t (askFam F)

theorem goodF0Eps0_to_goodF0' {p i : O} {Y : Fam (Tree (sig 1))} (h : GoodF₀Eps0 p i Y) :
    GoodF₀' p i Y := by
  induction h with
  | zero p Y => exact GoodF₀'.zero p Y
  | weaken _ hpq hji ih => exact GoodF₀'.weaken ih hpq hji
  | subset _ hsub ih => exact GoodF₀'.subset ih hsub
  | union _ _ ih₁ ih₂ => exact GoodF₀'.union ih₁ ih₂
  | succ _ ih => exact GoodF₀'.succ ih
  | lim _ ih => exact GoodF₀'.lim ih
  | ask_join _ hfj ih => exact GoodF₀'.ask_join ih (floorJoinPredEps0_to_floorJoinPred' hfj)

/-- Floor-guarded `< ε₀` `.ask 0` join hypothesis for `STest`. -/
def STestAskJoinEps0 {α : Type} (A : STest α) (Inv : α → Prop) (op : α → Tree (sig 1) → α) : Prop :=
  ∀ ⦃p t q r : O⦄ ⦃P : Fam α⦄ ⦃F : Tree (sig 0) → Fam (Tree (sig 1))⦄ ⦃g : O → O⦄,
    (∀ a, P a → Inv a) → A.R p t P →
    (∀ q', A.R p (t + ω ^ (g q')) (pair op P (branchFam F q'))) →
    FloorJoinPredEps0 q g r →
    A.R p (t + ω ^ r) (pair op P (askFam F))

/-- Uniform `GoodF₀Eps0`-indexed iteration on any `STestNodesBase` given `STestAskJoinEps0`. -/
theorem sTest_nodes_goodF0Eps0 {α : Type} (S : STestNodesBase α)
    (hAsk : STestAskJoinEps0 S.A S.Inv S.op)
    {q i : O} {Y : Fam (Tree (sig 1))} (hY : GoodF₀Eps0 q i Y) :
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

end ThresholdStepLeakAndRepair

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Verification & Axiom Audit -/

section R1Checks

/-- `R1Calculator` kernel verification for `< ε₀` base ordinals (`by decide`). -/
theorem r1_cone_down_stower_band_elimination_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1Checks

#print axioms omegaN_one_add_evalM_le_sVal
#print axioms succ_zero_mem_aboveS_omegaN_one_add_one
#print axioms exists_askFree1_evalM_eq
#print axioms exists_askFree1_mem_aboveS
#print axioms sNodesB_omegaN_one_add_one_forces_succ_zero
#print axioms sNodesT_omegaN_one_add_one_forces_succ_zero
#print axioms sNodesB_askFree_band_inflation
#print axioms psiN_two_one_zero_le_of_E_gt_omegaN_one
#print axioms omegaN_one_mul_two_lt_psiN_two_one_zero
#print axioms add_one_lt_of_lt_psiN_two_one_zero
#print axioms sLiftG_zero_of_nodes_above_lt_psiN_zero
#print axioms stT_succ_zero_of_nodes_above_lt_psiN_zero
#print axioms sStart_of_nodes_above_lt_psiN_zero
#print axioms sNodesB_limit_above_of
#print axioms sNodesT_limit_above_of
#print axioms sNodesB_above_of_base_and_succ_at
#print axioms sNodesT_above_of_base_and_succ_at
#print axioms level_two_of_base_and_succ_above_lt_psiN_zero
#print axioms level_two_of_base_and_succ_above_omegaN_one_mul_two
#print axioms threshStepTree_mem_askFam
#print axioms threshStepTree_threshA0_eq
#print axioms floorJoinPred'_step
#print axioms goodF0'_of_askFree1
#print axioms goodF0'_threshStep_of_askFree
#print axioms sTestAskJoin'_threshStep_leak
#print axioms sTestAskJoin'_threshA0_contrast_stT
#print axioms sTestAskJoin'_threshA0_contrast_gBodies
#print axioms eps0_le_threshA0
#print axioms floorJoinPredEps0_to_floorJoinPred'
#print axioms not_floorJoinPredEps0_threshA0
#print axioms goodF0Eps0_to_goodF0'
#print axioms sTest_nodes_goodF0Eps0
#print axioms r1_cone_down_stower_band_elimination_check

end LogicUnity.CrossRepo.ConeDownSTowerBandElimination
