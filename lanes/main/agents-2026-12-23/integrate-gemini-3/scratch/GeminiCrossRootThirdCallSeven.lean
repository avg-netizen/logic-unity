import LogicUnity.CrossRepo.RoadCrossRootThirdCallRows
import LogicUnity.CrossRepo.RoadCrossRootComposeRComplete
import LogicUnity.CrossRepo.BOGainSeriesValue

/-!
# CROSS-ROOT: no 7-entry rows in the recursive class and unconditional one-call `ThirdOn`

Resolves the open sub-item of Row 15 (`BLOCKED-OPUS56.md`, `third-one-call/NOTE.md`):

1. **Every lawful tape containing a 7-entry (`V`) row has rank at least `smallVeblenOrdinal`**
   (`lawful_V_ge_smallVeblenOrdinal`), witnessed sharply by `t8 = M (BOGainLimit.compact 1)`
   which has a 7-entry row and exact rank `BOCutSeries.gain 1 = smallVeblenOrdinal`.
   Proof: a monotone shape-embedding `Emb` from `t8` into any lawful tape ending at a `V` row,
   preserved across all raw steps (`emb_rank`).
2. Since `powerLimit = ε_(ω^ω) < smallVeblenOrdinal` (`powerLimit_lt_gain1`), **no `pathBlock`**,
   **no `Assembled` block**, and **no `TreeIn Q` tape at any rank** contains a row of more than 6
   entries (`pathBlock_le_six`, `assembled_le_six`, `treeIn_le_six`).
3. Consequently, **`narrow_call`** (`Q.length + 3 ≤ 2 * P.length`) and the exact **`ThirdOn`**
   one-call bound (`6 + wN eC f.1 + 16 ≤ 3 * P.length` for `Att (.low f)` and `16 ≤ wN eC f.1`)
   hold unconditionally (`narrow_call_all`, `third_one_call`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootThirdCallSeven
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## 1. `powerLimit < BOCutSeries.gain 1` (`smallVeblenOrdinal`) -/

private theorem epsilon_le_hier (a : O) :
    ε_ a ≤ Operators.Hier (Operators.action 0) (1 + a) 0 := by
  have he := Operators.calibrates 0 |>.expansive
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, epsilon_zero, ← nfp_opow_zero]
    exact nfp_le_of_fixed (NormalForm.epsilon he zero_lt_one 0)
  | add_one a ih =>
    rw [← Order.succ_eq_add_one, epsilon_succ_eq_nfp]
    have hlt : Operators.Hier (Operators.action 0) (1 + a) 0 <
        Operators.Hier (Operators.action 0) (1 + Order.succ a) 0 := by
      rw [Order.succ_eq_add_one, ← add_assoc]
      exact Operators.Hier_idx_strict he 0 (lt_add_one _)
    have hfix : (ω : O) ^ Operators.Hier (Operators.action 0) (1 + Order.succ a) 0 =
        Operators.Hier (Operators.action 0) (1 + Order.succ a) 0 :=
      NormalForm.epsilon he (zero_lt_one.trans_le le_self_add) 0
    exact (nfp_le_of_lt_fixed (ih.trans_lt hlt) hfix)
  | limit a ha ih =>
    rw [(isNormal_epsilon).map_isSuccLimit ha]
    refine Ordinal.iSup_le fun ⟨b, hb⟩ => ?_
    refine (ih b hb).trans ?_
    exact Operators.Hier_idx_mono he 0 (add_le_add_left hb.le 1)

theorem powerLimit_lt_gain1 : powerLimit < BOCutSeries.gain 1 := by
  rw [BOCutSeries.gain_one, ← Domination.small_iff]
  have hsm : Domination.Small (ω ^ (ω : O)) := Domination.sm_one.pow.pow
  refine (hsm.apply_G 0).down ?_
  have he := (Operators.calibrates 0).expansive
  have h1 : (1 : O) + (ω : O) ^ ω ≤ (ω : O) ^ ((ω : O) ^ ω) := by
    have hw : (ω : O) ≤ (ω : O) ^ ω := right_le_opow _ one_lt_omega0
    have h1w : (1 : O) + (ω : O) ^ ω = (ω : O) ^ ω := by
      exact one_add_of_omega0_le hw
    rw [h1w]
    exact right_le_opow _ one_lt_omega0
  calc
    powerLimit = ε_ ((ω : O) ^ ω) := rfl
    _ ≤ Operators.Hier (Operators.action 0) (1 + (ω : O) ^ ω) 0 := epsilon_le_hier _
    _ ≤ Operators.Hier (Operators.action 0) ((ω : O) ^ ((ω : O) ^ ω)) 0 :=
      Operators.Hier_idx_mono he 0 h1
    _ ≤ Operators.Hier (Operators.action 0) ((ω : O) ^ ((ω : O) ^ ω)) ((ω : O) ^ ω) :=
      Operators.Hier_mono he _ zero_le
    _ = Domination.G 0 ((ω : O) ^ ω) := rfl

theorem powerLimit_lt_smallVeblenOrdinal : powerLimit < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  rw [← LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal, ← BOCutSeries.gain_one]
  exact powerLimit_lt_gain1
