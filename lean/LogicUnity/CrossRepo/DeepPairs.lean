import LogicUnity.CrossRepo.DeepItemsRank
import LogicUnity.CrossRepo.DeepCalibration
import LogicUnity.CrossRepo.LongDepthKicks

/-! The tapes of n pairs, their exact ranks, and `longMinimum 1 ≤ gain 2` (note A-R982).

The tape of n pairs over the four-row stem is the row word of the term in which the
pair is placed n times in succession (`tape_rows`). By the pair rule of
`DeepItemsPair` and the calibration of `DeepCalibration` its rank is `ω^ω^(v n)`, where
`v 0 = 0` and `v (n+1)` is the least ordinal above `v n` fixed by every depth below
`ω^ω^(v n)`. These ranks satisfy the depth kicks of `LongDepthKicks`, so the hypothesis
of that file is discharged. -/
namespace LogicUnity.CrossRepo.DeepPairs

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo BOGainLimit DepthHierarchy DepthLimits DeepStem DeepCalibration
open ParamChildBlockCofinality LongDepthKicks
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

/-- An Items list under the two root nodes. -/
def root (i : DeepItems.Items) : DeepItems.Roots := .node .nil (.node .nil i)

/-- The pair placed n times in succession. -/
def oms : ℕ → DeepItems.Items
  | 0 => .nil
  | n+1 => .om (oms n)

theorem oms_width (n : ℕ) : (oms n).width = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [oms,DeepItems.Term.width,ih]; omega

theorem root_om_rows (i : DeepItems.Items) :
    (root (.om i)).rows = (root i).rows ++
      [([3,4,5+i.width,5+i.width+1],1),([3,4,5+i.width,5+i.width+1,5+i.width+2],2),
        ([5+i.width,5+i.width+1,5+i.width+2,5+i.width+3],1)] := by
  simp [root,DeepItems.Term.rows,DeepItems.Term.word,← DeepItems.Term.word_size,
    LogicUnity.Lanes.AstraA3.Word.join,LogicUnity.Lanes.AstraA3.Word.headed,
    LogicUnity.Lanes.AstraA3.Word.empty,LogicUnity.CrossRepo.ForeignItemAtom.word,
    LogicUnity.Lanes.AstraA3.Tag.row,LogicUnity.Lanes.AstraA3.Tag.down,
    LogicUnity.Lanes.AstraA3.emptyRegs,List.append_assoc,Nat.add_assoc,Nat.add_comm]
  congr 1
  simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and]
  omega

set_option maxRecDepth 4096 in
theorem body_nil : ParamChildBlock.body (.nil : LogicUnity.Lanes.AstraA3.Roots) =
    [([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1)] := by decide

set_option maxRecDepth 4096 in
theorem tape_zero : tape (.nil : LogicUnity.Lanes.AstraA3.Roots) 0 = (root (oms 0)).rows := by
  decide

/-- The tape of n pairs is the row word of the term. -/
theorem tape_rows (n : ℕ) :
    tape (.nil : LogicUnity.Lanes.AstraA3.Roots) n = (root (oms n)).rows := by
  induction n with
  | zero => exact tape_zero
  | succ n ih =>
    have step : tape (.nil : LogicUnity.Lanes.AstraA3.Roots) (n+1) =
        tape (.nil : LogicUnity.Lanes.AstraA3.Roots) n ++
          (ParamChildBlock.body (.nil : LogicUnity.Lanes.AstraA3.Roots)).map
            (mapRow (sh 5
              ((ParamChildBlock.body (.nil : LogicUnity.Lanes.AstraA3.Roots)).length*n))) := by
      simp only [tape,RawTransientClosure.copies,List.append_assoc]
    rw [step,ih,oms,root_om_rows,oms_width,body_nil]
    congr 1
    simp [mapRow,sh]
    omega

/-! ### The values -/

/-- The value of the list of n pairs. -/
noncomputable def v (n : ℕ) : O := (oms n).eval.val

/-- The rank of the tape of n pairs. -/
noncomputable def u (n : ℕ) : O := ω^ω^(v n)

theorem v_zero : v 0 = 0 := rfl

private theorem lim (n : ℕ) : IsSuccLimit ((ω:O)^(ω^(v n))) :=
  isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'

/-- One more pair: the supremum of the depths below the rank reached, at the value reached. -/
theorem v_succ (n : ℕ) : v (n+1) = supE (u n) (action 0) (v n) := by
  change it (deepStem (0+ω^(v n)) Delta 0) (ω^(0:O)) (action 0) (v n) = _
  rw [opow_zero,LogicUnity.Lanes.AstraA3.iter_one,zero_add,
    deepStem_limit_depth (calibrates 0) (lim n)]
  rfl

theorem root_value (i : DeepItems.Items) : (root i).eval.val = ω^ω^(i.eval.val) := by
  change (0:O)+ω^((0:O)+ω^i.eval.val) = _
  rw [zero_add,zero_add]

theorem tape_rank (n : ℕ) : HasRankRaw (tape (.nil : LogicUnity.Lanes.AstraA3.Roots) n) (u n) := by
  rw [tape_rows]
  have h := (root (oms n)).rank
  rwa [root_value] at h

theorem copyRank_eq (n : ℕ) : copyRank (.nil : LogicUnity.Lanes.AstraA3.Roots) n = u n :=
  RawNumericLeaves.value_eq (tape_rank n)

/-- `v (n+1)` is the least ordinal above `v n` fixed by every depth below `u n`. -/
theorem v_least (n : ℕ) :
    IsLeast {z : O | v n<z ∧ ∀ i<u n,D i (scale 0) z = z} (v (n+1)) := by
  rw [v_succ]
  exact supE_least_common (calibrates 0) (lim n) (v n)

theorem v_lt (n : ℕ) : v n<v (n+1) := (v_least n).1.1

theorem u_pos (n : ℕ) : 0<u n := opow_pos _ omega0_pos

theorem v_eps (n : ℕ) : (ω:O)^(v (n+1)) = v (n+1) :=
  ((good_depth 0).cal (calibrates 0)).epsilon _ ((v_least n).1.2 0 (u_pos n))

theorem u_succ (n : ℕ) : u (n+1) = v (n+1) := by
  unfold u
  rw [v_eps,v_eps]

theorem u_lt (n : ℕ) : u n<v (n+1) := by
  have h := ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono (v_lt n)
  have e : ((fun x : O => ω^x) ∘ fun x : O => ω^x) (v (n+1)) = v (n+1) := by
    change ω^ω^(v (n+1)) = v (n+1)
    rw [v_eps,v_eps]
  rw [e] at h
  exact h

/-- The depth kicks hold for the tapes of pairs. -/
theorem kicks : DepthKicks (.nil : LogicUnity.Lanes.AstraA3.Roots) := by
  intro n δ hδ
  rw [copyRank_eq] at hδ ⊢
  refine ⟨n+2,?_⟩
  rw [copyRank_eq,u_succ (n+1)]
  have nf := ((good_depth δ).cal (calibrates 0)).normal
  have fixed : D δ (scale 0) (v (n+2)) = v (n+2) :=
    (v_least (n+1)).1.2 δ (by rw [u_succ]; exact hδ.trans_lt (u_lt n))
  have lt : u n<v (n+2) := (u_lt n).trans (v_lt (n+1))
  exact (nf.strictMono lt).le.trans_eq fixed

/-! ### The comparison -/

/-- `longMinimum 1` is at most the second literal gain. -/
theorem long_le_gain_two : longMinimum 1 ≤ BOCutSeries.gain 2 :=
  LongDepthKicks.long_le_gain_two kicks

/-- A literal descendant of the first positive expansion of the BO pattern has rank
exactly `longMinimum 1`. -/
theorem long_literal :
    ∃ P,E Named.bo 1 = some P ∧
      ∃ Q,RawLiteralReach.Reaches P Q ∧ HasRankRaw Q (longMinimum 1) :=
  LongDepthKicks.long_literal kicks

/-- `longMinimum 1` is strictly below the third literal gain. -/
theorem long_lt_gain_three : longMinimum 1<BOCutSeries.gain 3 :=
  LongDepthKicks.long_lt_gain_three kicks

#print axioms tape_rows
#print axioms tape_rank
#print axioms kicks
#print axioms long_le_gain_two
#print axioms long_literal
#print axioms long_lt_gain_three
end LogicUnity.CrossRepo.DeepPairs
