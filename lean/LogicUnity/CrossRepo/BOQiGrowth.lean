import LogicUnity.CrossRepo.BOStageMatchedRanks
import LogicUnity.CrossRepo.ParamChildBlock
import LogicUnity.CrossRepo.QiEvaluatorFrozenSuffix
import LogicUnity.CrossRepo.QiEvaluatorMarkedProjection
import LogicUnity.CrossRepo.AppDyadicOutputBound

/-! Matching every fundamental ordinal rank does not match Qi growth:
p_BO exponentially dominates its rank-matched compact limit.
Consequently one F entry pays a double exponential in the compact
limit's output, including a concrete gain-two evaluator. -/
namespace LogicUnity.CrossRepo.BOQiGrowth

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open RawBLPWellFormed RawCallOrder RawStableFrontier RawStablePrefixAccess
open RawFrozenSuffixCopy RawAffineTransient BOGainLimit QiEvaluator
open LaverFBridge AppDyadicCritical

def amplify (x : ℕ) : ℕ := x*2^x

theorem amplify_mono : Monotone amplify := by
  intro x y le
  exact Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) le)

theorem le_amplify (x : ℕ) : x≤amplify x :=
  Nat.le_mul_of_pos_right x (Nat.two_pow_pos _)

/-- Iterate the actual base numerical operation, not an ordinal map. -/
def ampIter (n m : ℕ) : ℕ := Nat.rec m (fun _ v => amplify v) n

@[simp] theorem ampIter_zero (m : ℕ) : ampIter 0 m=m := rfl

theorem ampIter_succ (n m : ℕ) : ampIter (n+1) m=amplify (ampIter n m) := rfl

theorem ampIter_shift (n m : ℕ) : ampIter n (amplify m)=ampIter (n+1) m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ampIter_succ n (amplify m),ih,ampIter_succ (n+1) m]

theorem ampIter_arg_mono (n : ℕ) : Monotone (ampIter n) := by
  induction n with
  | zero => exact fun _ _ le => le
  | succ n ih => exact fun _ _ le => amplify_mono (ih le)

theorem ampIter_count_mono (m : ℕ) : Monotone (fun n => ampIter n m) :=
  monotone_nat_of_le_succ (fun n => le_amplify (ampIter n m))

private def firstSucc : Pat := base++[nodeRow 0 3]

private theorem first_run {m : ℕ} (hm : 0<m) :
    Computes firstSucc m (ampIter (2^m) m) := by
  let f : ℕ → ℕ := fun i => ampIter i m
  have pos (i : ℕ) : 0<f i := hm.trans_le (ampIter_count_mono m (Nat.zero_le _))
  have computes (i : ℕ) : Computes firstSucc.dropLast (f i) (f (i+1)) :=
    .zero (by decide) (pos i)
  exact .succ (by decide) f rfl (fun i _ => computes i) rfl

private theorem bare_prefix {k n : ℕ} (h : k≤n) : Floor.bare k <+: Floor.bare n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step h ih =>
    exact ih.trans (by simp only [Floor.bare,Named.pairs,←List.append_assoc];exact List.prefix_append ..)

private theorem first_prefix (n : ℕ) : firstSucc <+: Floor.bare (n+1) :=
  (show firstSucc <+: Floor.bare 1 by decide).trans (bare_prefix (by omega))

private theorem bare_base_amplifies (n r m : ℕ) (hm : 0<m) (fits : r+1≤2^m) :
    ∃ y, Computes (Floor.bare (n+1)) m y ∧ ampIter r (m*2^m)≤y := by
  obtain ⟨y,run⟩ := computes_of_rank (BOStageMatchedRanks.every_positive_bare_stage_exact n) m hm
  obtain ⟨x,small,le,_⟩ := run.prefix_input_down
    (Two.bare_under (n+1)).2.1 (Two.bare_under (n+1)).2.2 (first_prefix n) (by decide) hm le_rfl
  have bound : ampIter r (m*2^m)≤ampIter (2^m) m := by
    change ampIter r (amplify m)≤_
    rw [ampIter_shift]
    exact ampIter_count_mono m fits
  exact ⟨y,run,bound.trans ((small.functional (first_run hm)) ▸ le)⟩

private theorem bare_pair_tag (n : ℕ) : Raw.case (Floor.bare (n+1+1))=.M := by
  let P := Floor.bare (n+1)
  let h := 5+2*n
  let t : Row×ℕ := ([2,h,h+1,h+2],1)
  have eq : Floor.bare (n+1+1)=(P++[nodeRow 0 h])++[t] := by
    rw [Two.bare_step n,List.append_assoc]
    rfl
  have v := (Two.bare_under (n+1+1)).2.1
  rw [eq] at v ⊢
  have below := v.dropLast (by simp; have := (Two.bare_under (n+1)).2.1.base_len; change 2≤P.length at this; omega)
  refine Two.can_move (rowAt_last v) (show 2≤cutLo t from by simp [t,cutLo,fromEnd,h]; omega)
    (by simpa using below) ?_
  intro no
  have mv := (Two.bare_call n).2
  rw [eq,M,no] at mv
  contradiction

private theorem seat_pair (n : ℕ) :
    Raw.case (Two.top (Floor.bare (n+1)) (5+2*n))=.M ∧
    M (Two.top (Floor.bare (n+1)) (5+2*n))=some (Two.home (Floor.bare (n+1)) (5+2*n)) := by
  let P := Floor.bare (n+1)
  let h := 5+2*n
  have ad : P.length+1=h := (Two.bare_call n).1
  have mv := (Two.bare_call n).2
  have v₀ := (Two.bare_under (n+1+1)).2.1
  have s₀ := (Two.bare_under (n+1+1)).2.2
  have v := M_valid v₀ mv
  have s := raw_stable v₀ s₀ (show StepR rawStep _ _ from
    ⟨0,by simpa [rawStep,bare_pair_tag n] using mv⟩)
  have sz : (Two.seat P h).length+1=h+2 := by simp [Two.seat];omega
  have pre : P<+:Two.seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 :=
    ⟨rfl,rfl,rfl⟩
  exact big_copy ad pre sz v s (Or.inl shape)

/-- The nth compact stage compares with the original stage with its
frozen prefix intact, not with its ordinal gain in isolation. -/
theorem bare_compact_amplify_at (n : ℕ) {m z : ℕ} (W : ℕ → ℕ)
    (mono : Monotone W) (wide : ∀ x, x≤W x)
    (leaf : ∀ x>0, m≤x → ∃ y, Computes (Floor.bare (n+1)) x y ∧ W (x*2^x)≤y)
    (run : Computes (compact (n+1)) m z) :
    ∃ y, Computes (Floor.bare (n+1+1)) m y ∧ W z≤y := by
  let P := Floor.bare (n+1)
  let D := BOErasedGain.transplanted P
  have eq : base++D=compact (n+1) := compact_eq (n+1)
  have valid : Valid (base++D) := eq.symm ▸ compact_valid (n+1)
  have st : Stable (base++D) := eq.symm ▸ compact_stable (n+1)
  have acc : Acc (StepR rawStep) (base++D) :=
    (ranked_iff_acc valid).mp ⟨_,eq.symm ▸ compact_rank n⟩
  obtain ⟨y,large,lb⟩ := QiEvaluatorFrozenSuffix.amplify_at m
    (Two.bare_under (n+1)).2.1 (Two.bare_under (n+1)).2.2
    W mono wide leaf acc
      D rfl valid st (BOErasedGain.transplanted_isolated P) m z le_rfl (eq.symm ▸ run)
  have h := (Two.bare_call n).1
  have home := BOErasedGain.home_inflate (Two.bare_under (n+1)).2.1
  change Two.home P (P.length+1)=inflate P D at home
  rw [h] at home
  exact ⟨y,.trans (bare_pair_tag n) (Two.bare_call n).2
    (.trans (seat_pair n).1 (seat_pair n).2 (home.symm ▸ large)),lb⟩

theorem bare_compact_iterates (n r : ℕ) {m z : ℕ} (fits : r+1≤2^m)
    (run : Computes (compact (n+1)) m z) :
    ∃ y, Computes (Floor.bare (n+1+1)) m y ∧ ampIter r z≤y :=
  bare_compact_amplify_at n (ampIter r) (ampIter_arg_mono r)
    (fun x => ampIter_count_mono x (Nat.zero_le r))
    (fun x xp le => bare_base_amplifies n r x xp (fits.trans (Nat.pow_le_pow_right (by decide) le))) run

theorem bare_compact_amplifies (n : ℕ) {m z : ℕ}
    (run : Computes (compact (n+1)) m z) :
    ∃ y, Computes (Floor.bare (n+1+1)) m y ∧ amplify z≤y :=
  bare_compact_iterates n 1 (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1≤m from run.positive.1)) run

theorem compact_limit_tag : Raw.case gainLimit=.limit := by decide

theorem comp_limit_iff {P Q : Pat} {m z : ℕ} (tag : Raw.case P=.limit)
    (call : E P m=some Q) : Computes P m z ↔ Computes Q m z := by
  constructor
  · intro run
    cases run with
    | zero e _ | del e _ | succ e _ _ _ | trans e _ _ => rw [tag] at e; cases e
    | lim _ e sub => exact (Option.some.inj (e.symm.trans call)) ▸ sub
  · exact .lim tag call

theorem paired_to_bare {k m y : ℕ} (run : Computes (paired k) m y) :
    Computes (Floor.bare (k+1)) m y := by
  obtain ⟨v,s,_,eq⟩ := Floor.pair_info k
  exact eq ▸ (QiEvaluatorMarkedProjection.computes_project run ⟨v,paired_stable k,s⟩)

/-- The two limits have matching ordinal ranks, even child by child.
Their actual numeric outputs differ by at least the indicated
number of base-function iterations at every positive input. No hypothesis about Laver F here. -/
theorem bo_iterates_compact {m b z r : ℕ} (bo : Computes Named.bo m b)
    (small : Computes gainLimit m z) (fits : r+1≤2^m) : ampIter r z≤b := by
  let k := (2:ℕ)^m
  have kp : 0<k := Nat.two_pow_pos _
  have kEq : k-1+1=k := by omega
  have c : Computes (compact k) m z :=
    (comp_limit_iff compact_limit_tag (expand_gain_limit m)).mp small
  have pairedRun : Computes (paired k) m b :=
    (comp_limit_iff Named.named_cases.1 (Named.E_bo m)).mp bo
  have large := paired_to_bare pairedRun
  obtain ⟨y,run,bd⟩ := bare_compact_iterates (k-1) r fits (kEq.symm ▸ c)
  have eq : y=b := (kEq ▸ run : Computes (Floor.bare (k+1)) m y).functional large
  exact eq ▸ bd

theorem bo_amplifies_compact {m b z : ℕ} (bo : Computes Named.bo m b)
    (small : Computes gainLimit m z) : amplify z≤b :=
  bo_iterates_compact bo small
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤m from bo.positive.1))

theorem max_iter_compact_le_F (H : Leveled) {m z : ℕ} (small : Computes gainLimit m z) :
    2^(ampIter (2^m-1) z) ≤ sig H (uL (m+7)) := by
  obtain ⟨b,bo⟩ := computes_of_rank BOCutSeries.bo_exact_series m small.positive.1
  have v : Valid Named.bo := valid_iff_syntax.mpr (by decide)
  have bd := AppDyadicOutputBound.pow_output_le_F H v bo.positive.1 bo
  have fits : 2^m-1+1 ≤ 2^m := by have := Nat.two_pow_pos m; omega
  exact (Nat.pow_le_pow_right (by decide) (bo_iterates_compact bo small fits)).trans bd

/-- F's p_BO bound is stronger than merely applying the general
bound to the compact limit on the next larger additive shift. -/
theorem double_exp_compact_le_F (H : Leveled) {m z : ℕ} (small : Computes gainLimit m z) :
    2^(amplify z) ≤ sig H (uL (m+7)) := by
  obtain ⟨b,bo⟩ := computes_of_rank BOCutSeries.bo_exact_series m small.positive.1
  have v : Valid Named.bo := valid_iff_syntax.mpr (by decide)
  have bd := AppDyadicOutputBound.pow_output_le_F H v bo.positive.1 bo
  change 2^b≤sig H (uL (m+7)) at bd
  exact (Nat.pow_le_pow_right (by decide) (bo_amplifies_compact bo small)).trans bd

private theorem comp_M_iff {P Q : Pat} {m z : ℕ} (tag : Raw.case P=.M)
    (call : M P=some Q) : Computes P m z ↔ Computes Q m z := by
  constructor
  · intro run
    cases run with
    | zero e _ | del e _ | succ e _ _ _ | lim e _ _ => rw [tag] at e; cases e
    | trans _ e sub => exact (Option.some.inj (e.symm.trans call)) ▸ sub
  · exact .trans tag call

theorem comp_moves_iff {P Q : Pat} {m z n : ℕ} (go : moves n P=some Q) :
    Computes P m z ↔ Computes Q m z := by
  induction n generalizing P with
  | zero =>
    obtain rfl := Option.some.inj go
    rfl
  | succ n ih =>
    simp only [moves] at go
    split at go
    · next tag =>
      obtain ⟨R,call,tail⟩ := Option.bind_eq_some_iff.mp go
      exact (comp_M_iff tag call).trans (ih tail)
    · contradiction

private theorem compact_prefix {a b : ℕ} (le : a≤b) : compact a <+: compact b := by
  induction le with
  | refl => exact List.prefix_rfl
  | step h ih =>
    exact ih.trans (by simp only [compact,BOGainLimit.pairs,←List.append_assoc];exact List.prefix_append ..)

/-- The seven actual M rewrites exposing the gain-two block preserve
Qi's numeric evaluator, not only its rank. -/
theorem gain_two_block_exact {m z : ℕ} :
    Computes ParamChildBlock.block m z ↔ Computes (compact 2) m z :=
  (comp_moves_iff ParamChildBlock.opening).symm

theorem compact_amplifies_gain_two {m z v : ℕ} (small : Computes gainLimit m z)
    (gain : Computes ParamChildBlock.block m v) : v≤z := by
  have hm := gain.positive.1
  let k := (2:ℕ)^m
  have le : 2≤k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤m by omega)
  have run := (comp_limit_iff compact_limit_tag (expand_gain_limit m)).mp small
  obtain ⟨x,h,b,_⟩ := run.prefix_input_down (compact_valid k) (compact_stable k)
    (compact_prefix le) (compact_valid 2).base_len hm le_rfl
  exact ((gain_two_block_exact.mp gain).functional h).symm ▸ b

/-- For every positive input, the same seven-row p_BO envelope
majorizes an explicit evaluator of the gain-two ordinal. -/
theorem double_exp_gain_two_le_F (H : Leveled) {m v : ℕ}
    (gain : Computes ParamChildBlock.block m v) :
    2^(amplify v) ≤ sig H (uL (m+7)) := by
  obtain ⟨z,small⟩ := computes_of_rank gain_limit_rank m gain.positive.1
  exact (Nat.pow_le_pow_right (by decide) (amplify_mono (compact_amplifies_gain_two small gain))).trans
    (double_exp_compact_le_F H small)

theorem gain_two_block_rank : HasRankRaw ParamChildBlock.block (BOCutSeries.gain 2) := by
  obtain ⟨a,_,rank⟩ := below_moves ParamChildBlock.opening (compact_rank 1)
  exact hasRankRaw_unique (rank_of_moves ParamChildBlock.opening rank) (compact_rank 1) ▸ rank

theorem bo_amplifies_gain_two {m b v : ℕ} (bo : Computes Named.bo m b)
    (gain : Computes ParamChildBlock.block m v) : amplify v≤b := by
  obtain ⟨z,small⟩ := computes_of_rank gain_limit_rank m gain.positive.1
  exact (amplify_mono (compact_amplifies_gain_two small gain)).trans (bo_amplifies_compact bo small)

theorem total_F_envelopes_gain_two (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    {m : ℕ} (hm : 0<m) :
    ∃ b z v, Computes Named.bo m b ∧ Computes gainLimit m z ∧
      Computes ParamChildBlock.block m v ∧ v≤z ∧ amplify z≤b ∧
      2^b≤sig (leveled_of_F h) (uL (m+7)) := by
  obtain ⟨b,bo⟩ := computes_of_rank BOCutSeries.bo_exact_series m hm
  obtain ⟨z,small⟩ := computes_of_rank gain_limit_rank m hm
  obtain ⟨v,gain⟩ := computes_of_rank gain_two_block_rank m hm
  have vBO : Valid Named.bo := valid_iff_syntax.mpr (by decide)
  exact ⟨b,z,v,bo,small,gain,compact_amplifies_gain_two small gain,
    bo_amplifies_compact bo small,AppDyadicOutputBound.pow_output_le_F _ vBO hm bo⟩

#print axioms gain_two_block_rank
#print axioms total_F_envelopes_gain_two
#print axioms gain_two_block_exact
#print axioms double_exp_gain_two_le_F
theorem max_iter_gain_two_le_F (H : Leveled) {m v : ℕ}
    (gain : Computes ParamChildBlock.block m v) :
    2^(ampIter (2^m-1) v) ≤ sig H (uL (m+7)) := by
  obtain ⟨z,small⟩ := computes_of_rank gain_limit_rank m gain.positive.1
  exact (Nat.pow_le_pow_right (by decide)
    (ampIter_arg_mono _ (compact_amplifies_gain_two small gain))).trans
      (max_iter_compact_le_F H small)

#print axioms bo_iterates_compact
#print axioms max_iter_compact_le_F
#print axioms max_iter_gain_two_le_F
#print axioms bare_compact_amplify_at
#print axioms bare_compact_amplifies
#print axioms bo_amplifies_compact
#print axioms double_exp_compact_le_F
end LogicUnity.CrossRepo.BOQiGrowth
