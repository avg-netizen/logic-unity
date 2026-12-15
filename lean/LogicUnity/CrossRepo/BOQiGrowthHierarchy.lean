import LogicUnity.CrossRepo.BOQiGrowth

/-! Upgrade the iterated base bound: the iterand can itself be the
literal evaluator of an earlier BO stage. -/
namespace LogicUnity.CrossRepo.BOQiGrowthHierarchy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open RawBLPWellFormed BOGainLimit BOQiGrowth QiEvaluator
open LaverFBridge AppDyadicCritical

theorem bare_total (n m : ℕ) (hm : 0<m) : ∃ y, Computes (Floor.bare n) m y := by
  cases n with
  | zero => exact ⟨_,.zero (by decide) hm⟩
  | succ n => exact computes_of_rank (BOStageMatchedRanks.every_positive_bare_stage_exact n) m hm

noncomputable def ρ (n m : ℕ) : ℕ :=
  if h : 0<m then (bare_total n m h).choose else 0

theorem run_ρ (n : ℕ) {m : ℕ} (hm : 0<m) : Computes (Floor.bare n) m (ρ n m) := by
  simpa only [ρ,dif_pos hm] using (bare_total n m hm).choose_spec

theorem mono_ρ (n : ℕ) : Monotone (ρ n) := by
  intro i j le
  by_cases zero : i=0
  · subst i
    simp [ρ]
  · rcases eq_or_lt_of_le le with rfl|lt
    · exact le_rfl
    · have hi : 0 < i := Nat.pos_of_ne_zero zero
      exact ((run_ρ n hi).input_strictMono (run_ρ n (hi.trans lt))
        (Two.bare_under n).2.1 (Two.bare_under n).2.2 lt).le

theorem ge_base (n m : ℕ) : amplify m≤ρ n m := by
  by_cases hm : 0<m
  · have v := (Two.bare_under n).2.1
    obtain ⟨x,h,le,_⟩ := (run_ρ n hm).prefix_input_down
      v (Two.bare_under n).2.2 v.starts (by decide) hm le_rfl
    have eq := (Computes.zero (show Raw.case base=.zero by decide) hm).functional h
    change m*2^m ≤ ρ n m
    exact eq.symm ▸ le
  · have e : m=0 := by omega
    simp [e,amplify,ρ]

def iter (f : ℕ → ℕ) (k x : ℕ) : ℕ := Nat.rec x (fun _ y => f y) k

theorem iter_succ (f : ℕ → ℕ) (k x : ℕ) : iter f (k+1) x=f (iter f k x) := rfl

theorem iter_shift (f : ℕ → ℕ) (k x : ℕ) : iter f k (f x)=iter f (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ f k (f x),ih,iter_succ f (k+1) x]

theorem iter_arg_mono {f : ℕ → ℕ} (mon : Monotone f) (k : ℕ) : Monotone (iter f k) := by
  induction k with
  | zero => exact fun _ _ le => le
  | succ k ih => exact fun _ _ le => mon (ih le)

theorem iter_count_mono {f : ℕ → ℕ} (wide : ∀ x, x≤f x) (x : ℕ) :
    Monotone (fun k => iter f k x) :=
  monotone_nat_of_le_succ (fun k => wide (iter f k x))

theorem ρ_expansive (n x : ℕ) : x≤ρ n x := (le_amplify x).trans (ge_base n x)

/-- The successor prefix before the final pair of bare(n+1) already
iterates the entire previous stage 2^m times. -/
theorem iterate_previous_le (n : ℕ) {m : ℕ} (hm : 0<m) :
    iter (ρ n) (2^m) m≤ρ (n+1) m := by
  let S := Floor.bare n++[nodeRow 0 (3+2*n)]
  have tag : Raw.case S=.successor := by
    simpa [S,Floor.bare] using (case_node (Named.pairs 3 n) 0 (3+2*n))
  have pre : S <+: Floor.bare (n+1) := by
    rw [Floor.bare,Named.pairs,←List.append_assoc]
    change S <+: Floor.bare n++Named.pair (3+2*n)
    exact (List.prefix_append_right_inj _).mpr (by simp [Named.pair])
  let f i := iter (ρ n) i m
  have f0 : f 0=m := rfl
  have pos (i : ℕ) : 0<f i := hm.trans_le (iter_count_mono (ρ_expansive n) m (Nat.zero_le i))
  have r (i : ℕ) : Computes S.dropLast (f i) (f (i+1)) := by
    simpa only [S,List.dropLast_concat,f,iter_succ] using run_ρ n (pos i)
  have run : Computes S m (f (2^m)) := .succ tag f f0 (fun i _ => r i) rfl
  obtain ⟨y,ys,le,_⟩ := (run_ρ (n+1) hm).prefix_input_down
    (Two.bare_under (n+1)).2.1 (Two.bare_under (n+1)).2.2 pre
      (by simp [S]; have := (Two.bare_under n).2.1.base_len; omega) hm le_rfl
  change f (2^m) ≤ ρ (n+1) m
  exact (run.functional ys).symm ▸ le

/-- Put k=2^m. At equal input, p_BO dominates 2^m-1 iterations of
the full evaluator of bare(k-1) on the compact limit output. -/
theorem bo_iterates_previous_stage {m b z : ℕ} (bo : Computes Named.bo m b)
    (small : Computes gainLimit m z) :
    iter (ρ (2^m-1)) (2^m-1) z≤b := by
  let k := (2:ℕ)^m
  let n := k-1
  have hx : n+1=k := by dsimp [n]; have := Nat.two_pow_pos m; omega
  have compactRun : Computes (compact (n+1)) m z := hx.symm ▸
    (comp_limit_iff compact_limit_tag (expand_gain_limit m)).mp small
  let W := iter (ρ n) n
  have mono : Monotone W := iter_arg_mono (mono_ρ n) _
  have wide (x : ℕ) : x≤W x := iter_count_mono (ρ_expansive n) x (Nat.zero_le _)
  have leaf (x : ℕ) (xp : 0<x) (le : m≤x) :
      ∃ y, Computes (Floor.bare (n+1)) x y ∧ W (x*2^x)≤y := by
    refine ⟨ρ (n+1) x,run_ρ (n+1) xp,?_⟩
    calc
      W (x*2^x) ≤ W (ρ n x) := mono (ge_base n x)
      _ = iter (ρ n) (n+1) x := iter_shift (ρ n) n x
      _ ≤ iter (ρ n) (2^x) x := iter_count_mono (ρ_expansive n) x
        (hx ▸ Nat.pow_le_pow_right (by decide) le)
      _ ≤ ρ (n+1) x := iterate_previous_le n xp
  obtain ⟨out,run,bd⟩ := bare_compact_amplify_at n W mono wide leaf compactRun
  have c : Computes (paired k) m b :=
    (comp_limit_iff Named.named_cases.1 (Named.E_bo m)).mp bo
  have exactRun : Computes (Floor.bare (n+1+1)) m b := hx.symm ▸ paired_to_bare c
  exact run.functional exactRun ▸ bd

theorem iterative_previous_stage_le_F (H : Leveled) {m z : ℕ} (small : Computes gainLimit m z) :
    2^(iter (ρ (2^m-1)) (2^m-1) z) ≤ sig H (uL (m+7)) := by
  obtain ⟨b,bo⟩ := computes_of_rank BOCutSeries.bo_exact_series m small.positive.1
  have valid : Valid Named.bo := valid_iff_syntax.mpr (by decide)
  exact (Nat.pow_le_pow_right (by decide) (bo_iterates_previous_stage bo small)).trans
    (AppDyadicOutputBound.pow_output_le_F H valid bo.positive.1 bo)

/-- Use compact(2) as the gain-two numerical function: the seven
literal M moves to the gain-two block preserve every output. -/
noncomputable def gainTwo (m : ℕ) : ℕ :=
  if h : 0<m then (computes_of_rank (compact_rank 1) m h).choose else 0

theorem run_gainTwo {m : ℕ} (hm : 0<m) : Computes ParamChildBlock.block m (gainTwo m) :=
  gain_two_block_exact.mpr (by
    simpa only [gainTwo,dif_pos hm] using (computes_of_rank (compact_rank 1) m hm).choose_spec)

theorem gainTwo_mono : Monotone gainTwo := by
  intro i j le
  by_cases zero : i=0
  · subst i
    simp [gainTwo]
  · rcases eq_or_lt_of_le le with rfl|lt
    · exact le_rfl
    · have hi : 0 < i := Nat.pos_of_ne_zero zero
      exact ((gain_two_block_exact.mp (run_gainTwo hi)).input_strictMono
        (gain_two_block_exact.mp (run_gainTwo (hi.trans lt)))
        (compact_valid 2) (compact_stable 2) lt).le

private theorem bare_prefix {a b : ℕ} (h : a≤b) : Floor.bare a <+: Floor.bare b := by
  induction h with
  | refl => exact List.prefix_rfl
  | step h ih =>
    exact ih.trans (by simp only [Floor.bare,Named.pairs,←List.append_assoc];exact List.prefix_append ..)

theorem gainTwo_below_ρ {n : ℕ} (hn : 3≤n) (x : ℕ) : gainTwo x≤ρ n x := by
  by_cases xp : 0<x
  · obtain ⟨y,run,amp⟩ := bare_compact_amplifies 1 (gain_two_block_exact.mp (run_gainTwo xp))
    obtain ⟨z,h,bd,_⟩ := (run_ρ n xp).prefix_input_down
      (Two.bare_under n).2.1 (Two.bare_under n).2.2 (bare_prefix hn)
      (Two.bare_under 3).2.1.base_len xp le_rfl
    have e : y=z := run.functional h
    exact (le_amplify _).trans (amp.trans (e.symm ▸ bd))
  · have e : x=0 := by omega
    simp [e,gainTwo]

private theorem iter_compare {f g : ℕ → ℕ} (mono : Monotone f) (le : ∀ x, f x≤g x)
    (n x : ℕ) : iter f n x≤ iter g n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (mono ih).trans (le _)

theorem bo_iterates_gainTwo {m b z : ℕ} (ge : 2≤m) (bo : Computes Named.bo m b)
    (small : Computes gainLimit m z) :
    iter gainTwo (2^m-1) z≤b := by
  have four : 4≤2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ge
  exact (iter_compare gainTwo_mono (gainTwo_below_ρ (by omega)) _ _).trans
    (bo_iterates_previous_stage bo small)

theorem iterated_gainTwo_le_F (H : Leveled) {m z : ℕ} (ge : 2≤m)
    (small : Computes gainLimit m z) :
    2^(iter gainTwo (2^m-1) z) ≤ sig H (uL (m+7)) := by
  have four : 4≤2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ge
  exact (Nat.pow_le_pow_right (by decide)
    (iter_compare gainTwo_mono (gainTwo_below_ρ (by omega)) _ _)).trans
      (iterative_previous_stage_le_F H small)

#print axioms bo_iterates_gainTwo
#print axioms iterated_gainTwo_le_F
#print axioms iterate_previous_le
#print axioms bo_iterates_previous_stage
#print axioms iterative_previous_stage_le_F

end LogicUnity.CrossRepo.BOQiGrowthHierarchy
