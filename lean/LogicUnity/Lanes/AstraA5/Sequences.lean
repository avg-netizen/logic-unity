import LogicUnity.Lanes.AstraA5.Translation

/-! Fundamental sequences at the two nine-row witnesses and their positions
relative to previously ranked rows. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

def repeatedHigh (e n : ℕ) : Forest :=
  Term.rep (fun l => .mark l (pendingBody e)) n .nil

theorem E_omega_squared (m : ℕ) :
    E (openRows [2]) m = some (atUnit .nil .nil (repeatedHigh 1 (2^m))).rows :=
  E_pending_height .nil .nil .nil 1 m

theorem repeated_high_rank (e n : ℕ) (hn : 0 < n) :
    HasRankRaw (atUnit .nil .nil (repeatedHigh (e+1) n)).rows
      (level (ω^((e+1 : ℕ) : O)*(n : O)) 0) := by
  have op : (repeatedHigh (e+1) n).eval.op = stage (ω^((e+1 : ℕ) : O)*(n : O)) := by
    rw [repeatedHigh,Term.rep_mark_op,(pending_data _).1,(pending_data _).2]; rfl
  have lim : IsSuccLimit (ω^((e+1 : ℕ) : O)*(n : O)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.cast_succ k,mul_add_one]
    exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 (by exact_mod_cast Nat.succ_ne_zero e))
  have eps := (stage_limit_least lim 0).1.2 0 (pos_iff_ne_zero.2 lim.ne_bot)
  rw [level_zero] at eps
  change ω^(stage _ 0) = _ at eps
  have h := (atUnit .nil .nil (repeatedHigh (e+1) n)).rank
  rw [atUnit_val,op] at h
  change HasRankRaw _ ((0 : O)+ω^ω^(stage _ 0)) at h
  rwa [zero_add,eps,eps,stage_limit_zero lim] at h

theorem omega_squared_children (m : ℕ) :
    ∃ q, E (openRows [2]) m = some q ∧ HasRankRaw q (level (ω*(2^m : ℕ)) 0) := by
  refine ⟨_,E_omega_squared m,?_⟩
  simpa using repeated_high_rank 0 (2^m) (Nat.two_pow_pos m)

def secondUnits (n : ℕ) : Roots :=
  .node .nil (.node .nil (Term.rep (fun i => .unit i (.mark .nil (bare 2))) n .nil))

theorem E_second_rank (m : ℕ) :
    E secondRows m = some (secondUnits (2^m)).rows ∧
    HasRankRaw (secondUnits (2^m)).rows (ω^ω^(doubleAction^[2^m] 0)) := by
  let l := Term.mark .nil (bare 2)
  have h : Term.Lim (atUnit .nil .nil (.node l .nil)) (fun j => secondUnits (2^j)) :=
    .node (.node (.unitLeaf .nil l))
  refine ⟨(h.raw Cursor.root Placed.root.bound).2 m,?_⟩
  have ranked := (secondUnits (2^m)).rank
  change HasRankRaw _ ((0 : O)+ω^((0 : O)+ω^(Term.rep (fun i => .unit i l) (2^m) .nil).eval.val)) at ranked
  have op : l.eval.op = doubleAction := bare_act 2 (action 0)
  rwa [zero_add,zero_add,Term.rep_unit_val,op] at ranked

theorem large_of_epsilon {z : O} (hz : 0 < z) (he : ω^z = z) :
    1 < z ∧ ω^(2 : O) < z := by
  have h1 : 1 < z := by simpa using ((isNormal_opow one_lt_omega0).strictMono hz).trans_eq he
  have hw : ω < z := by simpa using ((isNormal_opow one_lt_omega0).strictMono h1).trans_eq he
  have two : (2 : O) < ω := by exact_mod_cast natCast_lt_omega0 2
  exact ⟨h1,((isNormal_opow one_lt_omega0).strictMono (two.trans hw)).trans_eq he⟩

/-- Strict inequalities between the intrinsic ranks, including the old Θ endpoint. -/
theorem mixed_order :
    ownerLimit < veblenWith lambdaFamily 1 0 ∧
    veblenWith lambdaFamily 1 0 < veblenWith (diagonal lambdaFamily) 1 0 ∧
    veblenWith (diagonal lambdaFamily) 1 0 < level (ω^(2 : O)) 0 ∧
    level (ω^(2 : O)) 0 < secondOrdinal ∧ secondOrdinal < candidate := by
  let u := veblenWith lambdaFamily 1 0
  let v := veblenWith (diagonal lambdaFamily) 1 0
  let t := level (ω^(2 : O)) 0
  have hω : level ω = lambdaFamily := level_omega
  have hw1 : level (ω+1) = diagonal lambdaFamily := (level_succ ω).trans (congrArg diagonal hω)
  have hu : level ω u = u := by
    rw [hω,← veblenWith_zero lambdaFamily]
    exact veblenWith_veblenWith_of_lt (isNormal_derivFamily _) zero_lt_one 0
  have hv : level (ω+1) v = v := by
    rw [hw1,← veblenWith_zero (diagonal lambdaFamily)]
    exact veblenWith_veblenWith_of_lt (hw1 ▸ (level_properties (ω+1)).1) zero_lt_one 0
  have huPos : 0 < u := veblenWith_pos (hω ▸ (level_properties ω).1) (hω ▸ (level_properties ω).2)
  have hvPos : 0 < v := veblenWith_pos (hw1 ▸ (level_properties (ω+1)).1) (hw1 ▸ (level_properties (ω+1)).2)
  have llim : IsSuccLimit (ω^(2 : O)) := isSuccLimit_opow_left isSuccLimit_omega0 (by norm_num)
  have hsmall : (ω+1)+1 < ω^(2 : O) := by
    rw [add_assoc,show (1 : O)+1 = 2 by norm_num]
    have a := (isNormal_add_right ω).strictMono (show (2 : O) < ω by exact_mod_cast natCast_lt_omega0 2)
    have b := (isNormal_mul_right omega0_pos).strictMono (show (2 : O) < ω by exact_mod_cast natCast_lt_omega0 2)
    rw [show (2 : O) = 1+1 by norm_num,mul_add_one,mul_one] at b
    simpa [show (2 : O) = 1+1 by norm_num,opow_add] using a.trans b
  have ht := (range_level_limit llim).1 (show t ∈ Set.range (level (ω^(2 : O))) from ⟨0,rfl⟩) _ hsmall
  have htPos := (level_properties (ω^(2 : O))).2
  have epsT := level_epsilon ht
  have hnext : limitAction siblingOrdinal = lambdaFamily 1 := by
    simpa only [lambda_zero,zero_add] using limitAction_step 0
  refine ⟨ownerLimit_lt_next.trans (hnext ▸ ?_),?_,?_,?_,second_lt_child⟩
  · exact ((isNormal_derivFamily scale).strictMono (large_of_epsilon huPos (level_epsilon hu)).1).trans_eq
      (by change lambdaFamily u = u; rw [← hω]; exact hu)
  · exact ((isNormal_veblenWith_zero (hω ▸ (level_properties ω).1) (hω ▸ (level_properties ω).2)).strictMono
      (large_of_epsilon hvPos (level_epsilon hv)).1).trans_eq (by change diagonal lambdaFamily v = v; rw [← hw1]; exact hv)
  · rw [level_succ,hw1] at ht
    exact ((isNormal_veblenWith_zero (hw1 ▸ (level_properties (ω+1)).1) (hw1 ▸ (level_properties (ω+1)).2)).strictMono
      (large_of_epsilon htPos epsT).1).trans_eq ht
  · have hp := second_least.1.1
    have eps := level_epsilon (second_least.1.2 0 hp)
    exact ((level_properties (ω^(2 : O))).1.strictMono hp).trans_eq
      (second_least.1.2 _ (large_of_epsilon hp eps).2)

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.omega_squared_children
#print axioms LogicUnity.Lanes.AstraA5.E_second_rank
#print axioms LogicUnity.Lanes.AstraA5.mixed_order
