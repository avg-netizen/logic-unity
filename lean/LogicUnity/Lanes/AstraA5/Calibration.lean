import LogicUnity.Lanes.AstraA5.Levels

/-! Calibrate the transfinite iteration of a single pending marker. The action at a
limit is the next point in the common fixed-point class. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open scoped Classical

noncomputable def stage (a : O) : Op := it (B 1) a (action 0)

theorem stage_exp (a : O) : Exp (stage a) :=
  it_exp (raises_B 1) (calibrates 0).expansive a

theorem stage_normal (s : O) : IsNormal (fun a => stage a s) :=
  iter_normal (raises_B 1) (calibrates 0).expansive s

theorem stage_zero : stage 0 = action 0 := iter_zero .. 
theorem stage_succ (a : O) : stage (a+1) = push (stage a) := iter_succ ..
theorem stage_limit {l : O} (hl : IsSuccLimit l) (s : O) :
    stage l s = ⨆ j : Set.Iio l, stage j.1 s := iter_limit _ _ hl s

noncomputable def working (a : O) : Op :=
  if IsSuccLimit a then Delta (stage a) else stage a

theorem working_limit {l : O} (hl : IsSuccLimit l) : working l = Delta (stage l) := if_pos hl
theorem working_other {a : O} (ha : ¬ IsSuccLimit a) : working a = stage a := if_neg ha

theorem not_limit_succ (a : O) : ¬ IsSuccLimit (a+1) :=
  fun h => (lt_irrefl _) (h.add_one_lt (lt_add_one a))

theorem stage_push (a : O) : stage (a+1) = push (working a) := by
  rw [stage_succ]
  by_cases h : IsSuccLimit a
  · rw [working_limit h,push_delta (stage_exp a)]
  · rw [working_other h]

theorem stage_le_working (a s : O) : stage a s ≤ working a s := by
  by_cases h : IsSuccLimit a
  · rw [working_limit h]
    change stage a s ≤ Hier (stage a) (ω^s) s
    have H := Hier_idx_mono (stage_exp a) s (zero_le : 0 ≤ ω^s)
    rwa [Hier_zero] at H
  · rw [working_other h]

/-- At successors the pending operator calibrates the diagonal directly. At limit
indices its values run through the common fixed points, and one ordinary marker
gives the calibration used by the next pending marker. -/
theorem transfinite_calibration (a : O) :
    Calibrates (level a) (working a) ∧ (IsSuccLimit a → NextRange (level a) (stage a)) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    have h : ¬ IsSuccLimit (0 : O) := fun h => h.ne_bot rfl
    rw [working_other h,stage_zero,level_zero]
    exact ⟨calibrates 0,fun hl => (h hl).elim⟩
  | add_one a ih =>
    rw [working_other (not_limit_succ a),stage_push,level_succ]
    exact ⟨push_calibrates ih.1,fun hl => (not_limit_succ a hl).elim⟩
  | limit l hl ih =>
    have next : NextRange (level l) (stage l) := by
      intro s
      refine ⟨⟨stage_exp l s,(range_level_limit hl).2 ?_⟩,?_⟩
      · intro j hj
        have hn := (level_properties j).1
        haveI : Nonempty (Set.Iio l) := ⟨⟨j,hj⟩⟩
        apply le_antisymm _ hn.strictMono.le_apply
        rw [stage_limit hl,hn.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro i
        let k := max i.1 j
        have hk : k < l := max_lt i.2 hj
        have hnext := (push_value (ih k hk).1 s).1.2 0 (opow_pos _ omega0_pos)
        rw [veblenWith_zero,← stage_push] at hnext
        have hfix := fixed_down hnext j (le_max_right _ _)
        have hle := (stage_normal s).monotone
          ((le_max_left i.1 j).trans (lt_add_one k).le)
        exact (hn.monotone hle).trans (hfix.le.trans
          (Ordinal.le_iSup (fun i : Set.Iio l => stage i.1 s) ⟨k+1,hl.add_one_lt hk⟩))
      · rintro z ⟨hz,hz'⟩
        have fix := (range_level_limit hl).1 hz'
        rw [stage_limit hl]
        apply Ordinal.iSup_le
        intro i
        have c := (ih i.1 i.2).1
        have le := Hier_idx_mono c.expansive s (zero_le : (0 : O) ≤ 1)
        rw [Hier_zero] at le
        exact (stage_le_working _ _).trans (le.trans ((c.nextFixed s).2 ⟨hz,fix _ i.2⟩))
    refine ⟨?_,fun _ => next⟩
    rw [working_limit hl]
    exact calibrate_next (level_properties l).1 (level_properties l).2
      (fun _ => level_epsilon) next

theorem stage_limit_least {l : O} (hl : IsSuccLimit l) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < l, level j z = z} (stage l s) := by
  have h := (transfinite_calibration l).2 hl s
  exact ⟨⟨h.1.1,(range_level_limit hl).1 h.1.2⟩,
    fun z hz => h.2 ⟨hz.1,(range_level_limit hl).2 hz.2⟩⟩

theorem stage_limit_zero {l : O} (hl : IsSuccLimit l) : stage l 0 = level l 0 := by
  apply ((transfinite_calibration l).2 hl 0).unique
  refine ⟨⟨(level_properties l).2,⟨0,rfl⟩⟩,?_⟩
  rintro z ⟨_,⟨b,rfl⟩⟩
  exact (level_properties l).1.monotone zero_le

theorem level_omega : level ω = lambdaFamily := by
  funext s
  rw [level_limit isSuccLimit_omega0]
  apply congrFun _ s
  rw [derivFamily_eq_enumOrd (fun j : Set.Iio ω => (level_properties j.1).1),
    lambdaFamily,derivFamily_eq_enumOrd (fun n => (calibrates n).normal)]
  congr 1
  ext z
  simp only [Set.mem_iInter,Function.mem_fixedPoints_iff]
  constructor
  · intro h n
    simpa only [level_nat] using h ⟨n,natCast_lt_omega0 n⟩
  · intro h j
    obtain ⟨n,e⟩ := lt_omega0.1 j.2
    simpa only [e,level_nat] using h n

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.transfinite_calibration
#print axioms LogicUnity.Lanes.AstraA5.stage_limit_least
#print axioms LogicUnity.Lanes.AstraA5.level_omega
