import LogicUnity.CrossRepo.NestedWeightedOffsets

/-! All source offsets above the first cube, not merely the first
endpoint. The normal-phase argument works at any finite power once
its first protected endpoint is calibrated. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem veblen_stage_eps {f : O→O} (N : IsNormal f)
    (he : ∀ {a : O}, f a=a → (ω : O)^a=a) {u : O} (up : 0 < u) (i : O) :
    (ω : O)^(veblenWith f u i)=veblenWith f u i := by
  apply he
  have F := veblenWith_veblenWith_of_lt N up i
  rwa [veblenWith_zero] at F

private theorem first_weight_model (hR : presents (· ≤ 1) true R)
    (d : ℕ) {f : O→O} (N : IsNormal f)
    (he : ∀ {a : O}, f a=a → (ω : O)^a=a)
    {u : O} (up : 0 < u)
    (base : ∀ {a : O}, (ω : O)^a=a → u < a →
      (R 1 a (nestedWeightTop d 1 u a) ↔ a∈Set.range (veblenWith f u))) :
    CofinalEndpoint R (nestedWeightTop d 1 u) (veblenWith f u) u :=
  ⟨isNormal_veblenWith N _,veblen_stage_eps N he up,
    fun ea _ => nestedWeightTop_lower ea d le_rfl u,base,
    fun ea ua ra => nested_weight_succ_iff hR d le_rfl (Or.inr up) ea ua ra⟩

/-- Propagate the exact first protected endpoint to every positive
ordinal source offset, including the first full square-length phase. -/
theorem first_weight_phase_iff (hR : presents (· ≤ 1) true R)
    (d : ℕ) {f : O→O} (N : IsNormal f)
    (he : ∀ {a : O}, f a=a → (ω : O)^a=a)
    (base : ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (nestedWeightTop d 1 1 a) ↔ a∈Set.range (veblenWith f 1))) :
    ∀ u : O, 0 < u → ∀ a : O, (ω : O)^a=a → u ≤ a →
      (R 1 a (nestedWeightTop d 1 u a) ↔ a∈Set.range (veblenWith f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro up a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · exact (lt_irrefl _ up).elim
    · by_cases z : q=0
      · subst q
        simpa [Order.succ_eq_add_one] using base ea
      · have qa := (Order.lt_succ q).trans_le ua
        have M := first_weight_model hR d N he (pos_of_ne_zero z)
          (fun {b} eb qb => ih q (Order.lt_succ q) (pos_of_ne_zero z) b eb qb.le)
        have H := M.whole_source hR ea qa
        have E : nestedWeightTop d 1 q a+a=nestedWeightTop d 1 (Order.succ q) a := by
          simp only [nestedWeightTop,Order.succ_eq_add_one,mul_add,mul_one,add_assoc]
        rw [E] at H
        rwa [Order.succ_eq_add_one,veblenWith_add_one N,mem_range_deriv (isNormal_veblenWith N _)]
    · have G : IsNormal (fun t=>nestedWeightTop d 1 t a) := by
        simpa only [Function.comp_def,nestedWeightTop,Nat.cast_one] using
          (isNormal_add_right (nestedPower a d*(1:O))).comp (isNormal_mul_right (epsilon_pos ea))
      rw [mem_range_veblenWith N lim.ne_bot]
      constructor
      · intro reach j ju
        have jsu := lim.isSuccPrelimit.succ_lt ju
        have monotonic := G.monotone jsu.le
        have reach' := rowOne_between hR le_rfl
          (nestedWeightTop_lower ea d le_rfl (Order.succ j)) monotonic reach
        have sp := (zero_le : (0:O)≤j).trans_lt (Order.lt_succ j)
        have rr := (ih (Order.succ j) jsu sp a ea (jsu.le.trans ua)).mp reach'
        exact (mem_range_veblenWith N sp.ne').mp rr j (Order.lt_succ j)
      · intro fixed
        have limN : IsSuccLimit (nestedWeightTop d 1 u a) := G.map_isSuccLimit lim
        have strict : a < nestedWeightTop d 1 u a :=
          (epsilon_lt_nestedPower ea d).trans_le (by simp [nestedWeightTop])
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>limN.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bu
        obtain ⟨q,qu,bq⟩ := (G.lt_iff_exists_lt lim).mp bu
        let t := max 1 q
        have tu : t < u := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qu
        have tp : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
        have rng : a∈Set.range (veblenWith f t) :=
          (mem_range_veblenWith N tp.ne').mpr (fun j jt=>fixed j (jt.trans tu))
        have h := (ih t tu tp a ea (tu.le.trans ua)).mpr rng
        exact rowOne_between hR le_rfl ab (bq.le.trans (G.monotone (le_max_right _ _))) h

noncomputable def cubeBase : O→O := Sd 1 (scale 0)

private theorem cubeBase_normal : IsNormal cubeBase := by
  rw [cubeBase,Sd_one]
  exact jcal_normal (calibrates 0)

private theorem cubeBase_eps {a : O} (fixed : cubeBase a=a) : (ω : O)^a=a := by
  have cal := cal_level 1 1
  exact cal.epsilon a fixed

private theorem power_one_cube (a : O) : nestedPower a 1=a*a*a := by
  change a^((3:ℕ):O)=a*a*a
  rw [opow_natCast,pow_succ,pow_two]

private theorem cube_phase_base (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω : O)^a=a) :
    R 1 a (nestedWeightTop 1 1 1 a) ↔ a∈Set.range (veblenWith cubeBase 1) := by
  rw [veblenWith_one cubeBase_normal,mem_range_deriv cubeBase_normal]
  have ep := (presented_epsilon_power_row_iff hR ea 1 (c:=nestedPower a 1+a)).mpr ⟨le_self_add,le_rfl⟩
  have E : nestedWeightTop 1 1 1 a=nestedPower a 1+a := by simp [nestedWeightTop]
  rw [E]
  exact ⟨fun h=>(original_cube_reach_iff hR ea).mp
      (power_one_cube a ▸ rowOne_between hR le_rfl (epsilon_lt_nestedPower ea 1).le le_self_add h),
    fun h=>rowOne_transitive hR le_rfl
      ((power_one_cube a).symm ▸ (original_cube_reach_iff hR ea).mpr h) ep⟩

theorem original_cube_source_phase (hR : presents (· ≤ 1) true R) {a u : O}
    (ea : (ω : O)^a=a) (up : 0 < u) (ua : u ≤ a) :
    R 1 a (a*a*a+a*u) ↔ a∈Set.range (veblenWith cubeBase u) := by
  simpa only [nestedWeightTop,Nat.cast_one,mul_one,power_one_cube] using
    first_weight_phase_iff hR 1 cubeBase_normal cubeBase_eps (cube_phase_base hR) u up a ea ua

theorem original_cube_source_tail (hR : presents (· ≤ 1) true R) {u i r : O}
    (up : 0 < u) (ua : u < veblenWith cubeBase u i) (ra : r < veblenWith cubeBase u i) :
    let a := veblenWith cubeBase u i
    R 1 a (a*a*a+a*u+r) ↔ (ω : O)^r ∣ i ∧ (0 < r → (0:O) < i) := by
  have M := first_weight_model hR 1 cubeBase_normal cubeBase_eps up (by
    intro a ea ua
    simpa only [nestedWeightTop,Nat.cast_one,mul_one,power_one_cube] using
      original_cube_source_phase hR ea up ua.le)
  simpa only [nestedWeightTop,Nat.cast_one,mul_one,power_one_cube] using M.short_tail hR r i ua ra

private theorem cube_offset_gamma {a : O} (g : veblen a 0=a) : (ω : O)^a=a := by
  have ap : 0 < a := veblen_pos.trans_eq g
  rw [←veblen_zero_apply]
  simpa only [g] using veblen_veblen_of_lt ap (0:O)

noncomputable def twoPartnerOffsetRank (x : ℕ) : O→O :=
  veblenWith cubeBase (1+(x:O))

private theorem twoPartnerOffset_top_iff (hR : presents (· ≤ 1) true R) (x : ℕ)
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (nestedTop a (nestedPower a 1) 0 x) ↔ a∈Set.range (twoPartnerOffsetRank x) := by
  have eq : (1:O)+(x:O)=((1+x:ℕ):O) := by exact_mod_cast (rfl : 1+x=1+x)
  have ux : (1:O)+(x:O)<a := eq.symm ▸
    (natCast_lt_omega0 (1+x)).trans (omega_lt_of_epsilon ea)
  simpa only [twoPartnerOffsetRank,nestedTop,power_one_cube] using
    original_cube_source_phase hR ea (zero_lt_one.trans_le le_self_add) ux.le

/-- Exact full finite-offset source range above one leading cube. -/
theorem original_two_partner_offsets_iff (hR : presents (· ≤ 1) true R) (x : ℕ) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 1 0 x a b) ↔ a∈Set.range (twoPartnerOffsetRank x) := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h)]
  constructor
  · rintro ⟨g,h⟩
    exact (twoPartnerOffset_top_iff hR x (cube_offset_gamma g)).mp h
  · rintro ⟨j,rfl⟩
    let a := twoPartnerOffsetRank x j
    have ep : (ω : O)^a=a := veblen_stage_eps cubeBase_normal cubeBase_eps
      (show 0 < (1:O)+(x:O) from zero_lt_one.trans_le le_self_add) j
    have top := (twoPartnerOffset_top_iff hR x ep).mpr (show a∈Set.range (twoPartnerOffsetRank x) from ⟨j,rfl⟩)
    have a2 : nestedPower a 0=a*a := by
      change a ^ ((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    have below : a*a ≤ nestedTop a (nestedPower a 1) 0 x := by
      rw [←a2]
      change nestedPower a 0 ≤ nestedPower a 1+a*(1+(x:O))
      exact le_self_add.trans ((epsilon_nestedPower_separated ep (show 0<1 by decide)).le.trans le_self_add)
    have rs := rowOne_between hR le_rfl (square_lt ep).le below top
    exact ⟨mem_range_gamma.mp ((rowOne_square_iff_gamma hR ep).mp rs),top⟩

/-- One leading cube, any number of ordinary raw offsets, and both
coordinatewise least partners in the exact original presentation. -/
theorem original_two_partner_offsets_bridge (hR : presents (· ≤ 1) true R) (x : ℕ) :
    let a := twoPartnerOffsetRank x 0
    HasRankRaw (gadgetLevelRows 1 1 x) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 1 0 x a b} a ∧
      IsLeast {b : Fin 2→O | SignedNestedGadgetAt (R 1) 1 0 x a b}
        (fun i => nestedPower a i) := by
  let a := twoPartnerOffsetRank x 0
  have raw : HasRankRaw (gadgetLevelRows 1 1 x) a := raw_gadget_level 1 1 x
  obtain ⟨b,sign⟩ := (original_two_partner_offsets_iff hR x).mpr
    (show a∈Set.range (twoPartnerOffsetRank x) from ⟨0,rfl⟩)
  have canon := (presented_nested_signed_minimizer hR (by decide) (fun _ h=>h) sign.toNestedGadgetAt).1
  refine ⟨raw,⟨⟨_,sign⟩,?_⟩,⟨canon,?_⟩⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (original_two_partner_offsets_iff hR x).mp hz
    exact (isNormal_veblenWith cubeBase_normal _).monotone zero_le
  · intro z hz i
    exact (presented_nested_normalization hR (by decide) hz.toNestedGadgetAt).2.1 i

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.first_weight_phase_iff
#print axioms LogicUnity.CrossRepo.original_cube_source_phase
#print axioms LogicUnity.CrossRepo.original_cube_source_tail

#print axioms LogicUnity.CrossRepo.original_two_partner_offsets_bridge
