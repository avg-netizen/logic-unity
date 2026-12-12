import LogicUnity.CrossRepo.CofinalEndpoint

/-! From finite square coefficients to all ordinal coefficients at most
the source. The limit coefficient enters an enumeration range; the
successor coefficient instead enters its fixed points. The exact
buffered endpoint bridges both cases without suppressing a growth
marker. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def ordinalScale (c : O) : O→O := Lv diagonal (scale 0) c

private theorem ordinalScale_normal (c : O) : IsNormal (ordinalScale c) :=
  (calibrationG good_base (calibrates 0) c).1.normal

private theorem ordinalScale_pos (c : O) : 0 < ordinalScale c 0 :=
  (calibrationG good_base (calibrates 0) c).1.positive

private theorem ordinalScale_nat (n : ℕ) : ordinalScale n = scale n := by
  rw [ordinalScale,Lv_nat]
  exact Sd_zero_iter n

private theorem ordinalScale_next (c : O) :
    ordinalScale (c+1)=diagonal (ordinalScale c) := Lv_succ diagonal (scale 0) c

private theorem ordinalScale_range_limit {c a : O} (lim : IsSuccLimit c) :
    a∈Set.range (ordinalScale c) ↔ ∀ j < c, ordinalScale j a=a :=
  range_Lv_limit good_base (calibrates 0) lim

noncomputable def squarePhaseShift (c : O) : O := if IsSuccLimit c then 0 else 1

noncomputable def ordinalSquareStage (c u : O) : O→O :=
  veblenWith (ordinalScale c) (squarePhaseShift c+u)

private theorem ordinalSquareStage_normal (c u : O) : IsNormal (ordinalSquareStage c u) :=
  isNormal_veblenWith (ordinalScale_normal c) _

private theorem ordinalSquareStage_eps {c : O} (cp : 0 < c) (u i : O) :
    (ω : O)^(ordinalSquareStage c u i)=ordinalSquareStage c u i := by
  let v := squarePhaseShift c+u
  by_cases vz : v=0
  · have lim : IsSuccLimit c := by
      by_contra h
      have eq : v=1+u := by simp [v,squarePhaseShift,h]
      have le : (1:O)≤v := eq.symm ▸ le_self_add
      rw [vz] at le
      exact zero_lt_one.not_ge le
    have H : ordinalSquareStage c u i = ordinalScale c i := by
      change veblenWith (ordinalScale c) v i = _
      rw [vz,veblenWith_zero]
    rw [H]
    have eps := (ordinalScale_range_limit lim).mp ⟨i,rfl⟩ 0 cp
    rw [ordinalScale,Lv_zero] at eps
    exact eps
  · have f := veblenWith_veblenWith_of_lt (ordinalScale_normal c) (pos_of_ne_zero vz) i
    change veblenWith (ordinalScale c) 0 (ordinalSquareStage c u i)=_ at f
    rw [veblenWith_zero] at f
    exact (Lv_epsilon good_base (calibrates 0) f)

private theorem phase_zero {c a : O} :
    a∈Set.range (ordinalSquareStage c 0) ↔
      (if IsSuccLimit c then a∈Set.range (ordinalScale c) else ordinalScale c a=a) := by
  by_cases hc : IsSuccLimit c
  · simp [ordinalSquareStage,squarePhaseShift,hc,veblenWith_zero]
  · simp [ordinalSquareStage,squarePhaseShift,hc,veblenWith_one (ordinalScale_normal c),
      mem_range_deriv (ordinalScale_normal c)]

private theorem phase_succ (c u : O) :
    ordinalSquareStage c (u+1)=deriv (ordinalSquareStage c u) := by
  simp only [ordinalSquareStage,←add_assoc,veblenWith_add_one (ordinalScale_normal c)]

private theorem phase_at_limit {c u : O} (lim : IsSuccLimit u) :
    squarePhaseShift c+u=u := by
  by_cases hc : IsSuccLimit c
  · simp [squarePhaseShift,hc]
  · simp [squarePhaseShift,hc,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]

private theorem phase_shift_le_succ (c u : O) : squarePhaseShift c+u ≤ Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases lc : IsSuccLimit c
  · simp [squarePhaseShift,lc,le_self_add]
  · by_cases uo : ω ≤ u
    · simp [squarePhaseShift,lc,one_add_of_omega0_le uo,le_self_add]
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge uo)
      rw [squarePhaseShift,if_neg lc]
      exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem buffered_end_next {a c u : O} (ea : (ω : O)^a=a) (ca : c < a) :
    squareBufferedTail c u a a = squareBufferedTop c (u+1) a := by
  have sN : u+1 ≠ 0 := (zero_lt_one.trans_le (le_add_self : (1:O)≤u+1)).ne'
  have less : squareCoeffBuffer c u < a := by
    by_cases h : u=0
    · simpa [squareCoeffBuffer,h] using (scaleTail_le c).trans_lt ca
    · simp [squareCoeffBuffer,h,epsilon_pos ea]
  have drop : squareCoeffBuffer c u+a=a := by
    rw [← ea]
    exact add_omega0_opow (ea.symm ▸ less)
  simp only [squareBufferedTail,squareBufferedTop,squareCoeffTop,
    show squareCoeffBuffer c (u+1)=0 by simp [squareCoeffBuffer,sN],add_zero,mul_add,mul_one]
  rw [add_assoc,drop, add_assoc]

private theorem buffered_model (hR : presents (· ≤ 1) true R) {c u : O} (hc : 1 < c)
    (base : ∀ {a : O}, (ω : O)^a=a → c < a → u < a →
      (R 1 a (squareBufferedTop c u a) ↔ a∈Set.range (ordinalSquareStage c u))) :
    CofinalEndpoint R (squareBufferedTop c u) (ordinalSquareStage c u) (max c u) := by
  refine ⟨ordinalSquareStage_normal c u,ordinalSquareStage_eps (zero_lt_one.trans hc) u,?_,?_,?_⟩
  · intro a ea _
    have Q : a ≤ a*a*c := (square_lt ea).le.trans
      ((le_self_add : a*a ≤ a*a+a).trans (shifted_square_low ea hc))
    exact Q.trans (le_self_add.trans le_self_add)
  · intro a ea h
    exact base ea ((le_max_left c u).trans_lt h) ((le_max_right c u).trans_lt h)
  · intro a r ea h ra
    have iff' := buffered_succ_iff hR ea hc ((le_max_left c u).trans_lt h) ((le_max_right c u).trans_lt h) ra
    simpa only [squareBufferedTail,max_lt_iff, and_assoc] using iff'

/-- The whole source-offset phase above a transfinite square coefficient,
assuming only the exact lower boundary. -/
theorem ordinal_square_phase_iff (hR : presents (· ≤ 1) true R) {c : O} (hc : 1 < c)
    (base : ∀ {a : O}, (ω : O)^a=a → c < a →
      (R 1 a (a*a*c) ↔
        if IsSuccLimit c then a∈Set.range (ordinalScale c) else ordinalScale c a=a)) :
    ∀ u a : O, (ω : O)^a=a → c < a → u ≤ a →
      (R 1 a (squareCoeffTop c u a) ↔ a∈Set.range (ordinalSquareStage c u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ca ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · simpa only [squareCoeffTop,mul_zero,add_zero,phase_zero] using base ea ca
    · have qa := (Order.lt_succ q).trans_le ua
      have model := buffered_model hR (u:=q) hc
        (fun {d} de cd qd => (buffered_base_iff hR (u:=q) de hc cd).trans
          (ih q (Order.lt_succ q) d de cd qd.le))
      have H := model.whole_source hR ea (max_lt ca qa)
      change (R 1 a (squareBufferedTail c q a a) ↔ ordinalSquareStage c q a=a) at H
      rw [buffered_end_next ea ca,buffered_base_iff hR ea hc ca] at H
      rwa [Order.succ_eq_add_one q,phase_succ, mem_range_deriv (ordinalSquareStage_normal c q)]
    · have eqU := phase_at_limit (c:=c) lim
      have N := (isNormal_add_right ((a*a)*c)).comp (isNormal_mul_right (epsilon_pos ea))
      have range_iff : (a∈Set.range (ordinalSquareStage c u)) ↔
          ∀ j < u, veblenWith (ordinalScale c) j a=a := by
        rw [ordinalSquareStage,eqU,mem_range_veblenWith (ordinalScale_normal c) lim.ne_bot]
      rw [range_iff]
      constructor
      · intro reach j ju
        have jS := lim.isSuccPrelimit.succ_lt ju
        have lo : a ≤ squareCoeffTop c (Order.succ j) a :=
          (buffered_low ea hc (Order.succ j) 0).trans_eq
            (by simp [squareBufferedTail,squareBufferedTop,squareCoeffBuffer,
              (zero_le.trans_lt (Order.lt_succ j)).ne'])
        have grow := rowOne_between hR le_rfl lo (N.monotone jS.le) reach
        have rg := (ih (Order.succ j) jS a ea ca (jS.le.trans ua)).mp grow
        have js : j < squarePhaseShift c+Order.succ j := (Order.lt_succ _).trans_le le_add_self
        exact (mem_range_veblenWith (ordinalScale_normal c) (zero_le.trans_lt js).ne').mp rg j js
      · intro fixed
        have limN : IsSuccLimit (squareCoeffTop c u a) := N.map_isSuccLimit lim
        have strict : a < squareCoeffTop c u a :=
          (square_lt ea).trans_le ((le_self_add : a*a ≤ a*a+a).trans
            ((shifted_square_low ea hc).trans le_self_add))
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h => limN.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bu
        obtain ⟨q,qu,bq⟩ := (N.lt_iff_exists_lt lim).mp bu
        let t := max 1 q
        have tu : t < u := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qu
        have tp : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
        have tRange : a∈Set.range (ordinalSquareStage c t) :=
          (mem_range_veblenWith (ordinalScale_normal c) (tp.trans_le le_add_self).ne').mpr
            (fun j jt => fixed j (jt.trans ((phase_shift_le_succ c t).trans_lt
              (lim.isSuccPrelimit.succ_lt tu))))
        have h := (ih t tu a ea ca (tu.le.trans ua)).mpr tRange
        exact rowOne_between hR le_rfl ab (bq.le.trans (N.monotone (le_max_right _ _))) h

private theorem ordinalScale_one : ordinalScale 1 = scale 1 := by
  simpa only [Nat.cast_one] using ordinalScale_nat 1

private theorem ordinalScale_two : ordinalScale 2 = scale 2 := by
  simpa only [Nat.cast_ofNat] using ordinalScale_nat 2

private theorem not_succ_limit_of_succ (q : O) : ¬IsSuccLimit (Order.succ q) := by
  intro lim
  exact (lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

/-- Every positive leading square coefficient up to the source has
the exact normal level, including the right-continuous limit case. -/
theorem ordinal_square_coefficient_iff (hR : presents (· ≤ 1) true R) :
    ∀ c : O, 0 < c → ∀ a : O, (ω : O)^a=a → c ≤ a →
      (R 1 a (a*a*c) ↔
        if IsSuccLimit c then a∈Set.range (ordinalScale c) else ordinalScale c a=a) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp a ea ca
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨q,rfl⟩|lim
    · exact (lt_irrefl _ cp).elim
    · rw [if_neg (not_succ_limit_of_succ q)]
      by_cases q0 : q=0
      · subst q
        rw [Order.succ_eq_add_one,zero_add,mul_one,ordinalScale_one]
        exact (rowOne_square_iff_gamma hR ea).trans mem_range_gamma
      by_cases q1 : q=1
      · subst q
        have two : Order.succ (1:O)=((2:ℕ):O) := by norm_num [Order.succ_eq_add_one]
        rw [two,show ordinalScale ((2:ℕ):O)=scale 2 from ordinalScale_nat 2]
        exact square_double_iff_scale_two hR ea
      have qp := pos_of_ne_zero q0
      have qG : 1 < q := lt_of_le_of_ne (Order.one_le_iff_pos.mpr qp) (fun e => q1 e.symm)
      have qa := (Order.lt_succ q).trans_le ca
      have H := ordinal_square_phase_iff hR qG
        (fun {b} be qb => ih q (Order.lt_succ q) qp b be qb.le) a a ea qa le_rfl
      rw [Order.succ_eq_add_one,mul_add,mul_one,ordinalScale_next,diagonal]
      change R 1 a (squareCoeffTop q a a) ↔ veblenWith (ordinalScale q) a 0=a
      rw [H,ordinalSquareStage,phase_at_limit (c:=q) (epsilon_is_limit ea)]
      constructor
      · rintro ⟨i,hi⟩
        have low := left_le_veblenWith (ordinalScale_normal q) (ordinalScale_pos q) a 0
        have high := ((isNormal_veblenWith (ordinalScale_normal q) a).monotone (zero_le : 0 ≤ i)).trans_eq hi
        exact le_antisymm high low
      · intro yes
        exact ⟨0,yes⟩
    · rw [if_pos lim,ordinalScale_range_limit lim]
      let A := a*a
      have N := isNormal_mul_right (mul_pos (epsilon_pos ea) (epsilon_pos ea))
      have strict : a < A*c := (square_lt ea).trans_le
        (by simpa only [mul_one] using N.monotone (Order.one_le_iff_pos.mpr cp))
      constructor
      · intro reach j jc
        have js := lim.isSuccPrelimit.succ_lt jc
        have ap : a ≤ A*Order.succ j := by
          have h := N.monotone (Order.one_le_iff_pos.mpr (zero_le.trans_lt (Order.lt_succ j)))
          rw [mul_one] at h
          exact (square_lt ea).le.trans h
        have rj := rowOne_between hR le_rfl ap (N.monotone js.le) reach
        have fix := (ih (Order.succ j) js (zero_le.trans_lt (Order.lt_succ j)) a ea
          (js.le.trans ca)).mp rj
        rw [if_neg (not_succ_limit_of_succ j)] at fix
        exact (calibrationG good_base (calibrates 0) (Order.succ j)).2.2 a fix j (Order.lt_succ j).le
      · intro fixed
        have limN : IsSuccLimit (A*c) := N.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h => limN.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bc
        obtain ⟨q,ql,bq⟩ := (N.lt_iff_exists_lt lim).mp bc
        let t := max 1 q
        have tc : t < c := max_lt (Ordinal.one_lt_of_isSuccLimit lim) ql
        have tp : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
        have rt := (ih t tc tp a ea (tc.le.trans ca)).mpr (by
          by_cases tl : IsSuccLimit t
          · rw [if_pos tl]
            exact ⟨a,fixed t tc⟩
          · rw [if_neg tl]
            exact fixed t tc)
        exact rowOne_between hR le_rfl ab (bq.le.trans (N.monotone (le_max_right _ _))) rt

private theorem omega_mul_epsilon {a : O} (ea : (ω : O)^a=a) : ω*a=a := by
  calc
    ω*a = (ω : O)^1*ω^a := by rw [opow_one,ea]
    _ = (ω : O)^(1+a) := (opow_add ω 1 a).symm
    _ = a := by rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,ea]

/-- The first cube is precisely the first higher nested fixed-point
boundary, over the original Lineages row. -/
theorem original_cube_reach_iff (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (a*a*a) ↔ Sd 1 (scale 0) a=a := by
  have lim := epsilon_is_limit ea
  rw [ordinal_square_coefficient_iff hR a (epsilon_pos ea) a ea le_rfl,if_pos lim,
    ordinalScale_range_limit lim,Sd_one,jcal_fixed_iff (calibrates 0)]
  change (∀ j < a, Lv diagonal (scale 0) j a=a) ↔
    0 < a ∧ ∀ j < a, lev (scale 0) j a=a
  rw [←Lv_diagonal]
  exact ⟨fun h => ⟨epsilon_pos ea,h⟩,fun h => h.2⟩

private theorem higher_fixed_epsilon {a : O} (fixed : Sd 1 (scale 0) a=a) :
    (ω : O)^a=a := by
  rw [Sd_one,jcal_fixed_iff (calibrates 0)] at fixed
  have h := fixed.2 0 fixed.1
  change lev (scale 0) 0 a=a at h
  rw [lev_zero] at h
  exact h

private theorem higher_fixed_gamma {a : O} (fixed : Sd 1 (scale 0) a=a) :
    veblen a 0=a := by
  have ea := higher_fixed_epsilon fixed
  rw [Sd_one,jcal_fixed_iff (calibrates 0)] at fixed
  have h := fixed.2 1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))
  change ordinalScale 1 a=a at h
  rw [ordinalScale_one] at h
  exact h

private theorem nestedPower_cube (a : O) : nestedPower a 1=a*a*a := by
  change a^((3:ℕ):O)=a*a*a
  rw [opow_natCast,pow_succ,pow_two]

private theorem cube_endpoint_iff (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (nestedTop a (nestedPower a 1) 0 0) ↔ R 1 a (a*a*a) := by
  have ep : R 1 (a*a*a) (a*a*a+a) := by
    have H := (presented_epsilon_power_row_iff hR ea 1
      (c:=nestedPower a 1+a)).mpr ⟨le_self_add,le_rfl⟩
    rwa [nestedPower_cube] at H
  have lo : a ≤ a*a*a := (square_lt ea).le.trans
    (by
      have H := mul_le_mul_right (Order.one_le_iff_pos.mpr (epsilon_pos ea)) (a*a)
      rwa [mul_one] at H)
  rw [show nestedTop a (nestedPower a 1) 0 0=a*a*a+a by simp [nestedTop,nestedPower_cube]]
  exact ⟨fun h=>rowOne_between hR le_rfl lo le_self_add h,
    fun h=>rowOne_transitive hR le_rfl h ep⟩

/-- The first two-partner signed family: one leading cube and the
single source offset. -/
theorem original_first_two_partner_iff (hR : presents (· ≤ 1) true R) {a : O} :
    (∃ b, SignedNestedGadgetAt (R 1) 1 0 0 a b) ↔ Sd 1 (scale 0) a=a := by
  rw [presented_signed_nested_realization_iff hR (by decide) (fun _ h=>h)]
  constructor
  · rintro ⟨g,h⟩
    have p : 0 < a := veblen_pos.trans_eq g
    have e : (ω : O)^a=a := by
      rw [←veblen_zero_apply]
      simpa only [g] using veblen_veblen_of_lt p (0:O)
    exact (original_cube_reach_iff hR e).mp ((cube_endpoint_iff hR e).mp h)
  · intro fixed
    have e := higher_fixed_epsilon fixed
    exact ⟨higher_fixed_gamma fixed,(cube_endpoint_iff hR e).mpr
      ((original_cube_reach_iff hR e).mpr fixed)⟩

/-- The least two-partner source, its simultaneous least square/cube
partners, and the literal Unity raw rank all agree. -/
theorem original_first_two_partner_bridge (hR : presents (· ≤ 1) true R) :
    let a := nfp (Sd 1 (scale 0)) 0
    HasRankRaw (gadgetLevelRows 1 1 0) a ∧
      IsLeast {a : O | ∃ b, SignedNestedGadgetAt (R 1) 1 0 0 a b} a ∧
      IsLeast {b : Fin 2→O | SignedNestedGadgetAt (R 1) 1 0 0 a b}
        (fun i => nestedPower a i) := by
  dsimp only
  let F := Sd 1 (scale 0)
  let a := nfp F 0
  have normal : IsNormal F := by
    change IsNormal (Sd 1 (scale 0))
    rw [Sd_one]
    exact jcal_normal (calibrates 0)
  have fixed : F a=a := nfp_fp normal 0
  have g := higher_fixed_gamma fixed
  have ea := higher_fixed_epsilon fixed
  have reach := (cube_endpoint_iff hR ea).mpr ((original_cube_reach_iff hR ea).mpr fixed)
  have sign := presented_nested_power_signed hR (by decide) (fun _ h=>h) g reach
  have raw := raw_gadget_level 1 1 0
  have hF : (Sd 1)^[1] (scale 0)=F := rfl
  rw [hF,Nat.cast_zero,add_zero,veblenWith_one normal,deriv_zero_right] at raw
  refine ⟨raw,⟨⟨_,sign⟩,?_⟩,⟨sign,?_⟩⟩
  · intro x hx
    exact nfp_le_fp normal.monotone zero_le ((original_first_two_partner_iff hR).mp hx).le
  · intro b hb i
    exact (presented_nested_normalization hR (by decide) hb.toNestedGadgetAt).2.1 i

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ordinal_square_phase_iff

#print axioms LogicUnity.CrossRepo.ordinal_square_coefficient_iff
#print axioms LogicUnity.CrossRepo.original_cube_reach_iff
#print axioms LogicUnity.CrossRepo.original_first_two_partner_bridge
