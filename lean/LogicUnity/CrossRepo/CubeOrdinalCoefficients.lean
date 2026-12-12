import LogicUnity.CrossRepo.CubeSquareCopies

/-! A second leading cube is a limit in the *square* coefficient, not
in the source offset. Both limits are handled in the original row. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {f g : O→O}

noncomputable def cubeCoefficientLevel (f : O→O) (c : O) : O→O := Lv diagonal f c

private theorem cubeCoefficient_normal (cal : Calibrates f g) (c : O) :
    IsNormal (cubeCoefficientLevel f c) := (calibrationG good_base cal c).1.normal

private theorem cubeCoefficient_pos (cal : Calibrates f g) (c : O) :
    0 < cubeCoefficientLevel f c 0 := (calibrationG good_base cal c).1.positive

noncomputable def cubeCoefficientStage (f : O→O) (c u : O) : O→O :=
  veblenWith (cubeCoefficientLevel f c) (squarePhaseShift c+u)

private theorem cube_stage_eps (cal : Calibrates f g) (c u i : O) :
    (ω : O)^(cubeCoefficientStage f c u i)=cubeCoefficientStage f c u i := by
  let j := squarePhaseShift c+u
  by_cases jz : j=0
  · have lim : IsSuccLimit c := by
      by_contra hn
      have Ej : j=1+u := by simp [j,squarePhaseShift,hn]
      have one : (1:O)≤j := Ej.symm ▸ le_self_add
      rw [jz] at one
      exact zero_lt_one.not_ge one
    have e : cubeCoefficientStage f c u i=cubeCoefficientLevel f c i := by
      change veblenWith (cubeCoefficientLevel f c) j i=_
      rw [jz,veblenWith_zero]
    rw [e]
    have f0 := (range_Lv_limit good_base cal lim).mp ⟨i,rfl⟩ 0 lim.bot_lt
    rw [Lv_zero] at f0
    exact cal.epsilon _ f0
  · have H := veblenWith_veblenWith_of_lt (cubeCoefficient_normal cal c) (pos_of_ne_zero jz) i
    change veblenWith (cubeCoefficientLevel f c) 0 (cubeCoefficientStage f c u i)=_ at H
    rw [veblenWith_zero] at H
    exact Lv_epsilon good_base cal H

private theorem cube_stage_zero (cal : Calibrates f g) {c a : O} :
    a∈Set.range (cubeCoefficientStage f c 0) ↔
      (if IsSuccLimit c then a∈Set.range (cubeCoefficientLevel f c) else cubeCoefficientLevel f c a=a) := by
  by_cases lim : IsSuccLimit c
  · simp [cubeCoefficientStage,squarePhaseShift,lim,veblenWith_zero]
  · simp [cubeCoefficientStage,squarePhaseShift,lim,veblenWith_one (cubeCoefficient_normal cal c),
      mem_range_deriv (cubeCoefficient_normal cal c)]

private theorem cube_stage_succ (cal : Calibrates f g) (c u : O) :
    cubeCoefficientStage f c (u+1)=deriv (cubeCoefficientStage f c u) := by
  simp only [cubeCoefficientStage,←add_assoc,veblenWith_add_one (cubeCoefficient_normal cal c)]

private theorem shift_limit {c u : O} (lim : IsSuccLimit u) : squarePhaseShift c+u=u := by
  by_cases lc : IsSuccLimit c
  · simp [squarePhaseShift,lc]
  · simp [squarePhaseShift,lc,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]

private theorem shift_le_succ (c u : O) : squarePhaseShift c+u ≤ Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases lc : IsSuccLimit c
  · simp [squarePhaseShift,lc]
  · by_cases uo : ω ≤ u
    · simp [squarePhaseShift,lc,one_add_of_omega0_le uo]
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge uo)
      rw [squarePhaseShift,if_neg lc]
      exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem cube_square_succ_or_wide (hR : presents (· ≤ 1) true R) {k : ℕ}
    (hk : 1≤k) {a c u r : O} (ea : (ω : O)^a=a) (room : 1<k ∨ 0<c)
    (ca : c<a) (ua : u<a) (ra : r<a) :
    R 1 a (cubeSquareTop k c u a+(r+1)) ↔
    ∀ p < a, ∃ e, p < e ∧ e<a ∧ c<e ∧ u<e ∧ r<e ∧ (ω : O)^e=e ∧
      R 1 e (cubeSquareTop k c u e+r) := by
  by_cases cz : c=0
  · subst c
    have wide : 1<k := room.resolve_right (lt_irrefl _)
    have E (b : O) : cubeSquareTop k 0 u b=nestedWeightTop 1 k u b := by
      simp [cubeSquareTop,nestedWeightTop]
    rw [E,nested_weight_succ_iff hR 1 hk (Or.inl wide) ea ua ra]
    constructor
    · intro H p pa
      obtain ⟨e,pe,ee,ue,re,eps,reach⟩ := H p pa
      exact ⟨e,pe,ee,epsilon_pos eps,ue,re,eps,(E e).symm ▸ reach⟩
    · intro H p pa
      obtain ⟨e,pe,ee,_,ue,re,eps,reach⟩ := H p pa
      exact ⟨e,pe,ee,ue,re,eps,E e ▸ reach⟩
  · exact cube_square_succ_iff hR hk ea (pos_of_ne_zero cz) ca ua ra

private theorem cube_square_model (hR : presents (· ≤ 1) true R) (cal : Calibrates f g)
    {k : ℕ} (hk : 1≤k) {c u : O} (room : 1<k ∨ 0<c)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a → u<a →
      (R 1 a (cubeSquareTop k c u a) ↔ a∈Set.range (cubeCoefficientStage f c u))) :
    CofinalEndpoint R (cubeSquareTop k c u) (cubeCoefficientStage f c u) (max c u) := by
  refine ⟨isNormal_veblenWith (cubeCoefficient_normal cal c) _,cube_stage_eps cal c u,?_,?_,?_⟩
  · intro a ea _
    exact cubeSquareTop_lower ea hk c u
  · intro a ea h
    exact base ea ((le_max_left c u).trans_lt h) ((le_max_right c u).trans_lt h)
  · intro a r ea h ra
    simpa only [max_lt_iff,and_assoc] using cube_square_succ_or_wide hR hk ea room
      ((le_max_left c u).trans_lt h) ((le_max_right c u).trans_lt h) ra

/-- All source offsets at any positive proper square coefficient under
a finite leading cube multiplicity, given its square boundary. -/
theorem cube_ordinal_square_phase (hR : presents (· ≤ 1) true R)
    (cal : Calibrates f g) {k : ℕ} (hk : 1≤k) {c : O} (room : 1<k ∨ 0<c)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a →
      (R 1 a (cubeSquareTop k c 0 a) ↔
        if IsSuccLimit c then a∈Set.range (cubeCoefficientLevel f c) else cubeCoefficientLevel f c a=a)) :
    ∀ u a : O, (ω : O)^a=a → c<a → u≤a →
      (R 1 a (cubeSquareTop k c u a) ↔ a∈Set.range (cubeCoefficientStage f c u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ca ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · simpa only [cube_stage_zero cal] using base ea ca
    · have qa := (Order.lt_succ q).trans_le ua
      have M := cube_square_model hR cal hk room
        (fun {b} be cb qb=>ih q (Order.lt_succ q) b be cb qb.le)
      have H := M.whole_source hR ea (max_lt ca qa)
      change (R 1 a (cubeSquareTop k c q a+a) ↔ cubeCoefficientStage f c q a=a) at H
      have E : cubeSquareTop k c q a+a=cubeSquareTop k c (Order.succ q) a := by
        simp only [cubeSquareTop,Order.succ_eq_add_one,mul_add,mul_one,add_assoc]
      rw [E] at H
      have norm : IsNormal (cubeCoefficientStage f c q) :=
        isNormal_veblenWith (cubeCoefficient_normal cal c) _
      rwa [Order.succ_eq_add_one q,cube_stage_succ cal,mem_range_deriv norm]
    · have L : IsNormal (fun u=>cubeSquareTop k c u a) :=
        (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
      have range_iff : a∈Set.range (cubeCoefficientStage f c u) ↔
          ∀ j < u, veblenWith (cubeCoefficientLevel f c) j a=a := by
        rw [cubeCoefficientStage,shift_limit (c:=c) lim,
          mem_range_veblenWith (cubeCoefficient_normal cal c) lim.ne_bot]
      rw [range_iff]
      constructor
      · intro reach j ju
        have js := lim.isSuccPrelimit.succ_lt ju
        have r := rowOne_between hR le_rfl (cubeSquareTop_lower ea hk c (Order.succ j))
          (L.monotone js.le) reach
        have rg := (ih (Order.succ j) js a ea ca (js.le.trans ua)).mp r
        have jt : j < squarePhaseShift c+Order.succ j := (Order.lt_succ j).trans_le le_add_self
        exact (mem_range_veblenWith (cubeCoefficient_normal cal c) (zero_le.trans_lt jt).ne').mp rg j jt
      · intro fixed
        have limN := L.map_isSuccLimit lim
        have strict : a < cubeSquareTop k c u a := (cubeSquareTop_lower ea hk c 0).trans_lt
          (L.strictMono lim.bot_lt)
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>limN.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bu
        obtain ⟨q,qu,bq⟩ := (L.lt_iff_exists_lt lim).mp bu
        let t := max 1 q
        have tu : t<u := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qu
        have tp : 0<t := zero_lt_one.trans_le (le_max_left _ _)
        have rg : a∈Set.range (cubeCoefficientStage f c t) :=
          (mem_range_veblenWith (cubeCoefficient_normal cal c) (tp.trans_le le_add_self).ne').mpr
            (fun j jt=>fixed j (jt.trans ((shift_le_succ c t).trans_lt (lim.isSuccPrelimit.succ_lt tu))))
        have h := (ih t tu a ea ca (tu.le.trans ua)).mpr rg
        exact rowOne_between hR le_rfl ab (bq.le.trans (L.monotone (le_max_right _ _))) h

private theorem not_limit_succ' (q : O) : ¬IsSuccLimit (Order.succ q) :=
  fun lim => (lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

/-- The coefficient is a fixed-point test at successors, and a
range test at nonzero limits, through c=a inclusive. -/
theorem cube_ordinal_squared_coefficient (hR : presents (· ≤ 1) true R)
    (cal : Calibrates f g) {k : ℕ} (hk : 1≤k)
    (base : ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (cubeSquareTop k 1 0 a) ↔ diagonal f a=a)) :
    ∀ c : O, 0<c → ∀ a : O, (ω : O)^a=a → c≤a →
      (R 1 a (cubeSquareTop k c 0 a) ↔
        if IsSuccLimit c then a∈Set.range (cubeCoefficientLevel f c) else cubeCoefficientLevel f c a=a) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp a ea ca
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨q,rfl⟩|lim
    · exact (lt_irrefl _ cp).elim
    · rw [if_neg (not_limit_succ' q)]
      by_cases qz : q=0
      · subst q
        rw [Order.succ_eq_add_one]
        change R 1 a (cubeSquareTop k ((0:O)+1) 0 a) ↔ Lv diagonal f ((0:O)+1) a=a
        rw [Lv_succ,Lv_zero,zero_add]
        exact base ea
      · have qp := pos_of_ne_zero qz
        have qa := (Order.lt_succ q).trans_le ca
        have H := cube_ordinal_square_phase hR cal hk (Or.inr qp)
          (fun {b} be qb=>ih q (Order.lt_succ q) qp b be qb.le) a a ea qa le_rfl
        rw [Order.succ_eq_add_one,cubeCoefficientLevel,Lv_succ,diagonal]
        change R 1 a (cubeSquareTop k (q+1) 0 a) ↔ veblenWith (cubeCoefficientLevel f q) a 0=a
        have E : cubeSquareTop k (q+1) 0 a=cubeSquareTop k q a a := by
          simp only [cubeSquareTop,mul_add,mul_one,mul_zero,add_zero,add_assoc,mul_assoc]
        rw [E,H,cubeCoefficientStage,shift_limit (c:=q) (epsilon_is_limit ea)]
        constructor
        · rintro ⟨i,hi⟩
          have low := left_le_veblenWith (cubeCoefficient_normal cal q) (cubeCoefficient_pos cal q) a 0
          have high := ((isNormal_veblenWith (cubeCoefficient_normal cal q) a).monotone
            (show (0 : O) ≤ i from zero_le)).trans_eq hi
          exact le_antisymm high low
        · exact fun h=>⟨0,h⟩
    · rw [if_pos lim,cubeCoefficientLevel,range_Lv_limit good_base cal lim]
      have N : IsNormal (fun c=>cubeSquareTop k c 0 a) := by
        simpa only [Function.comp_def,cubeSquareTop,mul_zero,add_zero] using
          (isNormal_add_right (nestedPower a 1*(k:O))).comp
            (isNormal_mul_right (mul_pos (epsilon_pos ea) (epsilon_pos ea)))
      constructor
      · intro reach j jc
        have js := lim.isSuccPrelimit.succ_lt jc
        have r := rowOne_between hR le_rfl (cubeSquareTop_lower ea hk (Order.succ j) 0)
          (N.monotone js.le) reach
        have fx := (ih (Order.succ j) js (zero_le.trans_lt (Order.lt_succ j)) a ea
          (js.le.trans ca)).mp r
        rw [if_neg (not_limit_succ' j)] at fx
        exact (calibrationG good_base cal (Order.succ j)).2.2 a fx j (Order.lt_succ j).le
      · intro fixed
        have strict := (cubeSquareTop_lower ea hk 0 0).trans_lt (N.strictMono lim.bot_lt)
        have limN := N.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>limN.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bc
        obtain ⟨q,qc,bq⟩ := (N.lt_iff_exists_lt lim).mp bc
        let t := max 1 q
        have tc : t<c := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qc
        have tp : 0<t := zero_lt_one.trans_le (le_max_left _ _)
        have rt := (ih t tc tp a ea (tc.le.trans ca)).mpr (by
          by_cases tl : IsSuccLimit t
          · rw [if_pos tl]
            exact ⟨a,fixed t tc⟩
          · rw [if_neg tl]
            exact fixed t tc)
        exact rowOne_between hR le_rfl ab (bq.le.trans (N.monotone (le_max_right _ _))) rt

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cube_ordinal_square_phase
#print axioms LogicUnity.CrossRepo.cube_ordinal_squared_coefficient
