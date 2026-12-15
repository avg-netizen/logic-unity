import LogicUnity.CrossRepo.ClosedTypesHowardCarry
import LogicUnity.CrossRepo.Gain2ClosedTypesHoward

/-! **The row-one reach test for closed types, and all closed types below BHO**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-CLOSED-TYPES-HOWARD-draft.md`).

`closed_iff`: for every `k` and every epsilon number `a`,

  `R₁(a, a^a·(k+1)) ↔ a ∈ range F_k`.

`k = 0` is `TransfiniteContexts.self_power_iff`. For the step, the carry of
`TransfiniteCarry` above the self context `a^a·(k+1)` (`ClosedTypesHowardCarry`) gives
`R₁(a, a^a·(k+1) + a^(2+j)) ↔ Test j F_k a` for `j < a`, with `F_k` as the base
(its own test being the induction hypothesis); the diagonal `j → a` turns this into
`R₁(a, a^a·(k+2)) ↔ ∀ δ<a, D δ F_k a = a`, i.e. `a` closed over `F_k`.

Consequences:
* `Fk_zero_isLeast`: `F_k(0)` is the least epsilon `x` with `R₁(x, x^x·(k+1))`;
* `reach_mem_range_Fk`: reaching `ε_(x+1)` in row one forces every closed type, which
  discharges the hypothesis of `Gain2ClosedTypesHoward.sup_F_le_howard_of`;
* **`sup_F_lt_howard`**: `sup_k F_k(0) ≤ towerMinimum 2 < howardThreshold`. -/
namespace LogicUnity.CrossRepo.ClosedTypesHoward

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy
open LogicUnity.CrossRepo.TransfiniteCarry LogicUnity.CrossRepo.TransfiniteContexts
open LogicUnity.CrossRepo.ClosedTypesHowardScale LogicUnity.CrossRepo.ClosedTypesHowardCarry
open LogicUnity.CrossRepo.Gain2ClosedTypes
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_lt_eps' {a : O} (ea : (ω:O)^a=a) : (1:O)<a :=
  one_lt_omega0.trans (omega_lt_of_epsilon ea)

private theorem not_lim_succ' (q : O) : ¬IsSuccLimit (q+1) := by
  rw [←Order.succ_eq_add_one]
  exact fun lim=>(lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

/-- **The diagonal above `a^a·M`.** If reaching `a^a·M` is the range test of a calibrated
`F` with epsilon values, then reaching `a^a·(M+1)` is the closure of `a` under every
depth over `F` below `a`. -/
theorem self_next (hR : presents (· ≤ 1) true R) {M : O} (Mp : 0<M) (Mw : M<ω)
    {F G : O → O} (cal : Calibrates F G) (vals : ∀ i,(ω:O)^(F i)=F i)
    (base : ∀ {a : O},(ω:O)^a=a → (R 1 a (sp a*M)↔a∈Set.range F))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (sp a*(M+1))↔∀ δ<a,D δ F a=a := by
  let K := selfContexts (R:=R) hR M Mp
  have eps : ∀ u i,(ω:O)^(veblenWith F (0+u) i)=veblenWith F (0+u) i := by
    intro u x
    rw [zero_add]
    by_cases uz : u=0
    · subst u
      rw [veblenWith_zero]
      exact vals x
    · have h := veblenWith_veblenWith_of_lt cal.normal (pos_of_ne_zero uz) x
      rw [veblenWith_zero] at h
      exact cal.epsilon _ h
  have carry : ∀ j<a,(R 1 a (sp a*M+a^(2+j))↔Test j F a) := by
    intro j ja
    have adm : K.Adm (fun b=>sp b*M) (max M j) j :=
      .inr ⟨[],List.Pairwise.nil,fun _ h=>by simp at h,le_max_left _ _,le_max_right _ _,
        by funext b; simp [sumL]⟩
    exact carry_all hR K j adm cal (start:=0) (.inl rfl) eps (fun c=>c.elim)
      (fun {b} eb _=>by rw [veblenWith_zero]; exact base eb) ea
      (max_lt (Mw.trans (omega_lt_of_epsilon ea)) ja) ja
  have pos := Proofs.N61.epsilon_pos ea
  have la := epsilon_is_limit ea
  let N : O → O := fun i=>sp a*M+a^(2+i)
  have NN : IsNormal N :=
    (isNormal_add_right _).comp ((isNormal_opow (one_lt_eps' ea)).comp (isNormal_add_right 2))
  have top : N a=sp a*(M+1) := by
    have two : (2:O)+a=a := add_absorp (b:=1) (by rw [opow_one]; exact natCast_lt_omega0 2)
      (by rw [opow_one]; exact (omega_lt_of_epsilon ea).le)
    simp only [N,two,← sp_eq ea,mul_add,mul_one]
  have lowN (i : O) : a≤N i := by
    have B := mul_le_mul_right (Order.one_le_iff_pos.mpr Mp) (sp a)
    rw [mul_one] at B
    exact (source_lt_sp ea).le.trans (B.trans le_self_add)
  rw [←top]
  constructor
  · intro reach δ hδ
    have hs := la.isSuccPrelimit.succ_lt hδ
    rw [Order.succ_eq_add_one] at hs
    have r := rowOne_between hR le_rfl (lowN _) (NN.monotone hs.le) reach
    have t := (carry (δ+1) hs).mp r
    rw [test_fixed (not_lim_succ' δ),D_succ,Sx_fixed_iff (good_depth δ) cal] at t
    have one := t.2 1 (one_lt_eps' ea)
    rwa [show (1:O)=0+1 by rw [zero_add],Lv_succ,Lv_zero] at one
  · intro fixed
    have lm := NN.map_isSuccLimit la
    have strict : a<N a := (lowN 1).trans_lt (NN.strictMono (one_lt_eps' ea))
    apply rowOne_right_at_limit hR le_rfl strict
      (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro d ad dj
    obtain ⟨i,hi,di⟩ := (NN.lt_iff_exists_lt la).mp dj
    have r := (carry i hi).mpr (test_of_fixed (fixed i hi))
    exact rowOne_between hR le_rfl ad di.le r

/-- Every value of a closed-type enumerator is an epsilon number. -/
theorem Fk_eps : ∀ (k : ℕ) (i : O),(ω:O)^(Fk k i)=Fk k i
  | 0,i => ((Gain2Calibration.mem_range_F0 (Fk 0 i)).1 ⟨i,rfl⟩).1
  | k+1,i => ((range_Fk_succ k _).1 ⟨i,rfl⟩).1

/-- **The row-one reach test for closed types.** For every `k` and every epsilon `a`,
`R₁(a, a^a·(k+1))` holds iff `a` is a point of type `F_k`. -/
theorem closed_iff (hR : presents (· ≤ 1) true R) :
    ∀ (k : ℕ) {a : O},(ω:O)^a=a → (R 1 a (sp a*((k:O)+1))↔a∈Set.range (Fk k))
  | 0,a,ea => by
    rw [Nat.cast_zero,zero_add,mul_one,sp_eq ea,self_power_iff hR ea]
    change _↔a∈Set.range Gain2Calibration.F0
    rw [Gain2Calibration.mem_range_F0]
    exact ⟨fun h=>⟨ea,h⟩,fun h=>h.2⟩
  | k+1,a,ea => by
    have H := self_next hR (M:=(k:O)+1) (zero_lt_one.trans_le le_add_self)
      (by exact_mod_cast natCast_lt_omega0 (k+1)) (cal_F k) (Fk_eps k)
      (fun {b} eb=>closed_iff hR k eb) ea
    rw [Nat.cast_succ,H,range_Fk_succ,ClosedOver]
    exact ⟨fun h=>⟨ea,h⟩,fun h=>h.2⟩

/-- The same test with the self power written as `a^a`. -/
theorem closed_iff_opow (hR : presents (· ≤ 1) true R) (k : ℕ) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^a*((k:O)+1))↔a∈Set.range (Fk k) := by
  rw [← sp_eq ea]; exact closed_iff hR k ea

private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _

/-- **`F_k(0)` is the least epsilon number reaching `x^x·(k+1)` in row one.** -/
theorem Fk_zero_isLeast (k : ℕ) :
    IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (x^x*((k:O)+1))} (Fk k 0) := by
  refine ⟨⟨Fk_eps k 0,(closed_iff_opow hQ k (Fk_eps k 0)).2 ⟨0,rfl⟩⟩,?_⟩
  rintro x ⟨ex,hx⟩
  obtain ⟨b,rfl⟩ := (closed_iff_opow hQ k ex).1 hx
  exact (Fk_normal k).monotone zero_le

theorem sp_mul_lt_eps {x : O} (ex : (ω:O)^x=x) (k : ℕ) : sp x*((k:O)+1)<ε_ (x+1) := by
  have ee : (ω:O)^(ε_ (x+1))=ε_ (x+1) := omega0_opow_epsilon _
  have p : IsPrincipal (·*·) (ε_ (x+1)) := by
    have := isPrincipal_mul_omega0_opow_opow (ε_ (x+1))
    rwa [ee,ee] at this
  have kl : (k:O)+1<ε_ (x+1) :=
    (by exact_mod_cast natCast_lt_omega0 (k+1) : ((k:O)+1)<ω).trans
      (omega_lt_of_epsilon ee)
  rw [sp_eq ex]
  exact p (Gain2ClosedTypesHoward.self_power_lt_eps ex) kl

/-- **Reaching the next epsilon forces every closed type.** -/
theorem reach_mem_range_Fk (k : ℕ) {x : O} (ex : (ω:O)^x=x)
    (hit : Q 1 x (ε_ (x+1))) : x∈Set.range (Fk k) := by
  have B := mul_le_mul_right (show (1:O)≤(k:O)+1 from le_add_self) (sp x)
  rw [mul_one] at B
  exact (closed_iff hQ k ex).1 (rowOne_between hQ le_rfl ((source_lt_sp ex).le.trans B)
    (sp_mul_lt_eps ex k).le hit)

/-- **All closed types lie below `howardThreshold`** (the hypothesis of
`sup_F_le_howard_of`, now proved). -/
theorem sup_F_le_howard : (⨆ k : ℕ,Fk k 0)≤howardThreshold :=
  Gain2ClosedTypesHoward.sup_F_le_howard_of fun k _ ex hit=>reach_mem_range_Fk k ex hit

/-- `howardThreshold` is a point of every finite closed type. -/
theorem howard_mem_range_Fk (k : ℕ) : howardThreshold∈Set.range (Fk k) :=
  reach_mem_range_Fk k Gain2ClosedTypesHoward.howard_eps
    ((howard_iff_level_one hQ _).2 Gain2ClosedTypesHoward.howard_mem)

/-- `towerMinimum 2` (least epsilon reaching `ω^ω^(x^ω)`) is of every closed type. -/
theorem towerMinimum_two_mem (k : ℕ) : towerMinimum 2∈Set.range (Fk k) := by
  have T := towerMinimum_least 2
  set t := towerMinimum 2
  have et : (ω:O)^t=t := T.1.1
  have tp := Proofs.N61.epsilon_pos et
  have hit : Q 1 t (bandTower t 2) := T.1.2
  have form : bandTower t 2=(ω:O)^(ω:O)^((ω:O)^(ω:O)^(t+1)) := rfl
  -- `t+t < ω^ω^(t+1)`
  have tt : t+t<(ω:O)^(ω:O)^(t+1) := by
    have h1 : t+t<(ω:O)^(t+1) := by
      rw [opow_add,opow_one,et]
      have h := (isNormal_mul_right tp).strictMono
        (show (2:O)<ω from natCast_lt_omega0 2)
      rwa [show (2:O)=1+1 by norm_num,mul_add,mul_one] at h
    exact h1.trans_le (right_le_opow _ one_lt_omega0)
  have kslt : ks t<(ω:O)^((ω:O)^(ω:O)^(t+1)) :=
    (isNormal_opow one_lt_omega0).strictMono tt
  have up : sp t*((k:O)+1)≤bandTower t 2 := by
    rw [form]
    have l1 : sp t*((k:O)+1)<(ω:O)^(ks t+1) := by
      rw [opow_add,opow_one,sp]
      exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
        (by exact_mod_cast natCast_lt_omega0 (k+1))
    refine l1.le.trans ((isNormal_opow one_lt_omega0).monotone ?_)
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt kslt
  have B := mul_le_mul_right (show (1:O)≤(k:O)+1 from le_add_self) (sp t)
  rw [mul_one] at B
  exact (closed_iff hQ k et).1 (rowOne_between hQ le_rfl ((source_lt_sp et).le.trans B) up hit)

theorem sup_F_le_towerMinimum_two : (⨆ k : ℕ,Fk k 0)≤towerMinimum 2 := by
  apply Ordinal.iSup_le
  intro k
  obtain ⟨b,hb⟩ := towerMinimum_two_mem k
  rw [← hb]
  exact (Fk_normal k).monotone zero_le

/-- **Strictly below BHO:** `sup_k F_k(0) ≤ towerMinimum 2 < howardThreshold`. -/
theorem sup_F_lt_howard : (⨆ k : ℕ,Fk k 0)<howardThreshold := by
  refine sup_F_le_towerMinimum_two.trans_lt ?_
  exact (towerMinimum_strictMono (show 2<3 by norm_num)).trans_le
    (Ordinal.le_iSup towerMinimum 3)

/-- The chain with gain 2: `sup_k F_k(0)` lies strictly below both `howardThreshold`
and `gain 2`. -/
theorem sup_F_below_both :
    (⨆ k : ℕ,Fk k 0)<howardThreshold ∧ (⨆ k : ℕ,Fk k 0)<BOCutSeries.gain 2 :=
  ⟨sup_F_lt_howard,sup_F_lt_gain⟩

/-! ### The supremum of the closed types, exactly -/

theorem range_Fk_add_subset (k : ℕ) : ∀ j : ℕ,Set.range (Fk (k+j))⊆Set.range (Fk k)
  | 0 => le_rfl
  | j+1 => (range_succ_subset (k+j)).trans (range_Fk_add_subset k j)

/-- The supremum of the closed types is itself of every closed type. -/
theorem sup_mem_range_Fk (k : ℕ) : (⨆ j : ℕ,Fk j 0)∈Set.range (Fk k) := by
  have sh : (⨆ j : ℕ,Fk j 0)=⨆ j : ℕ,Fk (k+j) 0 := by
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro j
      exact (Fk_zero_strictMono.monotone (show j≤k+j by omega)).trans
        (Ordinal.le_iSup (fun j : ℕ=>Fk (k+j) 0) j)
    · apply Ordinal.iSup_le
      intro j
      exact Ordinal.le_iSup (fun j : ℕ=>Fk j 0) (k+j)
  have pick (j : ℕ) : ∃ b,Fk k b=Fk (k+j) 0 := range_Fk_add_subset k j ⟨0,rfl⟩
  choose b hb using pick
  refine ⟨⨆ j,b j,?_⟩
  rw [sh,(Fk_normal k).map_iSup Ordinal.bddAbove_of_small]
  simp only [hb]

/-- **`sup_k F_k(0)` is the least epsilon number reaching `x^x·ω` in row one.** -/
theorem sup_F_isLeast :
    IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (x^x*ω)} (⨆ k : ℕ,Fk k 0) := by
  set s := ⨆ k : ℕ,Fk k 0
  have es : (ω:O)^s=s := by
    obtain ⟨b,hb⟩ := sup_mem_range_Fk 0
    have h := Fk_eps 0 b
    rwa [hb] at h
  let N : O → O := fun c=>sp s*c
  have NN : IsNormal N := isNormal_mul_right (opow_pos _ omega0_pos)
  have lowN (c : O) (hc : 1≤c) : s≤N c := by
    have B := mul_le_mul_right hc (sp s)
    rw [mul_one] at B
    exact (source_lt_sp es).le.trans B
  refine ⟨⟨es,?_⟩,?_⟩
  · rw [← sp_eq es]
    have lm := NN.map_isSuccLimit isSuccLimit_omega0
    have strict : s<N ω := (lowN 1 le_rfl).trans_lt (NN.strictMono one_lt_omega0)
    apply rowOne_right_at_limit hQ le_rfl strict
      (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro d sd dw
    obtain ⟨c,cw,dc⟩ := (NN.lt_iff_exists_lt isSuccLimit_omega0).mp dw
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp cw
    have r := (closed_iff hQ n es).2 (sup_mem_range_Fk n)
    exact rowOne_between hQ le_rfl sd (dc.le.trans
      (NN.monotone (show (n:O)≤(n:O)+1 from le_self_add))) r
  · rintro x ⟨ex,hx⟩
    apply Ordinal.iSup_le
    intro k
    have B := mul_le_mul_right (show (1:O)≤(k:O)+1 from le_add_self) (sp x)
    rw [mul_one] at B
    have up : sp x*((k:O)+1)≤x^x*ω := by
      rw [← sp_eq ex]
      exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (k+1)).le) (sp x)
    obtain ⟨b,rfl⟩ := (closed_iff hQ k ex).1
      (rowOne_between hQ le_rfl ((source_lt_sp ex).le.trans B) up hx)
    exact (Fk_normal k).monotone zero_le

end LogicUnity.CrossRepo.ClosedTypesHoward

#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.closed_iff
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.Fk_zero_isLeast
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.reach_mem_range_Fk
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.sup_F_le_howard
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.howard_mem_range_Fk
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.sup_F_lt_howard
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.sup_F_below_both
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.sup_mem_range_Fk
#print axioms LogicUnity.CrossRepo.ClosedTypesHoward.sup_F_isLeast
