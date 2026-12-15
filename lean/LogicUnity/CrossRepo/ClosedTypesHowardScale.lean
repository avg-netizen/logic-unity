import LogicUnity.CrossRepo.TransfiniteContexts

/-! The self power `a^a` of an epsilon source as a `PowerScale`
(draft `tracks/A-reflection-algebra/notes/drafts/I1-CLOSED-TYPES-HOWARD-draft.md`).

For an epsilon number `a`, `sp a = ω^(ω^(a+a)) = a^a`. Its exponent `ω^(a+a)` is a
single growth step over `a` with step `a+a`, so `sp a` has the exact row-one cap
`sp a + (a+a)` (`sp_cap`). An additive copy that preserves the edges
`a → sp a + a` and `sp a → sp a + (a+a)` sends `a` to an epsilon number `d` and
`sp a` at least to `sp d` (`sp_trace`): the step `a+a` is moved to `d+d` by the
copy itself, so no constant marker is needed. With the band terms of the
coefficient (`sp_coefficient_term`) this makes `sp` a `PowerScale` (`selfScale`),
so `ScaleReflection.scale_coefficient_succ_of_room` applies above `a^a`. -/
namespace LogicUnity.CrossRepo.ClosedTypesHowardScale

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo LogicUnity.CrossRepo.ScaleReflection
open LogicUnity.CrossRepo.TransfinitePowers
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- The exponent of the self power. -/
noncomputable def ks (a : O) : O := (ω:O)^(a+a)

/-- The self power `a^a` of an epsilon number, as a power of ω. -/
noncomputable def sp (a : O) : O := (ω:O)^(ks a)

theorem ks_eq {a : O} (ea : (ω:O)^a=a) : ks a=a*a := by rw [ks,opow_add,ea]

theorem sp_eq {a : O} (ea : (ω:O)^a=a) : sp a=a^a := by
  rw [sp,ks_eq ea]
  conv_rhs => rw [← ea]
  rw [← opow_mul,ea]

theorem a_lt_ks {a : O} (ea : (ω:O)^a=a) : a<ks a := by
  conv_lhs => rw [← ea]
  exact (isNormal_opow one_lt_omega0).strictMono
    (lt_add_of_pos_right a (Proofs.N61.epsilon_pos ea))

theorem a_add_ks {a : O} (ea : (ω:O)^a=a) : a+ks a=ks a := add_omega0_opow (a_lt_ks ea)

theorem ks_inside (hR : presents (· ≤ 1) true R) {a : O} (_ea : (ω:O)^a=a) :
    ks a<nextEpsLevel hR a 0 := by
  have nx := (nextEpsLevel_isLeast hR a 0).1
  have en : (ω:O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 := nx.1
  have P : IsPrincipal (·+·) (nextEpsLevel hR a 0) := en ▸ isPrincipal_add_omega0_opow _
  rw [ks]
  exact ((isNormal_opow one_lt_omega0).strictMono (P nx.2 nx.2)).trans_eq en

theorem sp_inside (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    sp a<nextEpsLevel hR a 0 :=
  ((isNormal_opow one_lt_omega0).strictMono (ks_inside hR ea)).trans_eq
    (nextEpsLevel_isLeast hR a 0).1.1

theorem source_lt_sp {a : O} (ea : (ω:O)^a=a) : a<sp a :=
  (a_lt_ks ea).trans_le (right_le_opow _ one_lt_omega0)

/-- `sp a` is the first growth step over `a` with step `a+a`. -/
theorem sp_growth {a : O} (ea : (ω:O)^a=a) : sp a=(ω:O)^(a+(ω:O)^(a+a)) := by
  rw [sp,← ks,a_add_ks ea]

/-- **The exact cap of the self power**: `sp a` reaches exactly `sp a + (a+a)`. -/
theorem sp_cap (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    RowOneExactCap R (sp a) (sp a+(a+a)) := by
  have ins : (ω:O)^(a+(ω:O)^(a+a))<nextEpsLevel hR a 0 := by
    rw [← sp_growth ea]; exact sp_inside hR ea
  have h := rowOne_growth_endpoint hR ea (le_refl a) ins
  rw [← sp_growth ea] at h
  exact h

theorem sp_edge (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 (sp a) (sp a+(a+a)) :=
  ((sp_cap hR ea).2 _ le_self_add).mpr le_rfl

/-- **Markers for the self power.** Every additive copy preserving the two edges sends
the source to an epsilon number `d` and the self power at least to `sp d`. -/
theorem sp_trace (hR : presents (· ≤ 1) true R) {a : O} (ea : (ω:O)^a=a) :
    ∃ M : Finset O,(∀ x∈M,x≤sp a+(a+a)) ∧
      ∀ (S : Finset O) (f : O → O),a∈S → M⊆S → AddCopy R 1 S f →
        0<f a → R 1 a (sp a+(a+a)) →
        (ω:O)^f a=f a ∧ sp (f a)≤f (sp a) := by
  classical
  let U := sp a
  have ap := Proofs.N61.epsilon_pos ea
  have aU : a<U := source_lt_sp ea
  refine ⟨{a,a+a,U,U+a,U+(a+a)},?_,?_⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact aU.le.trans le_self_add
    · exact le_add_self
    · exact le_self_add
    · exact add_le_add_right le_self_add _
    · exact le_rfl
  · intro S f aS inc copy fp reach
    have m1 : a+a∈S := inc (by simp)
    have m2 : U∈S := inc (by simp)
    have m3 : U+a∈S := inc (by simp)
    have m4 : U+(a+a)∈S := inc (by simp)
    have short : R 1 a (U+a) :=
      rowOne_between hR le_rfl (aU.le.trans le_self_add) (add_le_add_right le_self_add _) reach
    have img := copy.row 1 le_rfl a aS _ m3 short
    rw [← copy.add _ m2 _ aS _ m3 rfl] at img
    have lt : f a<f U := copy.mono aS m2 aU
    have ee := eps_of_long_edge hR fp img (add_le_add_left lt.le _)
    refine ⟨ee,?_⟩
    let d := f a
    have dd : f (a+a)=d+d := (copy.add _ aS _ aS _ m1 rfl).symm
    have edge := copy.row 1 le_rfl _ m2 _ m4 (sp_edge hR ea)
    rw [← copy.add _ m2 _ m1 _ m4 rfl,dd] at edge
    have insD : (ω:O)^(d+(ω:O)^(d+d))<nextEpsLevel hR d 0 := by
      rw [← sp_growth ee]; exact sp_inside hR ee
    have low : (ω:O)^d<f U := by rw [ee]; exact lt
    have H := rowOne_growth_forces_lower_bound hR ee (le_refl d)
      (add_pos (Proofs.N61.epsilon_pos ee) (Proofs.N61.epsilon_pos ee)) insD low le_rfl edge
    rw [← sp_growth ee] at H
    exact H

/-- The band term of `ks a + e`. -/
def ksTerm (e : O) : BandTerm := .node (.node .root 2 (.old 0)) 1 (.old e)

theorem ksTerm_spec {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    (ksTerm e).Valid a ∧ (ksTerm e).val a=ks a+e := by
  have ap := Proofs.N61.epsilon_pos ea
  have two : (ω:O)^a*((2:ℕ):O)+0=a+a := by
    rw [ea,add_zero,Nat.cast_ofNat,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have inner : (BandTerm.node .root 2 (.old 0)).val a=a+a := by
    simpa only [BandTerm.val] using two
  have val : (ksTerm e).val a=ks a+e := by
    change (ω:O)^((BandTerm.node .root 2 (.old 0)).val a)*((1:ℕ):O)+e=_
    rw [inner,Nat.cast_one,mul_one,ks]
  refine ⟨?_,val⟩
  have aa : a<a+a := lt_add_of_pos_right a ap
  have iv : (BandTerm.node .root 2 (.old 0)).Valid a := by
    refine ⟨trivial,ap,le_rfl,by norm_num,?_,?_⟩
    · simpa only [BandTerm.val] using opow_pos a omega0_pos
    · rw [inner]; exact aa
  refine ⟨iv,eA,?_,Nat.one_pos,?_,?_⟩
  · rw [inner]; exact le_self_add
  · rw [inner]
    exact eA.trans ((a_lt_ks ea).trans_eq rfl)
  · change a<(ksTerm e).val a
    rw [val]
    exact (a_lt_ks ea).trans_le le_self_add

/-- The coefficient term above `sp a`. -/
theorem sp_coefficient_term (fl : O) (V : O → O → O)
    (small : ∀ {a r : O},(ω:O)^a=a → fl<a → r<a → V a r<sp a)
    (lower : ∃ U : O → BandTerm,∀ {a r : O},(ω:O)^a=a → fl<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O,0<c →
      ∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧
        ∀ {a r : O},(ω:O)^a=a → c<a → fl<a → r<a →
          (T r).Valid a ∧ (T r).val a=sp a*c+V a r := by
  refine coefficient_term_floor sp ksTerm fl ?_ (fun ea _=>source_lt_sp ea) V small lower
  intro a x ea _ xa
  obtain ⟨v,eq⟩ := ksTerm_spec ea xa
  refine ⟨v,?_,?_⟩
  · rw [eq]
    exact (a_lt_ks ea).le.trans le_self_add
  · rw [eq,opow_add,sp]

/-- The scale `a^a`. -/
noncomputable def selfScale (hR : presents (· ≤ 1) true R) (fl : O) : PowerScale R hR where
  k := ks
  floor := fl
  tip := fun a=>a+a
  lower := fun ea _=>(a_lt_ks ea).le
  inside := fun ea _=>ks_inside hR ea
  above := fun ea _=>source_lt_sp ea
  trace := by
    intro a ea _
    obtain ⟨M,cap,force⟩ := sp_trace hR ea
    exact ⟨M,cap,fun S f aS inc copy _ fp _ reach=>force S f aS inc copy fp reach⟩
  coeffTerm := fun fl' V _ small lower=>sp_coefficient_term fl' V small lower

theorem selfScale_P (hR : presents (· ≤ 1) true R) (fl a : O) :
    (selfScale hR fl).P a=sp a := rfl

/-- The growth buffer of a coefficient greater than one above `sp a` is free. -/
theorem sp_coeff_buffer_iff (hR : presents (· ≤ 1) true R) {a c : O} (ea : (ω:O)^a=a)
    (hc : 1<c) (ca : c<a) :
    R 1 a (sp a*c+scaleTail c)↔R 1 a (sp a*c) := by
  have base : sp a≤sp a*c := by
    simpa only [mul_one] using mul_le_mul_right hc.le (sp a)
  have lt : a<sp a*c := (source_lt_sp ea).trans_le base
  refine ⟨fun h=>rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have nx := (nextEpsLevel_isLeast hR a 0).1
  have en : (ω:O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 := nx.1
  have P : IsPrincipal (·*·) (nextEpsLevel hR a 0) := by
    have := isPrincipal_mul_omega0_opow_opow (nextEpsLevel hR a 0)
    rwa [en,en] at this
  have ins : sp a*c<nextEpsLevel hR a 0 :=
    P (sp_inside hR ea) (ca.trans nx.2)
  have no : (ω:O)^(sp a*c)≠sp a*c := fun h=>
    ins.not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨h,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no]
  have dv : a∣ks a := ⟨a,ks_eq ea⟩
  have cap := pure_coefficient_actual_cap ea hc ca (a_lt_ks ea).le dv
  exact ⟨le_self_add,cap.ge⟩

end LogicUnity.CrossRepo.ClosedTypesHowardScale
