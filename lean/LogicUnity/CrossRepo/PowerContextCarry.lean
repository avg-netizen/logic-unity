import LogicUnity.CrossRepo.PowerContextSource
import LogicUnity.CrossRepo.OriginalQuarticBoundary

/-! The entire ordinal carry at arbitrary finite depth. This is the
induction formerly repeated at the square, cube and quartic: a source
carry is a Veblen phase, and the next carry is a full coefficient
phase whose limit is a joint fixed-point condition. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem rank_range_self {f g : O→O} (cal : Calibrates f g) (a : O) :
    a∈Set.range (veblenWith f a) ↔ diagonal f a=a := by
  constructor
  · rintro ⟨i,eq⟩
    have low := left_le_veblenWith cal.normal cal.positive a 0
    have hi := ((isNormal_veblenWith cal.normal a).monotone (show (0:O) ≤ i from zero_le)).trans_eq eq
    exact le_antisymm hi low
  · exact fun h=>⟨0,h⟩

private theorem offset_at_epsilon {start a : O} (st : start=0 ∨ start=1)
    (ea : (ω : O)^a=a) : start+a=a := by
  rcases st with rfl|rfl
  · exact zero_add a
  · exact one_add_of_omega0_le (omega_lt_of_epsilon ea).le

private theorem one_power_carry (hR : presents (· ≤ 1) true R) {f g : O→O}
    (cal : Calibrates f g) (D : ℕ)
    (base : ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (nestedPower a D) ↔ a∈Set.range (veblenWith f 1)))
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (nestedPower a D+a*a) ↔ diagonal f a=a := by
  have phase : ∀ {b : O}, (ω : O)^b=b →
      (R 1 b (nestedWeightTop D 1 1 b) ↔ b∈Set.range (veblenWith f 1)) := by
    intro b eb
    rw [←base eb]
    have E : nestedWeightTop D 1 1 b=nestedPower b D+b := by simp [nestedWeightTop]
    rw [E]
    have ep := (presented_epsilon_power_row_iff hR eb D (c:=nestedPower b D+b)).mpr ⟨le_self_add,le_rfl⟩
    exact ⟨fun h=>rowOne_between hR le_rfl (epsilon_lt_nestedPower eb D).le le_self_add h,
      fun h=>rowOne_transitive hR le_rfl h ep⟩
  have H := first_weight_phase_iff hR D cal.normal (fun {b}=>cal.epsilon b) phase
    a (epsilon_pos ea) a ea le_rfl
  simpa only [nestedWeightTop,Nat.cast_one,mul_one,rank_range_self cal] using H

/-- Fill the next whole lower-power interval, keeping all higher
coefficients fixed. The unique exceptional corner (one leading power
and no lower coefficients) must start at the fixed-point phase. -/
theorem PowerContext.carry (hR : presents (· ≤ 1) true R) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {c : O}, 0<c →
      ∀ {f g : O→O}, Calibrates f g → ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (c=1 ∧ C.floor=0 → start=1) →
      (∀ {a : O}, (ω : O)^a=a → max c C.floor<a →
        (R 1 a (C.top c a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max c C.floor<a →
        (R 1 a (C.top c a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C c cp f g cal start st eps bare base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.top c a+a*a) ↔ diagonal f a=a
    by_cases room : 1<c ∨ C.floor≠0
    · have H := (C.source_chart hR cp room).phase hR cal.normal st eps
        (fun {b} eb fb=>by simpa only [PowerContext.sourceTop,mul_zero,add_zero] using base eb fb)
        a a ea fa le_rfl
      simpa only [PowerContext.sourceTop,offset_at_epsilon st ea,rank_range_self cal] using H
    · have c1 : c=1 := le_antisymm (le_of_not_gt (fun hc=>room (Or.inl hc)))
        (Order.one_le_iff_pos.mpr cp)
      have empty : C.floor=0 := by
        by_contra h
        exact room (Or.inr h)
      have st1 := bare ⟨c1,empty⟩
      subst c
      subst start
      have H (b : O) : C.top 1 b=nestedPower b D := by
        simp only [PowerContext.top,Nat.cast_one,mul_one,C.prefix_eq_zero empty,add_zero]
      rw [H a]
      exact one_power_carry hR cal D (fun {b} eb=>by
        have fB : max (1:O) C.floor<b := by
          rw [empty,max_eq_left zero_le]
          exact one_lt_omega0.trans (omega_lt_of_epsilon eb)
        simpa only [H b] using base eb fB) ea
  | succ n ih =>
    intro D C c cp f g cal start st eps bare base a ea fa
    let Y (v b : O) := C.top c b+nestedPower b n*v
    have seed : ∀ {b : O}, (ω : O)^b=b → max c C.floor<b →
        (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).top c x=C.top c x := by
        rw [PowerContext.top_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) cp cal st eps
        (fun z=>bare ⟨z.1,F.symm ▸ z.2⟩)
        (fun {x} ex fx=>by simpa only [E] using base ex (F ▸ fx)) eb (F.symm ▸ fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {b : O}, (ω : O)^b=b → max c C.floor<b → v<b →
          (R 1 b (Y v b) ↔ coefficientTest (Sd n) f v b)) →
        ∀ {b : O}, (ω : O)^b=b → max c C.floor<b → v<b →
          (R 1 b (Y (v+1) b) ↔ Sd n (Lv (Sd n) f v) b=b) := by
      intro v vp bv b eb fb vb
      have F : max c (C.extend v).floor=max (max c C.floor) v := by
        rw [PowerContext.floor,max_assoc]
      have E (x : O) : (C.extend v).top c x=Y v x := PowerContext.top_extend C c v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) cp (calibrationG (good_all n) cal v).1 shift
        (relative_coefficient_stage_eps (good_all n) cal v)
        (fun z=>(vp.not_ge ((le_max_right C.floor v).trans_eq z.2)).elim)
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          exact (E x) ▸ ((bv ex fx.1 fx.2).trans (relative_coefficient_range (good_all n) cal v x)))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart hR (good_all n) cal
      (floor:=max c C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>(C.top_lower eb cp).trans le_self_add)
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [coefficient_test_self (good_all n) cal ea] at phase
    simpa only [Y,nestedPower_step,Sd] using phase

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.carry
