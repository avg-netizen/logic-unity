import LogicUnity.CrossRepo.SuccessorTowerStackedChart

/-! The ordinal-coefficient and finite-power inductions depend only
on a protected source chart. They can be reused for different outer
power markers without reproducing either induction. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.relativePowerTop {d D : ℕ} (C : PowerContext d D) (A : O→O) (a : O) : O :=
  A a+C.prefix a

noncomputable def PowerContext.relativePowerSource {D : ℕ} (C : PowerContext 0 D) (A : O→O) (u a : O) : O :=
  C.relativePowerTop A a+a*u

def HasRelativePowerChart (R : Rows) (floor : O) (A : O→O) : Prop :=
  ∀ {D : ℕ} (C : PowerContext 0 D), ∃ buf : O→O→O,
    SourceOffsetChart R (max floor C.floor) (C.relativePowerSource A) buf

private theorem PowerContext.relativePowerTop_extend {d D : ℕ} (C : PowerContext (d+1) D) (A : O→O) (z a : O) :
    (C.extend z).relativePowerTop A a=C.relativePowerTop A a+nestedPower a d*z := by
  simp only [PowerContext.relativePowerTop,PowerContext.prefix,add_assoc]

theorem PowerContext.relativePowerCarry (hR : presents (·≤1) true R) {A : O→O} {floor : O}
    (low : ∀ {x : O}, (ω:O)^x=x → x≤A x) (chart : HasRelativePowerChart R floor A) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max floor C.floor<a →
        (R 1 a (C.relativePowerTop A a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max floor C.floor<a →
        (R 1 a (C.relativePowerTop A a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.relativePowerTop A a+a*a) ↔ diagonal f a=a
    obtain ⟨_,ch⟩ := chart C
    have H := ch.phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [PowerContext.relativePowerSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [PowerContext.relativePowerSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.relativePowerTop A x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max floor C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : max floor (C.extend 0).floor=max floor C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).relativePowerTop A x=C.relativePowerTop A x := by
        rw [PowerContext.relativePowerTop_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max floor C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max floor C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max floor (C.extend v).floor=max (max floor C.floor) v := by
        simp only [PowerContext.floor,max_assoc]
      have E (x : O) : (C.extend v).relativePowerTop A x=Y v x := PowerContext.relativePowerTop_extend C A v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift (generic_coefficient_stage_eps n hf v)
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          rw [E]
          exact (bv ex fx.1 fx.2).trans (generic_coefficient_range n hf v x))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart_schema hR
      (fun q=>(epsilonBase_Lv n hf q).normal)
      (fun q _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf q))
      (floor:=max floor C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>(low eb).trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem relative_power_chart_omega_tail (hR : presents (·≤1) true R) {A : O→O} {floor : O}
    (low : ∀ {x : O}, (ω:O)^x=x → x≤A x) (chart : HasRelativePowerChart R floor A)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^(f i)=f i)
    (baseH : ∀ {x : O}, (ω:O)^x=x → floor<x → (R 1 x (A x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (pa : floor<a) :
    R 1 a (A a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have eps (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]
      exact fe i
    · have E := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at E
      exact hf.epsilon _ E
  have finite (d : ℕ) : R 1 a (A a+nestedPower a d) ↔ Sd d f a=a := by
    have K := PowerContext.relativePowerCarry hR low chart d (PowerContext.hole d) hf
      (Or.inl (show (0:O)=0 from rfl)) eps
      (fun {x} ex hx=>by
        rw [veblenWith_zero]
        simpa [PowerContext.relativePowerTop,PowerContext.prefix] using baseH ex ((le_max_left _ _).trans_lt hx))
      ea (by simpa [PowerContext.floor] using pa)
    simpa [PowerContext.relativePowerTop,PowerContext.prefix] using K
  exact (higher_omega_tail_boundary_from_finite hR ea (low ea) finite).trans (omegaCarryRange_iff hf a).symm

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.relative_power_chart_omega_tail
