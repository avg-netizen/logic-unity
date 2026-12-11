import LogicUnity.CrossRepo.HigherOmegaSourcePhase

/-! Relative successor carries above an arbitrary fixed old
coefficient of a successor omega-power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.higherCoeffTop {d D : ℕ} (C : PowerContext d D) (N : ℕ) (c a : O) : O :=
  higherOmegaPower a N*c+C.prefix a

private noncomputable def higherCoeffContextSource {D : ℕ} (C : PowerContext 0 D) (N : ℕ) (c u a : O) : O :=
  C.higherCoeffTop N c a+a*u

private noncomputable def higherCoeffBuffer {D : ℕ} (C : PowerContext 0 D) (c u : O) : O :=
  if C.floor=0 ∧ u=0 then scaleTail c else 0

private noncomputable def higherCoeffContextBuffered {D : ℕ} (C : PowerContext 0 D) (N : ℕ) (c u a : O) : O :=
  higherCoeffContextSource C N c u a+higherCoeffBuffer C c u

private theorem higher_coeff_context_extend {d D : ℕ} (C : PowerContext (d+1) D) (N : ℕ) (c q a : O) :
    (C.extend q).higherCoeffTop N c a=C.higherCoeffTop N c a+nestedPower a d*q := by
  simp only [PowerContext.higherCoeffTop,PowerContext.prefix,add_assoc]

private theorem higher_coeff_base_le {a c : O} (N : ℕ) (cp : 0<c) :
    higherOmegaPower a N≤higherOmegaPower a N*c := by
  simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (higherOmegaPower a N)

private theorem higher_coeff_marker_room {a c : O} (N : ℕ) (np : N≠0)
    (ea : (ω : O)^a=a) (hc : 1<c) :
    higherOmegaPowerEnd a N≤higherOmegaPower a N*c := by
  have c2 : (1:O)+1≤c := Order.succ_eq_add_one (1:O) ▸ Order.succ_le_of_lt hc
  simp only [higherOmegaPowerEnd,np,if_false]
  calc
    higherOmegaPower a N+a ≤ higherOmegaPower a N+higherOmegaPower a N :=
      add_le_add_right (epsilon_lt_higherOmegaPower ea N).le _
    _ = higherOmegaPower a N*(1+1) := by rw [mul_add,mul_one]
    _ ≤ higherOmegaPower a N*c := mul_le_mul_right c2 _

private theorem higher_coeff_buffer_le {D : ℕ} (C : PowerContext 0 D) (c u : O) :
    higherCoeffBuffer C c u≤c := by
  unfold higherCoeffBuffer
  split
  · exact scaleTail_le c
  · exact zero_le

private theorem higher_coeff_scale_room {D : ℕ} (C : PowerContext 0 D) (N : ℕ) {a c u : O}
    (ea : (ω : O)^a=a) (ca : c<a) :
    higherOmegaPower a N*c+scaleTail c≤higherCoeffContextBuffered C N c u a := by
  by_cases empty : C.floor=0 ∧ u=0
  · simp only [higherCoeffContextBuffered,higherCoeffContextSource,higherCoeffBuffer,
      PowerContext.higherCoeffTop,if_pos empty,C.prefix_eq_zero empty.1,empty.1,empty.2,true_and,if_true,mul_zero,add_zero]
    rfl
  · simp only [higherCoeffContextBuffered,higherCoeffContextSource,higherCoeffBuffer,
      PowerContext.higherCoeffTop,if_neg empty,add_zero,add_assoc]
    apply add_le_add_right
    have cl := (scaleTail_le c).trans ca.le
    by_cases un : u=0
    · have Cn : C.floor≠0 := fun e=>empty ⟨e,un⟩
      exact cl.trans (le_self_add.trans ((prefix_sentinel_room C ea Cn).trans le_self_add))
    · have h : a≤a*u := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero un)) a
      exact cl.trans (h.trans le_add_self)

private theorem higher_coeff_context_source_chart (hR : presents (·≤1) true R) {D N : ℕ} (np : N≠0)
    (C : PowerContext 0 D) {c : O} (cp : 0<c) (wide : 1<c ∨ C.floor≠0) :
    SourceOffsetChart R (max c C.floor) (higherCoeffContextSource C N c) (higherCoeffContextBuffered C N c) := by
  have cpos := cp
  have B {a : O} (ea : (ω : O)^a=a) : a≤higherOmegaPower a N*c :=
    (epsilon_lt_higherOmegaPower ea N).le.trans (higher_coeff_base_le N cpos)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (B ea).trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    exact (B ea).trans (le_self_add.trans (le_self_add.trans le_self_add))
  · intro a u ea fa _
    by_cases empty : C.floor=0 ∧ u=0
    · simp only [higherCoeffContextBuffered,higherCoeffContextSource,higherCoeffBuffer,
        PowerContext.higherCoeffTop,if_pos empty,C.prefix_eq_zero empty.1,empty.1,empty.2,true_and,if_true,mul_zero,add_zero]
      have hc : 1<c := wide.resolve_right (fun h=>h empty.1)
      exact higherOmegaPower_coefficient_buffer_iff hR ea hc ((le_max_left _ _).trans_lt fa) N
    · simp only [higherCoeffContextBuffered,higherCoeffBuffer,if_neg empty,add_zero]
  · intro a u ea fa _
    have sm := (higher_coeff_buffer_le C c u).trans_lt ((le_max_left _ _).trans_lt fa)
    have ab : higherCoeffBuffer C c u+a=a := by
      have H : higherCoeffBuffer C c u+(ω:O)^a=(ω:O)^a := add_omega0_opow (by rwa [ea])
      simpa only [ea] using H
    simp only [higherCoeffContextBuffered,higherCoeffContextSource,add_assoc,ab,mul_add,mul_one]
  · intro a u r ea fa ra
    have eq : max (max C.floor u) c=max (max c C.floor) u := by
      rw [max_comm _ c,max_assoc]
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have E (b : O) : higherOmegaPolynomialTop N c (fun z=>C.prefix z+z*u) (higherCoeffBuffer C c u) b =
        higherCoeffContextBuffered C N c u b := by
      simp only [higherOmegaPolynomialTop,higherCoeffContextBuffered,higherCoeffContextSource,
        PowerContext.higherCoeffTop,add_assoc]
    have room : higherOmegaPowerEnd a N≤higherCoeffContextBuffered C N c u a := by
      rcases wide with hc|Cf
      · exact (higher_coeff_marker_room N np ea hc).trans (le_self_add.trans (le_self_add.trans le_self_add))
      · have low : a≤C.prefix a := le_self_add.trans (prefix_sentinel_room C ea Cf)
        rw [higherOmegaPowerEnd,if_neg np,higherCoeffContextBuffered,higherCoeffContextSource,PowerContext.higherCoeffTop]
        exact (add_le_add (higher_coeff_base_le N cp) low).trans (le_self_add.trans le_self_add)
    have H := higher_omega_polynomial_succ_iff hR N trace ea (eq.symm ▸ fa) cpos
      ((higher_coeff_buffer_le C c u).trans (le_max_right _ _))
      (E a ▸ room) (E a ▸ higher_coeff_scale_room C N ea
        ((le_max_left c C.floor).trans_lt ((le_max_left _ _).trans_lt fa))) ra
    simpa only [eq,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.higherCoeffCarry (hR : presents (·≤1) true R) {N : ℕ} (np : N≠0) {c : O} (cp : 0<c) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) → (c=1 → C.floor=0 → start=0) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max c C.floor<a →
        (R 1 a (C.higherCoeffTop N c a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max c C.floor<a →
        (R 1 a (C.higherCoeffTop N c a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st empty eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.higherCoeffTop N c a+a*a) ↔ diagonal f a=a
    by_cases wide : 1<c ∨ C.floor≠0
    · have H := (higher_coeff_context_source_chart hR np C cp wide).phase hR hf.normal st eps
        (fun {b} eb fb=>by simpa only [higherCoeffContextSource,mul_zero,add_zero] using base eb fb)
        a a ea fa le_rfl
      simpa only [higherCoeffContextSource,epsilon_shift ea st,range_self_diagonal hf] using H
    · push_neg at wide
      obtain ⟨c1,Cz⟩ := wide
      have same : c=1 := le_antisymm c1 (Order.one_le_iff_pos.mpr cp)
      subst c
      obtain rfl : start=0 := empty rfl Cz
      have eq (b : O) : C.higherCoeffTop N 1 b=higherOmegaPower b N := by
        simp only [PowerContext.higherCoeffTop,C.prefix_eq_zero Cz,mul_one,add_zero]
      have H := higherOmega_source_phase hR np hf
        (fun i=>by simpa only [zero_add,veblenWith_zero] using eps 0 i)
        (fun {b} eb=>by
          have H := base eb (by simp only [Cz,max_eq_left zero_le]; exact one_lt_omega0.trans (omega_lt_of_epsilon eb))
          simpa only [eq,veblenWith_zero] using H) ea (u:=a) le_rfl
      rw [range_self_diagonal hf,higherOmegaSourceTop,one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at H
      rwa [eq]
  | succ n ih =>
    intro D C f hf start st empty eps base a ea fa
    let Y (u b : O) := C.higherCoeffTop N c b+nestedPower b n*u
    have seed : ∀ {b : O}, (ω : O)^b=b → max c C.floor<b → (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).higherCoeffTop N c x=C.higherCoeffTop N c x := by
        rw [higher_coeff_context_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st (fun c1 H=>empty c1 (F ▸ H)) eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {b : O}, (ω : O)^b=b → max c C.floor<b → v<b →
          (R 1 b (Y v b) ↔ coefficientTest (Sd n) f v b)) →
        ∀ {b : O}, (ω : O)^b=b → max c C.floor<b → v<b →
          (R 1 b (Y (v+1) b) ↔ Sd n (Lv (Sd n) f v) b=b) := by
      intro v vp bv b eb fb vb
      have F : max c (C.extend v).floor=max (max c C.floor) v := by
        change max c (max C.floor v)=_
        rw [max_assoc]
      have E (x : O) : (C.extend v).higherCoeffTop N c x=Y v x := higher_coeff_context_extend C N c v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift
        (fun _ z=>False.elim (vp.not_ge ((le_max_right C.floor v).trans_eq z)))
        (generic_coefficient_stage_eps n hf v)
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          rw [E]
          exact (bv ex fx.1 fx.2).trans (generic_coefficient_range n hf v x))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart_schema hR
      (fun q=>(epsilonBase_Lv n hf q).normal)
      (fun j _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf j))
      (floor:=max c C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>((epsilon_lt_higherOmegaPower eb N).le.trans
        (higher_coeff_base_le N cp)).trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.higherCoeffCarry
