import LogicUnity.CrossRepo.OmegaMultipleScaledOffsets
import LogicUnity.CrossRepo.OmegaMultiplePolynomialTail

/-! Finite carries under a scaled omega-multiple base with any
finite protected polynomial below it. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.omegaScaledTop {d D N k : ℕ}
    (C : PowerContext d D) (p : OmegaPolynomial N) (c a : O) : O :=
  omegaMultiplePower a k*c+p.eval a+C.prefix a

private noncomputable def scaledSource {D N k : ℕ}
    (C : PowerContext 0 D) (p : OmegaPolynomial N) (c u a : O) : O :=
  C.omegaScaledTop (k:=k) p c a+a*u

private noncomputable def scaledBuffer {D N : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N)
    (c u : O) : O :=
  if p.floor=0 ∧ C.floor=0 ∧ u=0 then scaleTail c else 0

private noncomputable def scaledBuffered {D N k : ℕ}
    (C : PowerContext 0 D) (p : OmegaPolynomial N) (c u a : O) : O :=
  scaledSource (k:=k) C p c u a+scaledBuffer C p c u

private theorem buf_le {D N : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N) (c u : O) :
    scaledBuffer C p c u≤c := by
  unfold scaledBuffer
  split
  · exact scaleTail_le c
  · exact zero_le

private theorem scaled_extend {d D N k : ℕ} (C : PowerContext (d+1) D) (p : OmegaPolynomial N)
    (c q a : O) :
    (C.extend q).omegaScaledTop (k:=k) p c a=C.omegaScaledTop (k:=k) p c a+nestedPower a d*q := by
  simp only [PowerContext.omegaScaledTop,PowerContext.prefix,add_assoc]

private theorem scaled_base_le {a c : O} (k : ℕ) (cp : 0<c) :
    omegaMultiplePower a k≤omegaMultiplePower a k*c := by
  simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (omegaMultiplePower a k)

private theorem scaled_marker_room {a c : O} (ea : (ω:O)^a=a)
    {k : ℕ} (kp : 2≤k) (hc : 1<c) :
    omegaMultipleEnd a k≤omegaMultiplePower a k*c := by
  have c2 : (1:O)+1≤c := Order.succ_eq_add_one (1:O) ▸ Order.succ_le_of_lt hc
  have A : a+1≤omegaMultiplePower a k := by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (omegaMultiplePower_gt_source ea (by omega : 0<k))
  calc
    omegaMultipleEnd a k ≤ omegaMultiplePower a k+omegaMultiplePower a k := add_le_add_right A _
    _ = omegaMultiplePower a k*(1+1) := by rw [mul_add,mul_one]
    _ ≤ omegaMultiplePower a k*c := mul_le_mul_right c2 _

private theorem scaled_lower_room {D N : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N)
    {a : O} (ea : (ω:O)^a=a) (wide : p.floor≠0 ∨ C.floor≠0) :
    a+1≤p.eval a+C.prefix a := by
  rcases wide with pz|Cz
  · have L := Order.succ_le_of_lt (p.source_lt_eval_of_floor ea pz)
    rw [Order.succ_eq_add_one] at L
    exact L.trans le_self_add
  · exact (prefix_sentinel_room C ea Cz).trans le_add_self

private theorem scaled_cap_room {D N k : ℕ} (C : PowerContext 0 D) (p : OmegaPolynomial N)
    {a c u : O} (ea : (ω:O)^a=a) (ca : c<a) :
    omegaMultiplePower a k*c+scaleTail c≤scaledBuffered (k:=k) C p c u a := by
  by_cases empty : p.floor=0 ∧ C.floor=0 ∧ u=0
  · simp only [scaledBuffered,scaledSource,PowerContext.omegaScaledTop,scaledBuffer,
      empty.1,empty.2.1,empty.2.2,and_true,if_true,
      p.eval_eq_zero_of_floor a empty.1,C.prefix_eq_zero empty.2.1,mul_zero,add_zero,le_refl]
  · rw [scaledBuffered,scaledBuffer,if_neg empty,add_zero]
    simp only [scaledSource,PowerContext.omegaScaledTop,add_assoc]
    apply add_le_add_right
    have cl := (scaleTail_le c).trans ca.le
    by_cases U : u=0
    · have wide : p.floor≠0 ∨ C.floor≠0 := by
        by_contra! h
        exact empty ⟨h.1,h.2,U⟩
      have R := scaled_lower_room C p ea wide
      rw [U,mul_zero,add_zero]
      exact cl.trans (le_self_add.trans R)
    · have L : a≤a*u := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero U)) a
      exact cl.trans (L.trans (le_add_self.trans le_add_self))

private theorem scaled_source_chart (hR : presents (·≤1) true R) {D N k : ℕ}
    (C : PowerContext 0 D) (p : OmegaPolynomial N) (kp : 2≤k) {c : O} (cp : 0<c)
    (wide : 1<c ∨ p.floor≠0 ∨ C.floor≠0) :
    SourceOffsetChart R (max c (max p.floor C.floor)) (scaledSource (k:=k) C p c)
      (scaledBuffered (k:=k) C p c) := by
  have lb {a : O} (ea : (ω:O)^a=a) : a≤omegaMultiplePower a k*c :=
    (omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans (scaled_base_le k cp)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (lb ea).trans (le_self_add.trans (le_self_add.trans le_self_add))
  · intro a u ea _ _
    exact (lb ea).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  · intro a u ea fa _
    by_cases empty : p.floor=0 ∧ C.floor=0 ∧ u=0
    · have hc : 1<c := wide.resolve_right (fun h=>h.elim (fun e=>e empty.1) (fun e=>e empty.2.1))
      simp only [scaledBuffered,scaledBuffer,scaledSource,PowerContext.omegaScaledTop,empty.1,empty.2.1,empty.2.2,and_true,if_true,
        p.eval_eq_zero_of_floor a empty.1,C.prefix_eq_zero empty.2.1,mul_zero,add_zero]
      exact omegaMultiple_coefficient_buffer_iff hR ea hc ((le_max_left _ _).trans_lt fa) (by omega : 0<k)
    · simp only [scaledBuffered,scaledBuffer,if_neg empty,add_zero]
  · intro a u ea fa _
    have low := (buf_le C p c u).trans_lt ((le_max_left _ _).trans_lt fa)
    have drop : scaledBuffer C p c u+a=a := by
      have R : scaledBuffer C p c u+(ω:O)^a=(ω:O)^a := add_omega0_opow (by rwa [ea])
      simpa only [ea] using R
    simp only [scaledBuffered,scaledSource,add_assoc,drop,mul_add,mul_one]
  · intro a u r ea fa ra
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b; exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    have lower := p.protect hR trace
    have E (x : O) : omegaMultipleScaledTop k c (fun b=>p.eval b+(C.prefix b+b*u)) (scaledBuffer C p c u) x=
        scaledBuffered (k:=k) C p c u x := by
      simp only [omegaMultipleScaledTop,scaledBuffered,scaledSource,PowerContext.omegaScaledTop,add_assoc]
    have caps : omegaMultipleEnd a k≤scaledBuffered (k:=k) C p c u a := by
      rcases wide with hc|wide
      · exact (scaled_marker_room ea kp hc).trans (le_self_add.trans (le_self_add.trans
          (le_self_add.trans le_self_add)))
      · have R := scaled_lower_room C p ea wide
        simp only [omegaMultipleEnd,scaledBuffered,scaledSource,PowerContext.omegaScaledTop]
        rw [add_assoc (omegaMultiplePower a k*c) (p.eval a) (C.prefix a)]
        exact (add_le_add (scaled_base_le k cp) R).trans (le_self_add.trans le_self_add)
    have bound : scaledBuffer C p c u≤max (max p.floor (max C.floor u)) c :=
      (buf_le C p c u).trans (le_max_right _ _)
    have fa' : max (max p.floor (max C.floor u)) c<a := by
      simpa only [max_assoc,max_left_comm,max_comm] using fa
    have H := omega_multiple_scaled_succ_iff hR N kp lower ea fa' cp bound (E a ▸ caps)
      (E a ▸ scaled_cap_room (k:=k) C p ea ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt fa))) ra
    simpa only [max_assoc,max_left_comm,max_comm,E] using H

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.omegaMultipleScaledCarry (hR : presents (·≤1) true R)
    {N k : ℕ} (p : OmegaPolynomial N) (kp : 2≤k) {c : O} (cp : 0<c) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) → (c=1 → p.floor=0 → C.floor=0 → start=0) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max c p.floor) C.floor<a →
        (R 1 a (C.omegaScaledTop (k:=k) p c a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max c p.floor) C.floor<a →
        (R 1 a (C.omegaScaledTop (k:=k) p c a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st empty eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.omegaScaledTop (k:=k) p c a+a*a) ↔ diagonal f a=a
    by_cases wide : 1<c ∨ p.floor≠0 ∨ C.floor≠0
    · have H := (scaled_source_chart hR C p kp cp wide).phase hR hf.normal st eps
        (fun {b} eb fb=>by simpa only [scaledSource,mul_zero,add_zero] using base eb (by simpa only [max_assoc] using fb))
        a a ea (by simpa only [max_assoc] using fa) le_rfl
      simpa only [scaledSource,epsilon_shift ea st,range_self_diagonal hf] using H
    · push_neg at wide
      obtain ⟨c1,pz,Cz⟩ := wide
      have same : c=1 := le_antisymm c1 (Order.one_le_iff_pos.mpr cp)
      subst c
      obtain rfl : start=0 := empty rfl pz Cz
      have eq (b : O) : C.omegaScaledTop (k:=k) p 1 b=omegaMultiplePower b k := by
        simp only [PowerContext.omegaScaledTop,p.eval_eq_zero_of_floor b pz,C.prefix_eq_zero Cz,mul_one,add_zero]
      have H := omegaMultiple_source_phase hR (by omega : 0<k) hf
        (fun i=>by simpa only [zero_add,veblenWith_zero] using eps 0 i)
        (fun {b} eb=>by
          have H := base eb (by simp only [Cz,pz,max_eq_left zero_le]; exact one_lt_omega0.trans (omega_lt_of_epsilon eb))
          simpa only [eq,veblenWith_zero] using H) ea (u:=a) le_rfl
      rw [range_self_diagonal hf,omegaMultipleSourceTop,one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at H
      rwa [eq]
  | succ n ih =>
    intro D C f hf start st empty eps base a ea fa
    let Y (u b : O) := C.omegaScaledTop (k:=k) p c b+nestedPower b n*u
    have seed : ∀ {b : O}, (ω : O)^b=b → max (max c p.floor) C.floor<b → (R 1 b (Y 1 b) ↔ Sd n f b=b) := by
      intro b eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).omegaScaledTop (k:=k) p c x=C.omegaScaledTop (k:=k) p c x := by
        rw [scaled_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st (fun c1 pz H=>empty c1 pz (F ▸ H)) eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {b : O}, (ω : O)^b=b → max (max c p.floor) C.floor<b → v<b →
          (R 1 b (Y v b) ↔ coefficientTest (Sd n) f v b)) →
        ∀ {b : O}, (ω : O)^b=b → max (max c p.floor) C.floor<b → v<b →
          (R 1 b (Y (v+1) b) ↔ Sd n (Lv (Sd n) f v) b=b) := by
      intro v vp bv b eb fb vb
      have F : max (max c p.floor) (C.extend v).floor=max (max (max c p.floor) C.floor) v := by
        change max (max c p.floor) (max C.floor v)=_
        simp only [max_assoc]
      have E (x : O) : (C.extend v).omegaScaledTop (k:=k) p c x=Y v x := scaled_extend C p c v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift
        (fun _ _ z=>False.elim (vp.not_ge ((le_max_right C.floor v).trans_eq z)))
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
      (floor:=max (max c p.floor) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun eb _ _ _=>by
        dsimp only [Y,PowerContext.omegaScaledTop]
        exact ((omegaMultiplePower_gt_source eb (by omega : 0<k)).le.trans
          (scaled_base_le k cp)).trans (le_self_add.trans (le_self_add.trans le_self_add)))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.omegaMultipleScaledCarry
