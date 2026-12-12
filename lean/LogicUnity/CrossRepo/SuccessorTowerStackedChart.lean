import LogicUnity.CrossRepo.SuccessorTowerStack
import LogicUnity.CrossRepo.NextExponentScalarChart

/-! The same source chart works underneath an arbitrary finite stack
of proper old power coefficients. Stack depth is checked once. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

def TowerFrontAdmits (q : O) (cs : List O) : Prop :=
  1<q ∨ 0<SuccessorTowerStack.floor cs

theorem TowerFrontAdmits.snoc {q : O} {cs : List O} (A : TowerFrontAdmits q cs) (c : O) :
    TowerFrontAdmits q (cs++[c]) := by
  unfold TowerFrontAdmits at A ⊢
  rw [SuccessorTowerStack.floor_snoc]
  exact A.imp id (fun h=>h.trans_le (le_max_left _ _))

noncomputable def PowerContext.towerDoubleCoeffTop {d D N : ℕ} (C : PowerContext d D)
    (j : ℕ) (q : O) (cs : List O) (c w : O) (p : OmegaPolynomial N) (a : O) : O :=
  nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+C.prefix a

private noncomputable def towerDoubleCoeffSource {D N : ℕ} (C : PowerContext 0 D)
    (j : ℕ) (q : O) (cs : List O) (c w : O) (p : OmegaPolynomial N) (u a : O) : O :=
  C.towerDoubleCoeffTop j q cs c w p a+a*u

private noncomputable def towerDoubleCoeffBuffer {D N : ℕ} (C : PowerContext 0 D)
    (q : O) (cs : List O) (c w : O) (p : OmegaPolynomial N) (u : O) : O :=
  if SuccessorTowerStack.floor cs=0 ∧ c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0 then scaleTail q else 0

private noncomputable def towerDoubleCoeffBuffered {D N : ℕ} (C : PowerContext 0 D)
    (j : ℕ) (q : O) (cs : List O) (c w : O) (p : OmegaPolynomial N) (u a : O) : O :=
  towerDoubleCoeffSource C j q cs c w p u a+towerDoubleCoeffBuffer C q cs c w p u

private theorem tower_double_coeff_extend {d D N : ℕ} (C : PowerContext (d+1) D)
    (j : ℕ) (q : O) (cs : List O) (c w : O) (p : OmegaPolynomial N) (z a : O) :
    (C.extend z).towerDoubleCoeffTop j q cs c w p a=C.towerDoubleCoeffTop j q cs c w p a+nestedPower a d*z := by
  simp only [PowerContext.towerDoubleCoeffTop,PowerContext.prefix,add_assoc]

private theorem tower_double_tail_room {D N : ℕ} (C : PowerContext 0 D) (cs : List O)
    (c w : O) (p : OmegaPolynomial N) {a u : O} (ea : (ω:O)^a=a)
    (nonzero : ¬(SuccessorTowerStack.floor cs=0 ∧ c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0)) :
    a≤SuccessorTowerStack.eval 0 cs a+
      (doubleOmegaScalar c a+(omegaMultiplePower a 2*w+(p.eval a+(C.prefix a+a*u)))) := by
  by_cases z : SuccessorTowerStack.floor cs=0
  · exact (next_double_tail_room C c w p ea (fun h=>nonzero ⟨z,h⟩)).trans le_add_self
  · exact (SuccessorTowerStack.source_le_eval_of_floor cs 0 ea z).trans le_self_add

private theorem tower_double_coeff_source_chart (hR : presents (·≤1) true R) {D N : ℕ}
    (C : PowerContext 0 D) {j : ℕ} (ji : 2≤j) {q : O} (qp : 0<q)
    (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c w : O) (p : OmegaPolynomial N) :
    SourceOffsetChart R (max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor)
      (towerDoubleCoeffSource C j q cs c w p) (towerDoubleCoeffBuffered C j q cs c w p) := by
  have L {a : O} (ea : (ω:O)^a=a) (u : O) : a≤towerDoubleCoeffSource C j q cs c w p u a :=
    (nextExponentScalar_low (j:=j) ea qp).le.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))))
  have cap {a : O} (h : max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor<a) : q<a :=
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt
      ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h))))
  have E (u a : O) (z : SuccessorTowerStack.floor cs=0 ∧ c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0) :
      towerDoubleCoeffSource C j q cs c w p u a=nextExponentScalar j q a := by
    rcases z with ⟨cz,e1,e2,e3,e4,e5⟩
    simp only [towerDoubleCoeffSource,PowerContext.towerDoubleCoeffTop,e1,e2,e5,
      SuccessorTowerStack.eval_zero_of_floor cs 0 a cz,p.eval_eq_zero_of_floor a e3,
      C.prefix_eq_zero e4,doubleOmegaScalar,mul_zero,add_zero]
  refine ⟨?_,fun ea _ u=>L ea u,fun ea _ _=>(L ea _).trans le_self_add,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea fa _
    by_cases z : SuccessorTowerStack.floor cs=0 ∧ c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0
    · have q1 : 1<q := ad.resolve_right (fun h=>h.ne' z.1)
      simpa only [towerDoubleCoeffBuffered,towerDoubleCoeffBuffer,if_pos z,E u a z] using
        nextExponentScalar_buffer_iff (j:=j) hR ea q1 (cap fa)
    · simp only [towerDoubleCoeffBuffered,towerDoubleCoeffBuffer,if_neg z,add_zero]
  · intro a u ea fa _
    have sl : towerDoubleCoeffBuffer C q cs c w p u≤q := by
      unfold towerDoubleCoeffBuffer
      split
      · exact scaleTail_le q
      · exact zero_le
    have Z : towerDoubleCoeffBuffer C q cs c w p u+a=a := by
      have H : towerDoubleCoeffBuffer C q cs c w p u+(ω:O)^a=(ω:O)^a :=
        add_omega0_opow (by rw [ea]; exact sl.trans_lt (cap fa))
      simpa only [ea] using H
    simp only [towerDoubleCoeffBuffered,towerDoubleCoeffSource,add_assoc,Z,mul_add,mul_one]
  · intro a u r ea fa ra
    by_cases z : SuccessorTowerStack.floor cs=0 ∧ c=0 ∧ w=0 ∧ p.floor=0 ∧ C.floor=0 ∧ u=0
    · have q1 : 1<q := ad.resolve_right (fun h=>h.ne' z.1)
      have F : max (max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor) u=q := by
        rcases z with ⟨z0,z1,z2,z3,z4,z5⟩
        simp only [z0,z1,z2,z3,z4,z5,max_eq_left zero_le]
      simpa only [towerDoubleCoeffBuffered,towerDoubleCoeffBuffer,if_pos z,E u _ z,F] using
        tower_scalar_buffered_step hR ji q1 ea (F ▸ fa) ra
    · have P := PowerTail.protected hR (C.plug (.source u))
      have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
        have V : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
          funext b
          exact C.plug_eval _ b
        rwa [V,C.plug_floor] at P
      have T := (((p.protect hR trace).prepend_second_power hR w).prepend_anchor hR c).toTower
      have W := (SuccessorTowerStack.protect hR cs 0 T).weaken (by simpa only [Nat.zero_add] using cj)
      have fb : max q (max (SuccessorTowerStack.floor cs) (max c (max w (max p.floor (max C.floor u)))))<a := by
        simpa only [max_assoc] using fa
      have room {b : O} (eb : (ω:O)^b=b)
          (f : max q (max (SuccessorTowerStack.floor cs) (max c (max w (max p.floor (max C.floor u)))))<b) :
          scaleTail q≤SuccessorTowerStack.eval 0 cs b+
            (doubleOmegaScalar c b+(omegaMultiplePower b 2*w+(p.eval b+(C.prefix b+b*u)))) :=
        ((scaleTail_le q).trans ((le_max_left _ _).trans_lt f).le).trans
          (tower_double_tail_room C cs c w p eb z)
      have K : multipleSuccessorPower a 2 j≤nextExponentScalar j q a := by
        simpa only [nextExponentScalar,mul_one] using
          mul_le_mul_right (Order.one_le_iff_pos.mpr qp) (multipleSuccessorPower a 2 j)
      have head := add_le_add K (tower_double_tail_room C cs c w p ea z)
      simpa only [towerDoubleCoeffBuffered,towerDoubleCoeffBuffer,if_neg z,add_zero,
        towerDoubleCoeffSource,PowerContext.towerDoubleCoeffTop,max_assoc,add_assoc] using
        tower_scalar_short_succ_of_room hR ji W qp room head ea fb ra

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.towerDoubleCoeffCarry (hR : presents (·≤1) true R)
    {N : ℕ} {j : ℕ} (ji : 2≤j) {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c w : O) (p : OmegaPolynomial N) (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor<a →
        (R 1 a (C.towerDoubleCoeffTop j q cs c w p a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor<a →
        (R 1 a (C.towerDoubleCoeffTop j q cs c w p a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.towerDoubleCoeffTop j q cs c w p a+a*a) ↔ diagonal f a=a
    have H := (tower_double_coeff_source_chart hR C ji qp cs cj ad c w p).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [towerDoubleCoeffSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [towerDoubleCoeffSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.towerDoubleCoeffTop j q cs c w p x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) (C.extend 0).floor=max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).towerDoubleCoeffTop j q cs c w p x=C.towerDoubleCoeffTop j q cs c w p x := by
        rw [tower_double_coeff_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) (C.extend v).floor=max (max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor) v := by
        simp only [PowerContext.floor,max_assoc]
      have E (x : O) : (C.extend v).towerDoubleCoeffTop j q cs c w p x=Y v x := tower_double_coeff_extend C j q cs c w p v x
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
      (floor:=max (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor) C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>((nextExponentScalar_low (j:=j) eb qp).le).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

theorem tower_double_coeff_poly_omega_tail (hR : presents (·≤1) true R) {N : ℕ} {j : ℕ} {q : O}
    (ji : 2≤j) (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c w : O) (p : OmegaPolynomial N) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω:O)^(f i)=f i)
    (baseH : ∀ {a : O}, (ω:O)^a=a → max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor<a →
      (R 1 a (nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a) ↔ a∈Set.range f)) {a : O}
    (ea : (ω:O)^a=a) (pa : max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor<a) :
    R 1 a (nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have eps (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]
      exact fe i
    · have E := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at E
      exact hf.epsilon _ E
  have finite (d : ℕ) : R 1 a (nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
    have K := PowerContext.towerDoubleCoeffCarry hR ji qp cs cj ad c w p d (PowerContext.hole d) hf
      (Or.inl (show (0:O)=0 from rfl)) eps
      (fun {x} ex low=>by
        rw [veblenWith_zero]
        simpa [PowerContext.towerDoubleCoeffTop,PowerContext.prefix] using baseH ex ((le_max_left _ _).trans_lt low))
      ea (by simpa [PowerContext.floor] using pa)
    simpa [PowerContext.towerDoubleCoeffTop,PowerContext.prefix] using K
  have lo : a≤nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w+p.eval a :=
    (nextExponentScalar_low (j:=j) ea qp).le.trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  exact (higher_omega_tail_boundary_from_finite hR ea lo finite).trans (omegaCarryRange_iff hf a).symm


noncomputable def towerSecondBand (j : ℕ) (q : O) (cs : List O) (c w a : O) : O :=
  nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w

theorem towerSecondBand_low (j : ℕ) {q : O} (qp : 0<q) (cs : List O) (c w : O) {a : O} (ea : (ω:O)^a=a) :
    a≤towerSecondBand j q cs c w a :=
  (nextExponentScalar_low (j:=j) ea qp).le.trans (le_self_add.trans (le_self_add.trans le_self_add))

theorem tower_second_band_seed (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j)
    {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c w : O) :
    HasRelativeAnchoredUpperCarry R (towerSecondBand j q cs c w) (max (max (max q (SuccessorTowerStack.floor cs)) c) w) 0 := by
  intro bs f hf fe base a ea ca
  let p := UpperBand.polynomial 0 bs
  have F : p.floor=UpperBand.floor bs := UpperBand.polynomial_floor _ _
  have H := tower_double_coeff_poly_omega_tail hR ji qp cs cj ad c w p hf fe
    (fun {x} ex fx=>base ex (by rwa [←F])) ea (by rwa [F])
  simpa only [towerSecondBand,p,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
    finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H

theorem tower_second_band_whole (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j)
    {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c w : O) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max (max (max q (SuccessorTowerStack.floor cs)) c) w<a →
      (R 1 a (towerSecondBand j q cs c w a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max (max (max q (SuccessorTowerStack.floor cs)) c) w<a) :
    R 1 a (towerSecondBand j q cs c w a+omegaMultiplePower a 2) ↔
      a∈Set.range (anchoredDoubleOmegaRange f) := by
  have H := relative_anchored_double_omega_power hR (towerSecondBand_low j qp cs c w)
    (tower_second_band_seed hR ji qp cs cj ad c w) hf fe base ea ca
  simpa only [omegaMultiplePower,Nat.cast_two] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.tower_second_band_whole
