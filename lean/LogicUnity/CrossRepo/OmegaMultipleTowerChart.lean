import LogicUnity.CrossRepo.RelativeProtectedFiniteTail
import LogicUnity.CrossRepo.ProtectedOmegaMultipleTower
import LogicUnity.CrossRepo.OriginalScaledMultipleBands

/-! An outer omega-multiple marker stays fixed while proper
coefficients of the double-omega successor tower are carried.
At least one held coefficient is positive, supplying room for
the exact outgoing marker of the outer power. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

def OmegaMultipleTowerHasRoom (cs : List O) (c w : O) : Prop :=
  0<SuccessorTowerStack.floor cs ∨ 0<c ∨ 0<w

theorem OmegaMultipleTowerHasRoom.snoc {cs : List O} {c w : O}
    (h : OmegaMultipleTowerHasRoom cs c w) (t : O) :
    OmegaMultipleTowerHasRoom (cs++[t]) c w := by
  unfold OmegaMultipleTowerHasRoom at h ⊢
  rw [SuccessorTowerStack.floor_snoc]
  exact h.imp (fun h=>h.trans_le (le_max_left _ _)) id

private theorem stack_source_lt (cs : List O) (i : ℕ) {a : O}
    (ea : (ω:O)^a=a) (nz : 0<SuccessorTowerStack.floor cs) :
    a<SuccessorTowerStack.eval i cs a := by
  induction cs with
  | nil=>exact (lt_irrefl _ nz).elim
  | cons w cs ih=>
    rcases eq_zero_or_pos w with rfl|wp
    · have c : 0<SuccessorTowerStack.floor cs := by
        simpa only [SuccessorTowerStack.floor,max_eq_right zero_le] using nz
      simpa only [SuccessorTowerStack.eval,nextExponentScalar,mul_zero,zero_add] using ih c
    · exact (nextExponentScalar_low ea wp).trans_le le_self_add

noncomputable def omegaMultipleTowerBand (k : ℕ) (q : O) (cs : List O) (c w a : O) : O :=
  omegaMultiplePower a k*q+SuccessorTowerStack.eval 0 cs a+doubleOmegaScalar c a+omegaMultiplePower a 2*w

theorem omegaMultipleTowerBand_low {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) (cs : List O) (c w : O)
    {a : O} (ea : (ω:O)^a=a) : a≤omegaMultipleTowerBand k q cs c w a :=
  ((omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans (scale_multiple_base_le k qp)).trans
    (le_self_add.trans (le_self_add.trans le_self_add))

private theorem omega_multiple_tower_room {cs : List O} {c w a : O} (ea : (ω:O)^a=a)
    (h : OmegaMultipleTowerHasRoom cs c w) (v : O) :
    a+1≤SuccessorTowerStack.eval 0 cs a+(doubleOmegaScalar c a+(omegaMultiplePower a 2*w+v)) := by
  rw [←Order.succ_eq_add_one]
  apply Order.succ_le_of_lt
  rcases h with cs|cp|wp
  · exact (stack_source_lt _ 0 ea cs).trans_le le_self_add
  · have A : doubleOmegaAnchor a≤doubleOmegaScalar c a := by
      simpa only [doubleOmegaScalar,mul_one] using
        mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (doubleOmegaAnchor a)
    exact (show a<doubleOmegaAnchor a from epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1).trans_le (A.trans (le_self_add.trans le_add_self))
  · have A := scale_multiple_base_le (a:=a) 2 wp
    exact (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ))).trans_le
      (A.trans (le_self_add.trans (le_add_self.trans le_add_self)))

theorem omega_multiple_tower_power_chart (hR : presents (·≤1) true R) {k N : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    (cs : List O) (c w : O) (room : OmegaMultipleTowerHasRoom cs c w) (p : OmegaPolynomial N) :
    HasRelativePowerChart R (max (max (max (max q (SuccessorTowerStack.floor cs)) c) w) p.floor)
      (fun a=>omegaMultipleTowerBand k q cs c w a+p.eval a) := by
  intro D C
  let A (a : O) := omegaMultipleTowerBand k q cs c w a+p.eval a
  let S := C.relativePowerSource A
  have L {a : O} (ea : (ω:O)^a=a) (u : O) : a≤S u a :=
    (omegaMultipleTowerBand_low kp qp cs c w ea).trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  refine ⟨S,?_,fun ea _ u=>L ea u,fun ea _ _=>L ea _,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea _ _
    simp only [S,A,PowerContext.relativePowerSource,add_assoc,mul_add,mul_one]
  · intro a u r ea fa ra
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have V : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [V,C.plug_floor] at P
    have T := (((p.protect hR trace).prepend_second_power hR w).prepend_anchor hR c).toTower
    have T' := SuccessorTowerStack.protect hR cs 0 T
    have f : max q (max (SuccessorTowerStack.floor cs) (max c (max w (max p.floor (max C.floor u)))))<a := by
      simpa only [max_assoc] using fa
    have H := omega_scaled_multiple_tower_short_succ hR kp (by omega : 2≤0+cs.length+2) qp T' ea f ra
      (omega_multiple_tower_room ea room (p.eval a+(C.prefix a+a*u)))
    simpa only [S,A,PowerContext.relativePowerSource,PowerContext.relativePowerTop,omegaMultipleTowerBand,
      max_assoc,add_assoc] using H

theorem omega_multiple_tower_band_seed (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    (cs : List O) (c w : O) (room : OmegaMultipleTowerHasRoom cs c w) :
    HasRelativeAnchoredUpperCarry R (omegaMultipleTowerBand k q cs c w)
      (max (max (max q (SuccessorTowerStack.floor cs)) c) w) 0 := by
  intro bs f hf fe base a ea ca
  let p := UpperBand.polynomial 0 bs
  have F : p.floor=UpperBand.floor bs := UpperBand.polynomial_floor _ _
  have H := relative_power_chart_omega_tail hR
    (fun {x} ex=>(omegaMultipleTowerBand_low kp qp cs c w ex).trans le_self_add)
    (omega_multiple_tower_power_chart hR kp qp cs c w room p) hf fe
    (fun {x} ex fx=>base ex (by rwa [←F])) ea (by rwa [F])
  simpa only [omegaMultipleTowerBand,p,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
    finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H

theorem omega_multiple_tower_band_whole (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    (cs : List O) (c w : O) (room : OmegaMultipleTowerHasRoom cs c w)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → max (max (max q (SuccessorTowerStack.floor cs)) c) w<a →
      (R 1 a (omegaMultipleTowerBand k q cs c w a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max (max (max q (SuccessorTowerStack.floor cs)) c) w<a) :
    R 1 a (omegaMultipleTowerBand k q cs c w a+omegaMultiplePower a 2) ↔
      a∈Set.range (anchoredDoubleOmegaRange f) := by
  have H := relative_anchored_double_omega_power hR (omegaMultipleTowerBand_low kp qp cs c w)
    (omega_multiple_tower_band_seed hR kp qp cs c w room) hf fe base ea ca
  simpa only [omegaMultiplePower,Nat.cast_two] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_multiple_tower_band_whole
