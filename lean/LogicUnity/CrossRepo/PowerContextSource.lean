import LogicUnity.CrossRepo.PowerTailSyntax

/-! Source phases inside any finite polynomial context. With one
leading power, a nonzero lower coefficient supplies room for the last
partner endpoint; otherwise use the separate first-power source phase. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def PowerContext.sourceTop {D : ℕ} (C : PowerContext 0 D) (c u a : O) : O :=
  C.top c a+a*u

noncomputable def PowerContext.shift {D : ℕ} (C : PowerContext 0 D) (c u : O) : O :=
  if C.floor=0 ∧ u=0 then scaleTail c else 0

noncomputable def PowerContext.sourceBuffered {D : ℕ} (C : PowerContext 0 D) (c u a : O) : O :=
  C.sourceTop c u a+C.shift c u

private theorem shift_le {D : ℕ} (C : PowerContext 0 D) (c u : O) : C.shift c u≤c := by
  unfold PowerContext.shift
  split
  · exact scaleTail_le c
  · exact zero_le

private theorem context_source_room {D : ℕ} (C : PowerContext 0 D) {a c u : O}
    (ea : (ω : O)^a=a) (ca : c<a) :
    scaleTail c≤C.prefix a+a*u+C.shift c u := by
  by_cases z : C.floor=0 ∧ u=0
  · simp [PowerContext.shift,z,PowerContext.prefix_eq_zero C z.1,z.2]
  · have lo : a≤C.prefix a+a*u := by
      by_cases er : C.floor=0
      · have up : 0<u := pos_of_ne_zero (fun uz=>z ⟨er,uz⟩)
        have h := mul_le_mul_right (Order.one_le_iff_pos.mpr up) a
        rw [mul_one] at h
        exact h.trans le_add_self
      · exact (C.prefix_large er ea).trans le_self_add
    exact (scaleTail_le c).trans (ca.le.trans (lo.trans le_self_add))

private theorem context_endpoint_room {D : ℕ} (C : PowerContext 0 D)
    {a c u : O} (ea : (ω : O)^a=a) (cp : 0<c) (room : 1<c ∨ C.floor≠0) :
    nestedPower a D+a≤C.sourceBuffered c u a := by
  rcases room with wide|nonzero
  · exact (nested_grown_coeff_lower ea wide D).trans (le_self_add.trans (le_self_add.trans le_self_add))
  · have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a D)
    rw [mul_one] at B
    have first := add_le_add B (C.prefix_large nonzero ea)
    exact first.trans (le_self_add.trans le_self_add)

theorem PowerContext.source_chart (hR : presents (· ≤ 1) true R) {D : ℕ}
    (C : PowerContext 0 D) {c : O} (cp : 0<c) (room : 1<c ∨ C.floor≠0) :
    SourceOffsetChart R (max c C.floor) (C.sourceTop c) (C.sourceBuffered c) := by
  refine ⟨?_,fun ea _ _=>(C.top_lower ea cp).trans le_self_add,?_,?_,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right (C.top c a)).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea _ _
    exact (C.top_lower ea cp).trans (le_self_add.trans le_self_add)
  · intro a u ea fa _
    by_cases z : C.floor=0 ∧ u=0
    · have hc := room.resolve_right (fun h=>h z.1)
      simpa [PowerContext.sourceBuffered,PowerContext.sourceTop,PowerContext.top,
        PowerContext.shift,z,C.prefix_eq_zero z.1,z.2] using
        nested_coeff_buffer_iff hR ea hc ((le_max_left _ _).trans_lt fa) D
    · simp [PowerContext.sourceBuffered,PowerContext.shift,z]
  · intro a u ea fa _
    have ba := (shift_le C c u).trans_lt ((le_max_left c C.floor).trans_lt fa)
    have e : C.shift c u+a=a := by
      rw [←ea]
      exact add_omega0_opow (ea.symm ▸ ba)
    simp only [PowerContext.sourceBuffered,PowerContext.sourceTop,mul_add,mul_one,add_assoc]
    rw [e]
  · intro a u r ea fa ra
    have trace := PowerTail.protected hR (C.plug (.source u))
    have P : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have eq : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [eq,C.plug_floor] at trace
    have T := protected_coefficient_succ_of_room hR P cp (shift_le C c u)
      (fun eb fb=>context_source_room C eb ((le_max_left _ _).trans_lt fb))
      ea (by simpa only [max_assoc] using fa) ra
      (by
        simpa only [protectedCoeffTop,PowerContext.sourceBuffered,PowerContext.sourceTop,PowerContext.top,add_assoc] using
          context_endpoint_room C (u:=u) ea cp room)
    simpa only [protectedCoeffTop, PowerContext.sourceBuffered,PowerContext.sourceTop,
      PowerContext.top,add_assoc,max_assoc] using T

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.source_chart
