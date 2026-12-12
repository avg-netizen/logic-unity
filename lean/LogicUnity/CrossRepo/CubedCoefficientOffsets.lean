import LogicUnity.CrossRepo.OrdinalCoefficientChart

/-! Source and square offsets above a transfinite leading cube
coefficient. The lower terms fit below a cube, and the bare leading
coefficient uses its exact power cap. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {f g : O→O}

noncomputable def cubedLower (v u a : O) : O := nestedPower a 0*v+a*u

noncomputable def cubedCoefficientTop (c v u a : O) : O :=
  nestedPower a 1*c+cubedLower v u a

noncomputable def cubedBuffer (c v u : O) : O :=
  if v=0 ∧ u=0 then scaleTail c else 0

noncomputable def cubedBufferedTop (c v u a : O) : O :=
  cubedCoefficientTop c v u a+cubedBuffer c v u

private theorem buffer_le (c v u : O) : cubedBuffer c v u≤c := by
  unfold cubedBuffer
  split
  · exact scaleTail_le c
  · exact zero_le

private theorem cubed_lower_room {a c v u : O} (ea : (ω : O)^a=a) (ca:c<a) :
    scaleTail c≤cubedLower v u a+cubedBuffer c v u := by
  by_cases vz : v=0
  · by_cases uz : u=0
    · simp [cubedLower,cubedBuffer,vz,uz]
    · have au : a≤a*u := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero uz)) a
      exact (scaleTail_le c).trans (ca.le.trans (au.trans (le_add_self.trans le_self_add)))
  · have av : a≤nestedPower a 0*v := (epsilon_lt_nestedPower ea 0).le.trans
      (by
        simpa only [mul_one] using
          mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero vz)) (nestedPower a 0))
    exact (scaleTail_le c).trans (ca.le.trans (av.trans (le_self_add.trans le_self_add)))

private theorem cubed_lower_tail (hR : presents (· ≤ 1) true R) (v u : O) :
    ProtectedPowerTail R 1 (max v u) (cubedLower v u) :=
  (ProtectedPowerTail.source hR 0 u).grow hR v

private theorem cubed_top_low {a c : O} (ea : (ω : O)^a=a) (hc : 1<c) (v u : O) :
    a≤cubedCoefficientTop c v u a :=
  (epsilon_lt_nestedPower ea 1).le.trans (le_self_add.trans
    ((nested_grown_coeff_lower ea hc 1).trans le_self_add))

theorem cubed_offset_chart (hR : presents (· ≤ 1) true R) {c : O}
    (hc : 1<c) (v : O) :
    SourceOffsetChart R (max c v) (cubedCoefficientTop c v) (cubedBufferedTop c v) := by
  refine ⟨?_,fun ea _ u=>cubed_top_low ea hc v u,?_,?_,?_,?_⟩
  · intro a ea
    simpa only [cubedCoefficientTop,cubedLower,Function.comp_def,add_assoc] using
      (isNormal_add_right (nestedPower a 1*c+nestedPower a 0*v)).comp
        (isNormal_mul_right (epsilon_pos ea))
  · intro a u ea _ _
    exact (cubed_top_low ea hc v u).trans le_self_add
  · intro a u ea fa _
    by_cases B : v=0 ∧ u=0
    · obtain ⟨rfl,rfl⟩ := B
      simpa [cubedBufferedTop,cubedCoefficientTop,cubedLower,cubedBuffer] using
        nested_coeff_buffer_iff hR ea hc ((le_max_left c 0).trans_lt fa) 1
    · simp [cubedBufferedTop,cubedBuffer,B]
  · intro a u ea fa _
    have bA : cubedBuffer c v u<a := (buffer_le c v u).trans_lt ((le_max_left _ _).trans_lt fa)
    have drop : cubedBuffer c v u+a=a := by
      rw [←ea]
      exact add_omega0_opow (ea.symm ▸ bA)
    simp only [cubedBufferedTop,cubedCoefficientTop,cubedLower,mul_add,mul_one,add_assoc]
    rw [drop]
  · intro a u r ea fa ra
    have H := protected_coefficient_succ hR (cubed_lower_tail hR v u) hc
      (buffer_le c v u) (fun {a} ea ca=>cubed_lower_room ea ((le_max_left _ _).trans_lt ca))
      ea (by simpa only [max_assoc] using fa) ra
    simpa only [protectedCoeffTop,cubedBufferedTop,cubedCoefficientTop,max_assoc] using H

theorem relative_coefficient_range {S T : (O→O)→(O→O)} (G : Good S T) (cal : Calibrates f g)
    (c a : O) :
    coefficientTest S f c a ↔ a∈Set.range (veblenWith (Lv S f c) (squarePhaseShift c)) := by
  have N := (calibrationG G cal c).1.normal
  by_cases h : IsSuccLimit c
  · simp [coefficientTest,squarePhaseShift,h,veblenWith_zero]
  · simp [coefficientTest,squarePhaseShift,h,veblenWith_one N,mem_range_deriv N]

theorem relative_coefficient_stage_eps {S T : (O→O)→(O→O)} (G : Good S T)
    (cal : Calibrates f g) (c u i : O) :
    (ω : O)^(veblenWith (Lv S f c) (squarePhaseShift c+u) i)=
      veblenWith (Lv S f c) (squarePhaseShift c+u) i := by
  let j := squarePhaseShift c+u
  let x := veblenWith (Lv S f c) j i
  have N := (calibrationG G cal c).1.normal
  by_cases jz : j=0
  · have lim : IsSuccLimit c := by
      by_contra hn
      have E : j=1+u := by simp [j,squarePhaseShift,hn]
      have one : (1:O)≤j := E.symm ▸ le_self_add
      rw [jz] at one
      exact zero_lt_one.not_ge one
    change (ω : O)^x=x
    have E : x=Lv S f c i := by simp [x,jz,veblenWith_zero]
    rw [E]
    have H := (range_Lv_limit G cal lim).mp ⟨i,rfl⟩ 0 lim.bot_lt
    rw [Lv_zero] at H
    exact cal.epsilon _ H
  · have H := veblenWith_veblenWith_of_lt N (pos_of_ne_zero jz) i
    rw [veblenWith_zero] at H
    exact Lv_epsilon G cal H

private theorem square_shift_cases (c : O) : squarePhaseShift c=0 ∨ squarePhaseShift c=1 := by
  unfold squarePhaseShift
  split <;> simp

/-- Calibrate the source-offset phase when the square coefficient's
base test is supplied. This accepts successor and limit origins. -/
theorem cubed_source_offset_phase (hR : presents (· ≤ 1) true R)
    {S T : (O→O)→(O→O)} (G : Good S T) (cal : Calibrates f g)
    {c : O} (hc : 1<c) (v p : O)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a → v<a →
      (R 1 a (cubedCoefficientTop c v 0 a) ↔ coefficientTest S f p a)) :
    ∀ u a : O, (ω : O)^a=a → c<a → v<a → u≤a →
      (R 1 a (cubedCoefficientTop c v u a) ↔
        a∈Set.range (veblenWith (Lv S f p) (squarePhaseShift p+u))) := by
  intro u a ea ca va ua
  exact (cubed_offset_chart hR hc v).phase hR (calibrationG G cal p).1.normal
    (square_shift_cases p) (relative_coefficient_stage_eps G cal p)
    (fun {b} eb fb=>(base eb ((le_max_left _ _).trans_lt fb) ((le_max_right _ _).trans_lt fb)).trans
      (relative_coefficient_range G cal p b)) u a ea (max_lt ca va) ua

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cubed_offset_chart
#print axioms LogicUnity.CrossRepo.cubed_source_offset_phase
