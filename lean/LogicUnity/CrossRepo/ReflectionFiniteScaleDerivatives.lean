import LogicUnity.CrossRepo.ReflectionFiniteScaleGeometry
import LogicUnity.CrossRepo.ReflectionIteratedRoofScales

/-! Uniform roof derivatives for the proposed nested layouts.
The native transfer is local and assumes the asserted layout below
the cap; it does not assert that new native scales exist. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleDerivatives

open Ordinal Order FiniteScaleGeometry IteratedRoofScales
abbrev O := Ordinal.{0}

def Geometric (min max : ℕ) (z : O) : Prop :=
  ∃ h, min ≤ h ∧ h ≤ max ∧ ∃ i, z=high h i

theorem same_or_larger_on_grid {m n : ℕ} {z : O} (h : Geometric m n z) :
    ∃ b, z=width m*b := by
  obtain ⟨j,mj,_,i,rfl⟩ := h
  rcases lt_or_eq_of_le mj with lt|rfl
  · obtain ⟨_,b,_,_,_,eq⟩ := long_coordinates lt i
    exact ⟨b,eq⟩
  · exact ⟨2*i+2,rfl⟩

theorem isolated_at_own_scale (m n : ℕ) (i : O) :
    ¬ cofinal (Geometric m n) (high m i) := by
  intro cof
  obtain ⟨y,lo,hi,geo⟩ := cof (low m i) (low_lt_high m i)
  obtain ⟨b,rfl⟩ := same_or_larger_on_grid geo
  have normal := (isNormal_mul_right (width_pos m)).strictMono
  have bl : 2*i+1 < b := normal.lt_iff_lt.mp lo
  have bh : b < 2*i+2 := normal.lt_iff_lt.mp hi
  have bad : 2*i+1+1 ≤ b := add_one_le_iff.mpr bl
  rw [add_assoc,show (1:O)+1=2 by norm_num] at bad
  exact (not_lt_of_ge bad) bh

theorem cofinal_at_larger_scale {m n h : ℕ} (mh : m < h) (hn : h ≤ n) (i : O) :
    cofinal (Geometric m n) (high h i) := by
  obtain ⟨_,b,_,lim,_,eq⟩ := long_coordinates mh i
  intro q lq
  have fit : q < width m*b := by rwa [←eq]
  have aft := LeastSelectors.head_after (width m) q (width_pos m)
  have step := LeastSelectors.roof_after_head (width m) q (width_pos m)
  have up := LeastSelectors.below_limit_boundary (width_pos m) lim fit
  exact ⟨LeastSelectors.roof (width m) q,aft.trans step,eq.symm ▸ up,
    m,le_rfl,mh.le.trans hn,LeastSelectors.slot (width m) q,rfl⟩

/-- One derivative removes exactly the smallest allowed scale. -/
theorem derivative (m n : ℕ) (z : O) :
    Geometric m n z ∧ cofinal (Geometric m n) z ↔ Geometric (m+1) n z := by
  constructor
  · rintro ⟨⟨h,mh,hn,i,rfl⟩,cof⟩
    have strict : m < h := by
      rcases lt_or_eq_of_le mh with lt|rfl
      · exact lt
      · exact (isolated_at_own_scale m n i cof).elim
    exact ⟨h,strict,hn,i,rfl⟩
  · rintro ⟨h,mh,hn,i,rfl⟩
    exact ⟨⟨h,(Nat.le_succ _).trans mh,hn,i,rfl⟩,cofinal_at_larger_scale mh hn i⟩

/-- Below any cutoff at which the native roof relation is known
to have the asserted finite-scale shape, each finite derivative
recovers exactly the suffix of allowed scales. -/
theorem native_levels {c : O} {n : ℕ}
    (shape : ∀ z < c, WaveBoundary.Roof z ↔ Geometric 0 n z)
    (k : ℕ) {z : O} (zc : z < c) : AtScale k z ↔ Geometric k n z := by
  induction k generalizing z with
  | zero => exact shape z zc
  | succ k ih =>
    change (AtScale k z ∧ cofinal (AtScale k) z) ↔ _
    rw [←derivative]
    apply and_congr (ih zc)
    unfold cofinal
    apply forall_congr'
    intro q
    apply imp_congr Iff.rfl
    apply exists_congr
    intro y
    exact and_congr Iff.rfl (and_congr_right (fun yz => ih (yz.trans zc)))

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleDerivatives

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleDerivatives.derivative
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleDerivatives.native_levels
