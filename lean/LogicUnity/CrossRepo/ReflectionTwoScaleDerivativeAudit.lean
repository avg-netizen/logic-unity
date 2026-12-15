import LogicUnity.CrossRepo.ReflectionFiniteScaleDerivatives
import LogicUnity.CrossRepo.ReflectionTwoScaleExact

/-! Instantiation of the uniform derivative theorem on the actual
checked two-scale diagram. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleDerivativeAudit
open Ordinal Order WaveBoundary TwoScaleCore TwoScaleExact
open FiniteScaleGeometry FiniteScaleDerivatives IteratedRoofScales
open TransfiniteWaveInduction (rho cutoff D)

theorem width_zero : width 0=rho := by simp [width]
theorem width_one : width 1=cutoff := by
  rw [LeastSelectors.theta_eq,width]
  change rho^(2:Ordinal.{0})=rho*rho
  rw [show (2:Ordinal.{0})=1+1 by norm_num,opow_add_one,opow_one]

theorem roof_formula {z : Ordinal.{0}} (bound : z ≤ G rho) :
    Roof z ↔ Geometric 0 1 z := by
  constructor
  · rintro ⟨x,y,f⟩
    obtain ⟨_,_,_,a,_,⟨i,eq,_⟩|⟨i,eq,_⟩⟩ := (exact_two_scale _ bound _ _ rfl).mp f
    · refine ⟨0,le_rfl,by decide,i,?_⟩
      rw [high,width_zero,←LeastSelectors.ordinary_roof]
      exact eq
    · refine ⟨1,by decide,le_rfl,i,?_⟩
      rwa [high,width_one,←LeastSelectors.long_roof]
  · rintro ⟨h,_,hn,i,eq⟩
    have old : ∀ c < G rho+1, Correct c :=
      fun c cp => exact_two_scale c (lt_add_one_iff.mp cp)
    have upper : z < G rho+1 := lt_add_one_iff.mpr bound
    have h01 : h=0 ∨ h=1 := by omega
    rcases h01 with rfl|rfl
    · rw [high,width_zero,←LeastSelectors.ordinary_roof] at eq
      exact eq.symm ▸ ordinary_roof old (eq ▸ upper)
    · rw [high,width_one,←LeastSelectors.long_roof] at eq
      exact eq.symm ▸ long_roof old (eq ▸ upper)

theorem visible_second_scale {z : Ordinal.{0}} (cut : z < G rho) :
    AtScale 1 z ↔ ∃ j, z=G (j+1) := by
  rw [native_levels (n:=1) (fun z h => roof_formula h.le) 1 cut]
  constructor
  · rintro ⟨m,lo,hi,i,e⟩
    have one : m=1 := by omega
    subst m
    rw [high,width_one,←LeastSelectors.long_roof] at e
    exact ⟨i,e⟩
  · rintro ⟨i,rfl⟩
    refine ⟨1,le_rfl,le_rfl,i,?_⟩
    rw [high,width_one,←LeastSelectors.long_roof]

theorem no_visible_third_scale {z : Ordinal.{0}} (cut : z < G rho) : ¬ AtScale 2 z := by
  rw [native_levels (n:=1) (fun z h => roof_formula h.le) 2 cut]
  rintro ⟨h,a,b,_⟩
  omega

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleDerivativeAudit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleDerivativeAudit.visible_second_scale
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleDerivativeAudit.no_visible_third_scale
