import LogicUnity.CrossRepo.DotWilkenHeightCycleRho
import LogicUnity.CrossRepo.DotWilkenHeightCycleLimitNative

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one on_grid)
open RnKappaIndex (Min1 IsLh)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence

theorem relative_cycle_root_matches_wilken {α ξ : O} (ep : (ω:O)^α=α)
    (bound : logend ξ<α*ω) :
    relativeIndex α (relRoot α (α*logend ξ))=Ordinal.lift.{1} (rhoOp (baseΩ α) ξ) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have h := (Ordinal.lt_mul_iff_div_lt p.ne').1 bound
  obtain ⟨m,M⟩ := Ordinal.lt_omega0.1 h
  let σ := logend ξ%α
  have s : σ<α := Ordinal.mod_lt _ p.ne'
  have E : α*(m:O)+σ=logend ξ := by rw [←M]; exact Ordinal.div_add_mod _ _
  cases m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_add] at E
    have l : logend ξ<α := E ▸ s
    have I := low_grid_exact_relative_index ep l.le
    have N := low_grid_is_minimum ep l.le
    have R : relRoot α (α*logend ξ)=α*logend ξ := by
      apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun h=>N _ h (relRoot_reaches _ _))
    rw [wilken_rho_at_low_exponent ep l.le,R,I]
  | succ n =>
    rw [wilken_rho_cycle_ordinal ep n s E.symm,←E]
    exact relative_cycle_ordinal_index ep n s

theorem native_wilken_rho_first_cycles {R : Rows} (hR : presents (·≤2) false R)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (nt : ξ<muVal R α) (bound : logend ξ<α*ω) :
    let v := nuVal R α ξ
    relativeIndex α (relRoot α (lowerChart R α v (lh2 R v)))=
      Ordinal.lift.{1} (rhoOp (baseΩ α) ξ) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  let v := nuVal R α ξ
  have lh : lh2 R v=v+kappaVal R α*logend ξ := by
    rcases eq_zero_or_pos ξ with rfl|pos
    · exact native_lh2_at_low_trailing_exponent hR aa ep nt (by simp [logend])
    · have W := opow_logend pos.ne'
      have l := tEnd_le pos.ne'
      change (lastSplit ξ).2≤ξ at l
      rw [←W] at l
      exact native_lh2_from_powerCap_at_exponent hR aa ep nt pos rfl
        (powerCap_first_cycles hR aa ep bound (l.trans_lt nt))
  have L : liftChart R α v (α*logend ξ)=lh2 R v := by
    rw [←add_zero (α*logend ξ),lift_mul_add p,kappaVal_zero hR,add_zero,lh]
  change relativeIndex α (relRoot α (lowerChart R α v (lh2 R v))) = _
  rw [←L,chart_inverse hR aa ep]
  exact relative_cycle_root_matches_wilken ep bound

#print axioms relative_cycle_root_matches_wilken
#print axioms native_wilken_rho_first_cycles
end LogicUnity.CrossRepo.DotWilkenHeight
