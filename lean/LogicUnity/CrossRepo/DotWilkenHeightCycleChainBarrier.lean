import LogicUnity.CrossRepo.DotWilkenHeightCyclePower

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence

theorem native_last_grid_below_first_cycle_limit {R : Rows} (hR : presents (·≤2) false R)
    {α ξ j : O} (aa : α<A) (ep : (ω:O)^α=α)
    (small : muVal R α<(ω:O)^(α*ω)) (dom : ξ≤muVal R α)
    (J : nuVal R α ξ+kappaVal R α*j≤lh2 R (nuVal R α ξ)) :
    j < α*ω := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  have limit : Order.IsSuccLimit (α*ω) := by
    rw [show α*ω=(ω:O)^(α+1) by rw [Ordinal.opow_add_one,ep]]
    exact isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one α))
  rcases dom.lt_or_eq with nt|term
  · rcases eq_zero_or_pos ξ with rfl|pos
    · have eq := lh2_nuVal_zero hR a1 aa ai
      rw [nuVal_zero hR a1 aa ai] at eq
      rw [nuVal_zero hR a1 aa ai,eq] at J
      have jz : j=0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ kp).1
        ((add_le_add_iff_left (kappaVal R α)).1 (by rw [mul_zero,add_zero]; exact J)))
      exact jz.symm ▸ limit.bot_lt
    · have W := opow_logend pos.ne'
      have E := tEnd_le pos.ne'
      change (lastSplit ξ).2≤ξ at E
      rw [←W] at E
      have B := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp
        (E.trans_lt (dom.trans_lt small))
      have cap := powerCap_first_cycles hR aa ep B (E.trans_lt nt)
      have F := native_lh2_from_powerCap_at_exponent hR aa ep nt pos rfl cap
      rw [F] at J
      exact ((mul_le_mul_iff_right₀ kp).1 ((add_le_add_iff_left _).1 J)).trans_lt B
  · obtain ⟨η,_,E⟩ := muVal_exists_opow hR aa ep
    have B := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp
      (E.symm.trans_lt small)
    have T := terminalCap_first_cycles hR aa ep B E.symm
    have B2 : η+2<α*ω := by
      simpa only [add_assoc,one_add_one_eq_two] using limit.add_one_lt (limit.add_one_lt B)
    have vL := (nuVal_mem_nuSet hR a1 aa ai dom).1.2
    have TJ : lowerChart R α v (lhVal α)<α*(α*ω) := by
      dsimp only [v]
      rw [term, E]
      exact T.trans ((mul_lt_mul_iff_right₀ p).2 B2)
    have block : lhVal α<liftChart R α v (α*(α*ω)) := by
      by_contra! r
      exact TJ.not_ge ((chart_adjunction hR aa ep vL).1 r)
    have eq : liftChart R α v (α*(α*ω))=v+k*(α*ω) := by
      rw [←add_zero (α*(α*ω)),lift_mul_add p,kappaVal_zero hR,add_zero]
    rw [eq] at block
    have l := (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
    exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
      (J.trans_lt (l.trans_lt block)))

theorem native_long_grid_chain_requires_cycle_limit {R : Rows}
    (hR : presents (·≤2) false R) {α ξ : O} {n : ℕ}
    (aa : α<A) (ep : (ω:O)^α=α) (dom : ξ≤muVal R α)
    (g : Fin (n+2) → O) (S : StrictMono g)
    (B : ∀ i,nuVal R α ξ+kappaVal R α*g i≤lh2 R (nuVal R α ξ))
    (r : ∀ i j,i≤j → DotAnswerCoreWall.rel2 α (α*g i) (α*g j)) :
    (ω:O)^(α*ω)≤muVal R α := by
  by_contra! h
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  let i : Fin (n+2) := ⟨0,by omega⟩
  let j : Fin (n+2) := ⟨1,by omega⟩
  have ij : i<j := by change (0:ℕ)<1; decide
  have q := native_last_grid_below_first_cycle_limit hR aa ep h dom (B j)
  have xt := (mul_lt_mul_iff_right₀ p).2 (S ij)
  have last_le : α*(α*ω)≤(α*(α+1))*ω := by
    rw [mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left (show α≤α+1 from le_self_add) ω) α
  exact no_relative_rowTwo_cycle_limit ep xt
    (((mul_lt_mul_iff_right₀ p).2 q).le.trans last_le) (r _ _ ij.le)

theorem native_grid_chain_at_first_high_is_singleton {R : Rows}
    (hR : presents (·≤2) false R) {ξ : O} {n : ℕ}
    (dom : ξ≤muVal R firstNativeHighBase) (g : Fin (n+2) → O) (S : StrictMono g)
    (B : ∀ i,nuVal R firstNativeHighBase ξ+kappaVal R firstNativeHighBase*g i
      ≤lh2 R (nuVal R firstNativeHighBase ξ))
    (r : ∀ i j,i≤j → DotAnswerCoreWall.rel2 firstNativeHighBase
      (firstNativeHighBase*g i) (firstNativeHighBase*g j)) : False := by
  obtain ⟨M,E,_⟩ := firstNativeHigh_exact hR
  have out := native_long_grid_chain_requires_cycle_limit hR M.1.1 M.1.2.1 dom g S B r
  rw [E] at out
  have p := zero_lt_one.trans (admissible_epsilon M.1.2.1).1
  have ca : firstNativeHighBase+1<firstNativeHighBase*ω := by
    have lt2 : firstNativeHighBase+1<firstNativeHighBase*2 := by
      have e : (2:O)=1+1 := one_add_one_eq_two.symm
      rw [e,mul_add,mul_one]
      exact (add_lt_add_iff_left _).2 (admissible_epsilon M.1.2.1).1
    exact lt2.trans ((mul_lt_mul_iff_right₀ p).2 (Ordinal.natCast_lt_omega0 2))
  have v := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ca
  rw [Ordinal.opow_add_one,M.1.2.1] at v
  exact v.not_ge out

#print axioms native_last_grid_below_first_cycle_limit
#print axioms native_long_grid_chain_requires_cycle_limit
#print axioms native_grid_chain_at_first_high_is_singleton
end LogicUnity.CrossRepo.DotWilkenHeight
