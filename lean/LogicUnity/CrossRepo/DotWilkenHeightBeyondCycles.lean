import LogicUnity.CrossRepo.DotWilkenHeightCycleEnvelope
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one tower)
open RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonRecurrence
open RnKappaIndex (Min1)
open Alexander313.Carlson (coreBound)

theorem native_long_grid_chain_requires_beyond_cycle_limit {R : Rows}
    (hR : presents (·≤2) false R) {α ξ : O} {n : ℕ}
    (aa : α<A) (ep : (ω:O)^α=α) (dom : ξ≤muVal R α)
    (g : Fin (n+2) → O) (S : StrictMono g)
    (B : ∀ i,nuVal R α ξ+kappaVal R α*g i≤lh2 R (nuVal R α ξ))
    (r : ∀ i j,i≤j → DotAnswerCoreWall.rel2 α (α*g i) (α*g j)) :
    (ω:O)^(α*ω)<muVal R α := by
  have h := native_long_grid_chain_requires_cycle_limit hR aa ep dom g S B r
  refine h.lt_of_ne ?_
  intro eq
  let i : Fin (n+2) := ⟨0,by omega⟩
  let j : Fin (n+2) := ⟨1,by omega⟩
  have ij : i<j := by change (0:ℕ)<1; decide
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  have small : g j≤α*ω+1 := by
    rcases dom.lt_or_eq with nt|et
    · rcases eq_zero_or_pos ξ with z|pos
      · subst ξ
        have L := lh2_nuVal_zero hR a1 aa ai
        have J := B j
        rw [nuVal_zero hR a1 aa ai] at J L
        rw [L] at J
        have jz : g j=0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ kp).1
          ((add_le_add_iff_left (kappaVal R α)).1 (by rw [mul_zero,add_zero]; exact J)))
        rw [jz]; exact zero_le
      · have W := opow_logend pos.ne'
        have l := tEnd_le pos.ne'
        change (lastSplit ξ).2≤ξ at l
        rw [←W] at l
        have T := l.trans_lt (nt.trans_eq eq.symm)
        have B' := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp T
        have cap := powerCap_first_cycles hR aa ep B' (l.trans_lt nt)
        have L := native_lh2_from_powerCap_at_exponent hR aa ep nt pos rfl cap
        have J := B j
        rw [L] at J
        have le := (mul_le_mul_iff_right₀ kp).1 ((add_le_add_iff_left _).1 J)
        exact le.trans (B'.trans (lt_add_one _)).le
    · have TJ : lowerChart R α v (lhVal α)<α*(α*ω+2) := by
        change lowerChart R α (nuVal R α ξ) (lhVal α)<α*(α*ω+2)
        rw [et,←eq]
        exact (terminalCap_cycle_limit_exact_bounds hR aa ep eq).2
      have V := (nuVal_mem_nuSet hR a1 aa ai dom).1.2
      have L : lhVal α<liftChart R α v (α*(α*ω+2)) := by
        by_contra! u
        exact TJ.not_ge ((chart_adjunction hR aa ep V).1 u)
      have E : liftChart R α v (α*(α*ω+2))=v+k*(α*ω+2) := by
        rw [←add_zero (α*(α*ω+2)),lift_mul_add p,kappaVal_zero hR,add_zero]
      rw [E] at L
      have U := (nuVal_le_lh2_le_lhVal hR a1 aa ai dom).2.1
      have lt : g j<α*ω+2 := (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
        ((B j).trans_lt (U.trans_lt L)))
      exact Order.le_of_lt_succ (by simpa only [Order.succ_eq_add_one,add_assoc,one_add_one_eq_two] using lt)
  have xt := (mul_lt_mul_iff_right₀ p).2 (S ij)
  have R2 := r i j ij.le
  rcases small.lt_or_eq with lt|eS
  · have L : α*g j≤(α*(α+1))*ω := by
      rw [relative_first_cycle_limit_ordinal ep]
      exact (mul_le_mul_iff_right₀ p).2 (Order.le_of_lt_succ lt)
    exact no_relative_rowTwo_cycle_limit ep xt L R2
  · rw [eS] at xt R2
    exact no_proper_rel2_into_succ_multiple p xt R2

noncomputable def FirstChartBeyondCycle (R : Rows) : O :=
  sInf {α : O | α<A ∧ (ω:O)^α=α ∧ (ω:O)^(α*ω)<muVal R α}

theorem firstChartBeyondCycle_spec {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {α : O | α<A ∧ (ω:O)^α=α ∧ (ω:O)^(α*ω)<muVal R α}
      (FirstChartBeyondCycle R) := by
  have H := gridChain_of_chainValue_lt hR (n:=1) (L:=coreBound)
    (RnKappaIndex.canonical_lt_coreBound (RnChainVeblenCube.chainCanon (N:=3) (by decide)))
  obtain ⟨α,aa,ep,ξ,dom,g,S,B,r⟩ := H
  let X := {α : O | α<A ∧ (ω:O)^α=α ∧ (ω:O)^(α*ω)<muVal R α}
  have m : X.Nonempty := ⟨α,aa,ep,native_long_grid_chain_requires_beyond_cycle_limit
    hR aa ep dom g S (fun i=>(B i).2.1) r⟩
  exact ⟨csInf_mem m,fun _ h=>csInf_le' h⟩

theorem firstChartBeyondCycle_is_native_wall {R : Rows} (hR : presents (·≤2) false R) :
    let β := FirstChartBeyondCycle R
    kappaVal R β=β ∧ Min1 (R 1) β ∧ RoadmapHeight.Stops R β := by
  let β := FirstChartBeyondCycle R
  have P := firstChartBeyondCycle_spec hR
  obtain ⟨ba,ep,high⟩ := P.1
  change (ω:O)^β=β at ep
  change β<A at ba
  have b1 := (admissible_epsilon ep).1
  have bp := zero_lt_one.trans b1
  have bl := ep ▸ isSuccLimit_omega0_opow bp
  have addClosed : IsPrincipal (· + ·) β := ep ▸ isPrincipal_add_omega0_opow β
  have mulClosed : IsPrincipal (· * ·) β := by
    have U : (ω:O)^((ω:O)^β)=β := by rw [ep,ep]
    exact U ▸ Ordinal.isPrincipal_mul_omega0_opow_opow β
  have wb : ω<β := by
    have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono b1
    rwa [Ordinal.opow_one,ep] at h
  have op (x : O) (h : x<β) : (ω:O)^x<β :=
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h).trans_eq ep
  have kap : kappaVal R β=β := (RnAnswerCoreReduction.kappaVal_eq_self_iff hR bl ba).2 (by
    intro s hs
    let M := s*(s*ω+2)
    have two : (2:O)<β := (Ordinal.natCast_lt_omega0 2).trans wb
    have Mb : M<β := mulClosed hs (addClosed (mulClosed hs wb) two)
    have caps (α : O) (as : α≤s) (E : (ω:O)^α=α) (η : O) (T : (ω:O)^η=muVal R α) :
        terminalCap R α η<M := by
      have ax := as.trans_lt (hs.trans ba)
      have bound : muVal R α≤(ω:O)^(α*ω) := le_of_not_gt (fun q=>
        (as.trans_lt hs).not_ge (P.2 ⟨ax,E,q⟩))
      have Q := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_iff_le.mp
        (T.trans_le bound)
      have C : terminalCap R α η<α*(α*ω+2) := by
        rcases Q.lt_or_eq with l|e
        · exact (terminalCap_first_cycles hR ax E l T).trans_le
            (mul_le_mul_right (add_le_add_left l.le 2) α)
        · exact e.symm ▸ (terminalCap_cycle_limit_exact_bounds hR ax E (e ▸ T)).2
      exact C.trans_le (mul_le_mul' as (add_le_add_left (mul_le_mul_left as ω) 2))
    have H := initial_terminal_caps_envelope hR (hs.trans ba) caps s le_rfl
    exact H.trans (op _ (op _ (addClosed (addClosed (op _ (addClosed Mb b1)) hs) b1))))
  have min : Min1 (R 1) β := kap ▸ (kappaVal_spec hR ba).1
  exact ⟨kap,min,HeightCoreThetaDichotomy.stops_of_min1_of_isSuccLimit hR bl min⟩

#print axioms native_long_grid_chain_requires_beyond_cycle_limit
#print axioms firstChartBeyondCycle_spec
#print axioms firstChartBeyondCycle_is_native_wall
end LogicUnity.CrossRepo.DotWilkenHeight
