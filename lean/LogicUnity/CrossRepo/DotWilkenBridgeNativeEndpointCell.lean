import LogicUnity.CrossRepo.DotWilkenBridgeNextEpsOvershoot
import LogicUnity.CrossRepo.DotWilkenBridgeNativeNextEpsNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeEndpointCell
open Ordinal OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel1_spec rel1_le)
open RnCarlson2016Part1Sec2 (IsRhoClosed lemma_2_2_1)
open RnKappaIndex (IsLh)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeNextEpsOvershoot DotWilkenBridgeNativeNextEpsNu
noncomputable section
set_option maxHeartbeats 850000

theorem relative_nextEps_exact_wall {a : O} (E : (ω:O)^a=a) :
    IsLh (rel1 a) (nextEps a) (nextEps a*(ω+1)) := by
  let c := nextEps a
  let l := c*ω
  let r := c*(ω+1)
  let Y : Finset O := {l,r}
  have cp := zero_lt_one.trans (admissible_epsilon (nextEps_isEps a)).1
  have ap := zero_lt_one.trans (admissible_epsilon E).1
  have cl : c≤l := Ordinal.le_mul_left _ omega0_pos
  have lr : l<r := by rw [show r=l+c by exact mul_add_one _ _]; exact lt_add_of_pos_right _ cp
  have ac := NativeMuFirstLevel.mul_absorb E (nextEps_isEps a) (lt_nextEps a)
  have H := firstRelativePair_eps E
  refine ⟨H.reach_top,?_⟩
  intro b B
  by_contra! Z
  have right : ∀ y∈Y, c≤y ∧ y<b := by
    intro y hy
    rcases (by simpa only [Y,Finset.mem_insert,Finset.mem_singleton] using hy : y=l ∨ y=r) with rfl|rfl
    · exact ⟨cl,lr.trans Z⟩
    · exact ⟨cl.trans lr.le,Z⟩
  have closed : IsRhoClosed a (↑((∅:Finset O) ∪ Y) : Set O) := by
    change IsRhoClosed a (↑Y : Set O)
    intro u hu i ia v vu hu'
    have dvd : a∣u := by
      rcases (by simpa only [Y,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using hu : u=l ∨ u=r) with rfl|rfl
      · exact ⟨_,by change c*ω=a*(c*ω); rw [←mul_assoc,ac]⟩
      · exact ⟨_,by change c*(ω+1)=a*(c*(ω+1)); rw [←mul_assoc,ac]⟩
    exact (((lemma_2_2_1 ap).2 dvd) ⟨i,ia,v,vu,hu'⟩).elim
  obtain ⟨f,F,_,small,_⟩ := (rel1_spec.1 B).2 ∅ Y (by simp) right closed
  have lY : l∈Y := by simp [Y]
  have rY : r∈Y := by simp [Y]
  have lS : l∈(↑((∅:Finset O)∪Y):Set O) := by simpa using lY
  have rS : r∈(↑((∅:Finset O)∪Y):Set O) := by simpa using rY
  have smaller := H.first_pair (f l) (f r) (F.1.2.1.1 lS rS lr)
    ((F.1.2.2 l lS r rS).2 H.pair)
  exact ((small r rY).trans_le (cl.trans lr.le)).not_ge smaller

theorem native_terminal_wall_nextEps_cell {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (M : muVal R a=nextEps a) :
    let c := nextEps a
    c*(ω+1) ≤ lhVal a ∧ lhVal a<c*(ω+1)+a := by
  let c := nextEps a
  let e := c*(ω+1)
  have C : (ω:O)^c=c := nextEps_isEps a
  have I : (ω:O)^c=muVal R a := C.trans M.symm
  have L := eps_isSuccLimit C
  have ad := NativeMuFirstLevel.mul_absorb E C (lt_nextEps a)
  have P := power_limit_grid_cut_exact hR aA E (pos_iff_ne_zero.2 L.ne_bot) I.le
  obtain ⟨z,_,W,_,_,_,U⟩ :=
    terminal_power_component_cell_at hR aA E I P.1 P.2.2.1 P.2.2.2
  have G := (limitPowerCut_roots_cofinal hR aA E L I.le).2.2
  change IsLh (rel1 a) (relRoot a (limitPowerCut R a c)) z at W
  rw [native_nextEps_limit_cut hR aA E M.ge] at W G
  have Q : relRoot a c=c := by
    refine le_antisymm (rel1_le (relRoot_reaches _ _)) (not_lt.1 ?_)
    exact fun h => G _ h (relRoot_reaches _ _)
  rw [Q] at W
  have Z : z=e := W.unique (relative_nextEps_exact_wall E)
  rw [Z,C,native_nu_at_admitted_nextEps hR aA E K M.ge,K,mul_add_one] at U
  have J : a*(e/a)=e := by
    have J' : a*e=e := by change a*(c*(ω+1))=c*(ω+1); rw [←mul_assoc,ad]
    nth_rw 2 [←J']
    conv_lhs => rw [←J',Ordinal.mul_div_cancel _ (zero_lt_one.trans (admissible_epsilon E).1).ne']
  rw [J,←add_assoc] at U
  have P' : c+e=e := by
    change c+c*(ω+1)=c*(ω+1)
    rw [mul_add_one,←add_assoc]
    have pr : IsPrincipal (·+·) (c*ω) :=
      (Wilken2021.eval_mul_principal (Wilken2021.epsP₁₉ C) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩).1
    have lt : c<c*ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
        (zero_lt_one.trans (admissible_epsilon C).1)
    rw [pr.add_eq_right lt]
  rw [P'] at U
  exact ⟨native_wall_reaches_nextEps_pair_if_admitted hR aA E M.ge,U⟩

theorem nonterminal_nextEps_power_cap_exact {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : (ω:O)^a=a)
    (M : nextEps a<muVal R a) :
    powerCap R a (nextEps a)=nextEps a*(ω+1)+a := by
  let c := nextEps a
  let e := c*(ω+1)
  have C : (ω:O)^c=c := nextEps_isEps a
  have I : (ω:O)^c<muVal R a := C.symm ▸ M
  have L := eps_isSuccLimit C
  have G := (limitPowerCut_roots_cofinal hR aA E L I.le).2.2
  obtain ⟨z,_,W,_,_,Out⟩ := native_power_limit_cap hR aA E L I
  rw [native_nextEps_limit_cut hR aA E M.le] at W G
  have Q : relRoot a c=c := by
    refine le_antisymm (rel1_le (relRoot_reaches _ _)) (not_lt.1 ?_)
    exact fun h => G _ h (relRoot_reaches _ _)
  rw [Q] at W
  have Z : z=e := W.unique (relative_nextEps_exact_wall E)
  rw [Z] at Out
  apply Out
  rintro ⟨j,J⟩
  have ap := zero_lt_one.trans (admissible_epsilon E).1
  have F : a*e=e := by
    change a*(c*(ω+1))=c*(ω+1)
    rw [←mul_assoc,NativeMuFirstLevel.mul_absorb E C (lt_nextEps a)]
  have eq := mul_left_cancel₀ ap.ne' (F.trans J)
  have lim : Order.IsSuccLimit e := by
    change Order.IsSuccLimit (c*(ω+1))
    rw [mul_add_one]
    exact isSuccLimit_add _ L
  exact (lim.add_one_lt (eq ▸ lt_add_one j)).ne eq.symm

theorem native_nu_after_nonterminal_nextEps {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : (ω:O)^a=a)
    (K : kappaVal R a=a) (M : nextEps a<muVal R a) :
    nuVal R a (nextEps a+1)=nextEps a*(ω+1)+a := by
  let c := nextEps a
  have C : (ω:O)^c=c := nextEps_isEps a
  have P := nonterminal_nextEps_power_cap_exact hR aA E M
  have W := powerWidthIdx_mul hR aA E (C.symm ▸ M : (ω:O)^c<muVal R a)
  rw [K,C] at W
  change powerCap R a c=nuWidth R a c at W
  rw [←nuWidth_endpoint hR aA E M,←W,P,native_nu_at_admitted_nextEps hR aA E K M.le,
    ←add_assoc]
  congr 1
  rw [mul_add_one,←add_assoc]
  have pr : IsPrincipal (·+·) (c*ω) :=
    (Wilken2021.eval_mul_principal (Wilken2021.epsP₁₉ C) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩).1
  have lt : c<c*ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
      (zero_lt_one.trans (admissible_epsilon C).1)
  rw [pr.add_eq_right lt]

theorem native_mu_eq_nextEps_iff_wall_in_cell {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : (ω:O)^a=a)
    (K : kappaVal R a=a) :
    let c := nextEps a
    muVal R a=c ↔ c*(ω+1)≤lhVal a ∧ lhVal a<c*(ω+1)+a := by
  let c := nextEps a
  constructor
  · exact native_terminal_wall_nextEps_cell hR aA E K
  · rintro ⟨lo,hi⟩
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    apply le_antisymm
    · by_contra! high
      obtain ⟨η,ηp,Q⟩ := muVal_exists_opow hR aA E
      have lim : Order.IsSuccLimit (muVal R a) := Q.symm ▸ isSuccLimit_omega0_opow ηp
      have X := (nuVal_mem_nuSet hR a1 aA ai (lim.add_one_lt high).le).1.2
      rw [native_nu_after_nonterminal_nextEps hR aA E K high] at X
      exact hi.not_ge X
    · by_contra! under
      have Q := wall_lt_eps_of_mu_lt_nextEps hR aA E (nextEps_spec a) under
        (nextEps_isEps a) (by rw [K]; exact lt_nextEps a)
      have lt : c≤c*(ω+1) := Ordinal.le_mul_left _ (zero_le.trans_lt (lt_add_one _))
      exact Q.not_ge (lt.trans lo)

#print axioms nonterminal_nextEps_power_cap_exact
#print axioms native_nu_after_nonterminal_nextEps
#print axioms native_mu_eq_nextEps_iff_wall_in_cell
#print axioms relative_nextEps_exact_wall
#print axioms native_terminal_wall_nextEps_cell
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeEndpointCell
