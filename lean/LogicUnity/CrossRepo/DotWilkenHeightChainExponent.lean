import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open RnKappaIndex (IsLh)

theorem canonical_long_terminal_is_limit {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) :
    let α := nativeChainIndex (n+1)
    ∃ η, Order.IsSuccLimit η ∧ (ω:O)^η=muVal R α ∧
      relativeIndex α (relRoot α (terminalCap R α η))=Ordinal.lift.{1} (α*η) := by
  let α := nativeChainIndex (n+1)
  let ξ := muVal R α
  let v := nuVal R α ξ
  let d := lhVal α
  let T := lowerChart R α v d
  have aa : α<A := nativeChainIndex_lt_A _
  obtain ⟨ep,hd,F⟩ := terminal_data_for_native_chain hR n
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨η,ηp,E⟩ := muVal_exists_opow hR aa ep
  have term : (ω:O)^η=muVal R α := E.symm
  have ET : terminalCap R α η=T := by unfold terminalCap T v ξ; rw [term]
  obtain ⟨f,sm,edge,last⟩ := F
  change f nativeChainLast=T at last
  have divT : α∣T := last ▸ (relative_chain_positive_grid p sm edge nativeChainLast).2
  have l : Order.IsSuccLimit η := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with z|⟨γ,z⟩|l
    · exact False.elim (ηp.ne' z)
    · rw [←z,Order.succ_eq_add_one] at term ET
      have nt := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_add_one γ)).trans_eq term
      obtain ⟨r,ra,C⟩ := terminal_succ_cap hR aa ep term
      obtain ⟨j,J⟩ := nuWidth_grid hR aa ep nt
      have P : powerCap R α γ=α*(j+1) := by
        unfold powerCap powerWidthIdx
        rw [J,Ordinal.mul_div_cancel _ kp.ne']
      have Eq : T=α*(j+1)+r := ET.symm.trans (C.trans (congrArg (·+r) P))
      have rz : r=0 := by
        by_contra rr
        have rp := pos_iff_ne_zero.2 rr
        exact no_grid_between_successive p ((lt_add_of_pos_right _ rp).trans_eq Eq.symm)
          (Eq.trans_lt ((add_lt_add_iff_left _).2 ra)) divT
      rw [rz,add_zero] at Eq
      have lr : f (nativeChainFirst (n:=n))<α*(j+1) :=
        ((sm (nativeChainFirst_lt_last n)).trans_eq last).trans_eq Eq
      exact False.elim (no_proper_rel2_into_succ_multiple p lr
        (Eq ▸ (last ▸ edge _ _ (nativeChainFirst_le _))))
    · exact l
  let c := limitPowerCut R α η
  have cut := power_limit_grid_cut_exact hR aa ep ηp term.le
  obtain ⟨e,cl,Reach,W,eb,Lo,Up⟩ :=
    terminal_power_component_cell_at hR aa ep term cut.1 cut.2.2.1 cut.2.2.2
  change e≤terminalCap R α η at eb
  have vL := (nuVal_mem_nuSet hR a1 aa ai term.le).1.2
  have eNext : e+α=α*(e/α+1) := by
    calc e+α = (α*(e/α)+e%α)+α := congrArg (·+α) (Ordinal.div_add_mod e α).symm
         _ = α*(e/α)+α := by rw [add_assoc,ai.2 _ (Ordinal.mod_lt _ p.ne')]
         _ = _ := (mul_add_one _ _).symm
  have top : T<α*(e/α+1) := by
    by_contra! h
    have vL' : nuVal R α ((ω:O)^η)≤lhVal α := vL
    have K := (chart_adjunction hR aa ep vL').2 (ET.symm ▸ h)
    rw [←add_zero (α*(e/α+1)),lift_mul_add p,kappaVal_zero hR,add_zero] at K
    exact Up.not_ge K
  have gridE : e≤T := eb.trans_eq ET
  obtain ⟨j,J⟩ := divT
  have jle := Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ p).1 (J.symm.trans_lt top))
  have Te : T=e := gridE.antisymm' (J.trans_le (((mul_le_mul_iff_right₀ p).2 jle).trans
    (Ordinal.mul_div_le e α)))
  have ⟨_,_,mc⟩ := limitPowerCut_roots_cofinal hR aa ep l term.le
  have rc : relRoot α c=c := by
    apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun h=>mc _ h (relRoot_reaches _ _))
  change IsLh (DotAnswerCoreWall.rel1 α) (relRoot α c) e at Reach
  rw [rc] at Reach
  have iC := limitPowerCut_index hR aa ep l term.le (fun γ g=>
    native_power_root_sandwich hR aa ep
      (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono g).trans_eq term))
  refine ⟨η,l,term,?_⟩
  rw [ET,Te,←relRoot_eq_of_first p Reach.1,rc,iC]

#print axioms canonical_long_terminal_is_limit
end LogicUnity.CrossRepo.DotWilkenHeight
