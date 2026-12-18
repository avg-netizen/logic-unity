import LogicUnity.CrossRepo.DotRelativeSecondEpsilonNative

namespace LogicUnity.CrossRepo.DotRelativeHigherHost
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_refl admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube
open DotWilkenHeight RelativeKappaWallRecurrence
open RelativeBelowEpsilon NativeMuFirstLevel
open DotRelativeSecondEpsilonNative

/-- The exact data needed from one relative chain-length induction.
No chart property, outer μ computation, or pure conclusion is an input. -/
structure HostProfile (ρ e : O) (n : ℕ) : Prop where
  above : ρ < e
  epsilon : (ω:O)^e=e
  hasIndex : HasRelKappa ρ e
  fixed : relKappa ρ e=e
  earlierExcluded : ∀ t,RelativeChainTop ρ n t → e≤t
  witness : ∃ t,RelativeChainTop ρ n t ∧ rel1 ρ e t

/-- A relative profile for the next length transfers to an exact pure
terminal-host threshold. The remaining relative obligation is the
witness inside the component rooted at e. -/
theorem terminal_host_iff_profile {R : Rows} (hR : presents (·≤2) false R)
    {α e : O} {n : ℕ} (aa : α<A) (ep : (ω:O)^α=α) (P : HostProfile α e n) :
    (∃ t, RelativeChainTop α n t ∧
      liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))) ↔
      e≤muVal R α := by
  let v := nuVal R α (muVal R α)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  obtain ⟨η,_,E⟩ := muVal_exists_opow hR aa ep
  have I := terminal_cap_iff_exp_below_fixed hR aa ep E.symm P.above P.epsilon P.hasIndex P.fixed
  have vData := nuVal_mem_nuSet hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)
  have vL := vData.1.2
  have capDef : terminalCap R α η=lowerChart R α v (lhVal α) := by
    simp only [terminalCap,←E,v]
  constructor
  · rintro ⟨t,C,H⟩
    have wt : t≤terminalCap R α η := by
      rw [capDef]
      exact (chart_adjunction hR aa ep vL).1
        (H.trans (nuVal_le_lh2_le_lhVal hR a1 aa ai le_rfl).2.1)
    have N : e≤terminalCap R α η := (P.earlierExcluded t C).trans wt
    have big : e≤η := le_of_not_gt (fun h=>(I.2 h).not_ge N)
    exact (P.epsilon.symm.trans_le
      ((Ordinal.isNormal_opow one_lt_omega0).monotone big)).trans_eq E.symm
  · intro big
    have big' : e≤η := le_of_not_gt (fun h=>
      (big.trans_eq E).not_gt (eps_opow_lt P.epsilon h))
    have tc : e≤terminalCap R α η := le_of_not_gt (fun h=>(I.1 h).not_ge big')
    obtain ⟨t,C,reach⟩ := P.witness
    have e0 := p.trans P.above
    have board : e≤lowerChart R α v (lhVal α) := tc.trans_eq capDef
    have tt := terminal_chart_bounds_relative_component hR aa ep e0 board reach
    have lt : liftChart R α v t≤lhVal α := (chart_adjunction hR aa ep vL).2 tt
    obtain ⟨f,mono,rel,last⟩ := C
    have td := last ▸ (relative_chain_positive_grid p mono rel (nativeChainLast (n:=n))).2
    have bar : liftChart R α v t∈blockJBar R α (muVal R α) := by
      simp only [blockJBar,lt_irrefl,↓reduceIte]
      exact ⟨chart_base_le R α v t,lt⟩
    have rr := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai le_rfl).2
       ⟨bar,chart_dvd hR p vData.2.1 td⟩
    refine ⟨t,⟨f,mono,rel,last⟩,?_⟩
    exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai le_rfl).1 rr).1.2

#print axioms terminal_host_iff_profile
end LogicUnity.CrossRepo.DotRelativeHigherHost
