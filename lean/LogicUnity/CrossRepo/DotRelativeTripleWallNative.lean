import LogicUnity.CrossRepo.DotRelativeTripleWallIndex
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal

namespace LogicUnity.CrossRepo.DotRelativeTripleWallNative
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnChainVeblenCube
open DotWilkenHeight RelativeMinShift RelativeKappaWallRecurrence
open RelativeBelowEpsilon NativeMuFirstLevel HeightStopsTerminalCaps
open DotRelativeTripleWall DotRelativeTripleWallIndex
open DotRelativeFirstPairKappaInputs

/-- No proper relative triple has a source below the limit of these
iterated actual hard walls. -/
theorem repeat_limit_le_triple_source {ρ d a b c : O}
    (hρ : RnCarlson2016Part1Sec2.AddIndec ρ) (H : NextEps ρ d) (F : Triple ρ a b c) :
    d*(ω+1)*ω≤a := by
  by_contra! h
  have d0 := hρ.pos.trans H.1
  have T0 : 0<d*(ω+1) := mul_pos d0 (zero_le.trans_lt (lt_add_one _))
  obtain ⟨n,lt⟩ := finite_cofinal_mul T0 h
  rcases finite_restarts_excluded hρ H n a b c F with gt|rfl
  · exact lt.not_ge gt.le
  · simpa using lt

/-- An exponent below d·ω yields an offset cap below the limit of the
first repeated walls. This is an actual native-chart estimate, not an
assumption that a μ value already names a concrete relative endpoint. -/
theorem terminal_cap_lt_repeatedWall {R : Rows} (hR : presents (·≤2) false R)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (eq : (ω:O)^η=muVal R α)
    (small : η<nextEps α*ω) :
    terminalCap R α η < nextEps α*(ω+1)*ω := by
  let d := nextEps α
  let c := terminalCap R α η
  let T := d*(ω+1)
  let W := T*ω
  have E := nextEps_spec α
  have F := firstEpsOver_nextEps ep
  have K := (fixed_kappa_at_firstEps F).1
  have d0 := F.base.pos.trans E.1
  have V := indexed_limit_of_repeats F.base E K
  have minW : RnKappaIndex.Min1 (rel1 α) W := by
    change RnKappaIndex.Min1 (rel1 α) (d*(ω+1)*ω)
    rw [←V.2]
    exact relKappa_min1 V.1
  have a0 := F.base.pos
  have absorption : α*d=d := by
    have C : IsPrincipal (·+·) d := (eps_principal E.2.1).1
    calc
      α*d = (ω:O)^α*(ω:O)^d := by rw [ep,E.2.1]
      _ = (ω:O)^(α+d) := (Ordinal.opow_add ..).symm
      _ = d := by rw [C.add_eq_right E.1,E.2.1]
  have L : Order.IsSuccLimit (d*ω) := Ordinal.isSuccLimit_mul_right d0 Ordinal.isSuccLimit_omega0
  obtain ⟨n,eta⟩ := finite_cofinal_mul d0 (L.add_one_lt small)
  have mlt : α*(η+1)<d*ω := calc
    α*(η+1) < α*(d*(n:O)) := ((Ordinal.isNormal_mul_right a0).strictMono.lt_iff_lt).2 eta
    _ = d*(n:O) := by rw [←mul_assoc,absorption]
    _ < d*ω := mul_nat_lt_mul_omega d0 n
  obtain ⟨_,_,_,_,r⟩ := terminal_rank_window hR aa ep eq
  have high : relativeIndex α (relRoot α c)<Ordinal.lift.{1} (d*ω) :=
    r.trans (Ordinal.lift_lt.2 mlt)
  by_contra! h
  have root : W≤relRoot α c := by
    by_contra! low
    exact no_rel1_across_min1 minW low h (relRoot_reaches α c)
  have cix := (relativeIndex_monotone α root)
  have wi : relativeIndex α W=Ordinal.lift.{1} (d*ω) := by
    change relativeIndex α (d*(ω+1)*ω)=_
    rw [←V.2]
    exact relKappa_relativeIndex V.1
  exact high.not_ge (wi.symm.trans_le cix)

/-- A native terminal chart with three relative points (four points after
adding the ν-base) needs a μ exponent of at least d·ω. -/
theorem mu_lower_for_native_four_host {R : Rows} (hR : presents (·≤2) false R)
    {α t : O} (aa : α<A) (ep : (ω:O)^α=α)
    (P : RelativeChainTop α 1 t)
    (mem : liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))) :
    (ω:O)^(nextEps α*ω)≤muVal R α := by
  let d := nextEps α
  have F := firstEpsOver_nextEps ep
  let v := nuVal R α (muVal R α)
  obtain ⟨g,mono,edges,last⟩ := P
  have tt : Triple α (g 0) (g 1) (g 2) :=
    ⟨mono (by decide : (0:Fin 3)<1),mono (by decide : (1:Fin 3)<2),
      edges 0 1 (by decide),edges 1 2 (by decide)⟩
  have lt := repeat_limit_le_triple_source F.base (nextEps_spec α) tt
  have E2 : nativeChainLast (n:=1)=(2:Fin 3) := by apply Fin.ext; rfl
  rw [E2] at last
  have Wt : d*(ω+1)*ω≤t := lt.trans (((mono (by decide : (0:Fin 3)<2)).le).trans_eq last)
  obtain ⟨η,_,E⟩ := muVal_exists_opow hR aa ep
  by_cases h : d*ω≤η
  · exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone h).trans_eq E.symm
  · have L := terminal_cap_lt_repeatedWall hR aa ep E.symm (lt_of_not_ge h)
    obtain ⟨a1,ai⟩ := admissible_epsilon ep
    have vi := nuVal_mem_nuSet hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)
    have hv : lh2 R v≤lhVal α :=
      (nuVal_le_lh2_le_lhVal hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)).2.1
    have tcap := (chart_adjunction hR aa ep vi.1.2).1 (mem.trans hv)
    have tcap' : t≤terminalCap R α η := by simpa only [terminalCap,←E] using tcap
    exact (L.not_ge (Wt.trans tcap')).elim

theorem native_four_chain_mu_lower {R : Rows} (hR : presents (·≤2) false R) :
    let α := nativeChainIndex 2
    (ω:O)^(nextEps α*ω)≤muVal R α := by
  let α := nativeChainIndex 2
  let v := nuVal R α (muVal R α)
  have aa := nativeChainIndex_lt_A 2
  obtain ⟨ep,lh,P⟩ := terminal_data_for_native_chain hR 1
  change lh2 R v=lhVal α at lh
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have vi := nuVal_mem_nuSet hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)
  have toprow : liftChart R α v (lowerChart R α v (lhVal α))≤lh2 R v := by
    rw [lh]
    exact (chart_adjunction hR aa ep vi.1.2).2 le_rfl
  exact mu_lower_for_native_four_host hR aa ep P toprow

#print axioms repeat_limit_le_triple_source
#print axioms terminal_cap_lt_repeatedWall
#print axioms mu_lower_for_native_four_host
#print axioms native_four_chain_mu_lower
end LogicUnity.CrossRepo.DotRelativeTripleWallNative
