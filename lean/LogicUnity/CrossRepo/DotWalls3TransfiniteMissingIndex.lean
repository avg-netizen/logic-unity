import LogicUnity.CrossRepo.DotWalls3TransfiniteBase
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence

/-! Localize Carlson's exact second recurrence and epsilon argument
to the first *missing* positive hard-wall index. No global WALLS3
hypothesis is used: every earlier wall is canonical by minimality. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open RnGeneralCarlsonRecurrence
open RnCarlsonRecurrence (exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem root_le root_lt_root_iff root_eq_of_isLh wall_of_isLh)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination
open scoped Ordinal

theorem least_missing_wall_index_epsilon {n:ℕ} (hn:2≤n) {H₀:O}
    (hB₀:H₀<coreBoundN n)
    (hmin:IsLeastNonPosWall (canon (· ≤ n) false) n H₀):
    ∃ lam < thetaB (canon (· ≤ n) false) (coreBoundN n),
      lhB (canon (· ≤ n) false) (coreBoundN n) lam=H₀ ∧ ω^lam=lam := by
  have hn1:1≤n:=by omega
  let rows:=canon (· ≤ n) false
  let B:=coreBoundN n
  let δ:=prevWallSup rows H₀
  have hR:presents (· ≤ n) false rows:=presents_canon _ _
  have L:=rowsN_laws1 hR hn1
  have hB:=coreBoundN_add_indecomp hn1
  obtain ⟨lam,lamB,hlam⟩:=exists_index_of_mem_wallsBelow (rows:=rows) (B:=B) ⟨hB₀,hmin.1⟩
  have earlier:∀ b < lam,lhB rows B b∈canonicalRange n:=by
    intro b bl
    rw [←posMinSet_eq_canonicalRange hn1 hR]
    exact hmin.2.2 _ (hlam ▸ lhB_strictMono bl lamB) (lhB_wall (bl.trans lamB))
  have hp:0 < lam:=by
    by_contra! z
    have eq:lam=0:=le_antisymm z zero_le
    rw [eq,lhB_zero hR hn1 hB.1] at hlam
    exact hmin.2.1 (hlam ▸ zero_mem_posMinSet hR hn1)
  have ext:∀ b < lam,b+1 < lam:=by
    intro b bl
    have p:lhB rows B b∈PosMinSet rows n:=by rw [posMinSet_eq_canonicalRange hn1 hR];exact earlier b bl
    have p1:=add_one_mem_posMinSet hR hn1 p
    have hw1:HardWall rows (lhB rows B b+1):=
      signedMinSet_subset_hardWall hR hn1 (posMinSet_subset_signedMinSet rows n p1)
    have ltH:lhB rows B b+1 < H₀:=
      lt_of_le_of_ne (Order.add_one_le_of_lt (hlam ▸ lhB_strictMono bl lamB)) (fun eq=>hmin.2.1 (eq ▸ p1))
    obtain ⟨c,cb,ec⟩:=exists_index_of_mem_wallsBelow (rows:=rows) (B:=B) ⟨ltH.trans hB₀,hw1⟩
    have bc:b < c:=by
      by_contra! cb'
      rcases cb'.lt_or_eq with h|h
      · exact (lt_add_one (lhB rows B b)).not_ge (ec ▸ (lhB_strictMono h (bl.trans lamB)).le)
      · exact (lt_add_one (lhB rows B b)).ne (h ▸ ec)
    have cl:c < lam:=by
      by_contra! lc
      rcases lc.lt_or_eq with h|h
      · exact ltH.not_ge (ec ▸ (hlam ▸ (lhB_strictMono h cb).le))
      · exact ltH.ne (by rw [←ec,←hlam,h])
    exact (Order.add_one_le_of_lt bc).trans_lt cl
  have lim:Order.IsSuccLimit lam:=Ordinal.isSuccLimit_iff.2
    ⟨hp.ne',fun b cov=>cov.2 (lt_add_one b) (ext b cov.1)⟩
  have δlt:δ<H₀:=leastNonPosWall_sup_lt hR hn1 hmin
  have δmin:Min1 (rows 1) δ:=leastNonPosWall_sup_min1 hR hn1 hmin
  have δendpoint:IsLh (rows 1) δ H₀:=leastNonPosWall_isLh hR hn1 hmin
  have δroot:root (rows 1) H₀=δ:=leastNonPosWall_root_eq_sup hR hn1 hmin
  have δω:δ*ω≤H₀:=(leastNonPosWall_absorb_sup hR hn1 hmin).2.2
  have reachEarlier:∀ b < lam,rows 1 δ (δ+lhB rows B b+1):=by
    intro b bl
    have hb:lhB rows B b < H₀:=hlam ▸ lhB_strictMono bl lamB
    have hδb:lhB rows B b<δ:=by
      by_contra! ge
      exact leastNonPosWall_no_hardWall_between hR hn1 hmin ge hb (lhB_wall (bl.trans lamB))
    have δpos:0<δ:=(leastNonPosWall_sup_isLimitOfHardWalls hR hn1 hmin).1
    have δ2:δ*2≤δ*ω:=mul_le_mul_right (by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le) δ
    have d1:δ+lhB rows B b+1≤δ+δ:=by
      rw [add_assoc]
      exact (add_le_add_iff_left _).2 (Order.add_one_le_of_lt hδb)
    have d2:δ+δ=δ*2:=by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
    have d3:δ+δ≤δ*ω:=by rw [d2];exact δ2
    exact rowOne_between hR hn1 (le_self_add.trans le_self_add)
      (d1.trans (d3.trans δω)) δendpoint.1
  refine ⟨lam,lamB,hlam,le_antisymm ?_ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)⟩
  refine (Order.isNormal_iff.1 (Ordinal.isNormal_opow Ordinal.one_lt_omega0)).2 _ lim _ fun β hβ=>?_
  by_contra! fails
  have hpow:lam≤ω^β:=fails.le
  rcases eq_zero_or_pos β with rfl|βpos
  · rw [Ordinal.opow_zero] at hpow
    exact (by simpa using ext 0 hp : (1:O) < lam).not_ge hpow
  have βB:=hβ.trans lamB
  have vpos:0 < lhB rows B β:=by
    rw [←lhB_zero hR hn1 hB.1]
    exact lhB_strictMono βpos βB
  obtain ⟨κ',hκ',H',hH',κmin,κlh,large⟩:=
    exists_smaller_component_ge_canonicalN hn δmin (δlt.trans hB₀).le
      (earlier β hβ) vpos (reachEarlier β hβ)
  have hw':Wall (rows 1) H':=wall_of_isLh L κmin κlh
  have root':root (rows 1) H'=κ':=root_eq_of_isLh L κmin κlh
  have H'lt:H'<H₀:=(root_lt_root_iff L hw' hmin.1).1 (by rw [root',δroot];exact hκ')
  obtain ⟨η,ηB,hη⟩:=exists_index_of_mem_wallsBelow (rows:=rows) (B:=B) ⟨hH',hw'⟩
  have ηlt:η<lam:=by
    by_contra! he
    rcases he.lt_or_eq with h|h
    · exact H'lt.not_ge (hη ▸ (hlam ▸ (lhB_strictMono h ηB).le))
    · exact H'lt.ne (by rw [←hη,←hlam,h])
  have ηpow:η<ω^β:=ηlt.trans_le hpow
  have κeq:κ'=kappaB rows B η:=by unfold kappaB;rw [hη,root']
  rcases eq_zero_or_pos η with rfl|ηpos
  · rw [lhB_zero hR hn1 hB.1] at hη
    rw [←hη,Ordinal.zero_sub] at large
    exact vpos.not_ge large
  obtain ⟨γ,α,decomp,_⟩:=exists_add_opow_last η ηpos
  have αβ:α<β:=(Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
    ((decomp ▸ (le_add_self:ω^α≤γ+ω^α)).trans_lt ηpow)
  have αpow:ω^α<thetaB rows B:=
    (decomp ▸ (le_add_self:ω^α≤γ+ω^α)).trans_lt ηB
  have γB:γ<thetaB rows B:=(decomp ▸ (le_self_add:γ≤γ+ω^α)).trans_lt ηB
  have recEq:lhB rows B (ω^α)=kappaB rows B (ω^α)+lhB rows B α:=
    secondRecurrenceN_of_mem_canonicalRange_below hn α αpow
      (fun ξ hξ=>earlier ξ (hξ.trans_lt (αβ.trans hβ)))
  have sub:H'-κ'=lhB rows B α:=by
    rw [←hη,κeq,decomp,lhB_add hR hn hB γB αpow,
      kappaB_add hR hn hB γB αpow (Ordinal.opow_pos α Ordinal.omega0_pos),
      recEq,←add_assoc,Ordinal.add_sub_cancel]
  rw [sub] at large
  exact (lhB_strictMono αβ βB).not_ge large

#print axioms least_missing_wall_index_epsilon
end LogicUnity.CrossRepo.DotWalls3Transfinite
