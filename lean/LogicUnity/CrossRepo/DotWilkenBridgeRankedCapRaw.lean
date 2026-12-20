import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRepaired

namespace LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRaw
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3500000

abbrev ReachWall (r : O→O→Prop) (x y : O) : Prop := r x y ∧ ∀ ⦃z : O⦄,r x z→z≤y

def cutExp (a δ : O) : O := a*ω+δ
def cutGrid (a δ : O) : O := a*cutExp a δ

theorem cut_exp_lt_next {a δ : O} (E : IsEps a) (DA : δ < a) : cutExp a δ < nextEps a := by
  have J := lt_nextEps a
  have W := (omega0_le_of_opow_self E).trans_lt J
  have B := nextEps_isEps a
  exact (principal_of_eps B) ((epsMult₁₉ B).1 J W) (DA.trans J)

theorem cut_grid_lt_next {a δ : O} (E : IsEps a) (DA : δ < a) : cutGrid a δ < nextEps a :=
  (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (cut_exp_lt_next E DA)

theorem zero_cut_wall {a : O} (E : IsEps a) :
    relativeWallIndex a (cutGrid a 0)=cutGrid a 0+a+1 := by
  have a1 := one_lt_of_eps E
  have aW := lt_nextEps a
  have R0 : relativeWallIndex a a=a := by
    have J := relativeWall_add_base (x:=0) E (a1.pos.trans aW)
    simpa only [relativeWall_lt_base E a1.pos,zero_add] using J
  have R1 : relativeWallIndex a (a+1)=a+1 := by
    rw [relativeWall_add_subbase E aW a1,R0]
  have AE : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
  have GW : a*(ω:O)^(a+1) < nextEps a := by
    rw [AE]
    simpa only [cutGrid,cutExp,add_zero] using cut_grid_lt_next E a1.pos
  have Y := relativeWall_principal_grid E GW
  rw [AE,R1,←add_assoc] at Y
  simpa only [cutGrid,cutExp,add_zero] using Y

theorem wall_of_principal_tail {a β : O} (E : IsEps a) (B : β < a) :
    let z := a*(ω:O)^β
    z < nextEps a ∧ relKappa a z=z ∧ relativeWallIndex a z=z+β := by
  let z := a*(ω:O)^β
  have W : (ω:O)^β < a := ((isNormal_opow one_lt_omega0).strictMono B).trans_eq E
  have Z : z < nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (W.trans (lt_nextEps a))
  have A := addIndec_of_eps E
  exact ⟨Z,relKappa_mul_opow_eq A β (belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) Z),
    by rw [relativeWall_principal_grid E Z,relativeWall_lt_base E B]⟩

theorem principal_tail_after_cut_grid {a q β : O} (E : IsEps a) (P : 0 < β)
    (B : q+(ω:O)^β < a) (W : relativeWallIndex a (cutGrid a q) ≤ cutGrid a q+a+1) :
    let δ := q+(ω:O)^β
    relKappa a (cutGrid a δ)=cutGrid a δ ∧
      relativeWallIndex a (cutGrid a δ)=cutGrid a δ+β ∧
        ReachWall (rel1 a) (cutGrid a δ) (cutGrid a δ+β) := by
  let z := a*(ω:O)^β
  let g := cutGrid a q
  let δ := q+(ω:O)^β
  let x := cutGrid a δ
  have ap := (one_lt_of_eps E).pos
  have A := addIndec_of_eps E
  have X : x=g+z := by simp only [x,g,z,δ,cutGrid,cutExp,←add_assoc,mul_add]
  have XW : x < nextEps a := cut_grid_lt_next E B
  have QW : g < nextEps a := le_self_add.trans_lt (X.symm.trans_lt XW)
  have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans le_add_self).trans_lt B
  obtain ⟨ZW,ZK,ZL⟩ := wall_of_principal_tail E βA
  have ZP : IsPrincipal (·+·) z := by
    change IsPrincipal (·+·) (a*(ω:O)^β)
    rw [←show (ω:O)^a=a from E,←opow_add]
    exact isPrincipal_add_omega0_opow _
  have LZ : a+1 < z := by
    have A0 : a+1 < a*ω := by
      have X := (add_lt_add_iff_left a).2 (one_lt_of_eps E)
      rw [←Ordinal.mul_two] at X
      exact X.trans ((isNormal_mul_right ap).strictMono
        (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
    exact A0.trans_le (mul_le_mul_right (by
      conv_lhs => rw [←opow_one (ω:O)]
      exact (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 P)) a)
  obtain ⟨Q,QB⟩ := has_below_nextEps A (nextEps_spec a) QW
  obtain ⟨Z,ZB⟩ := has_below_nextEps A (nextEps_spec a) ZW
  obtain ⟨Ki,KB⟩ := has_below_nextEps A (nextEps_spec a) XW
  have GW : g ≤ relativeWallIndex a g := (le_relKappa Q).trans (relKappa_le_relLh A.pos QB)
  have Aabs : relativeWallIndex a g+z=g+z := by
    apply le_antisymm _ (add_le_add_left GW z)
    exact (add_le_add_left W z).trans (by rw [add_assoc g a 1,add_assoc g,ZP.add_eq_right LZ])
  have Rel : relativeWallIndex a x=x+β := by
    rw [X,relativeWall_add E (X.symm.trans_lt XW),ZL,←add_assoc,Aabs]
  have D := (relLh_mul_add_opow_shift (q₀:=cutExp a q) (β:=β) A P Q QB Z ZB).2
  rw [show a*(cutExp a q+(ω:O)^β)=x by rw [X]; exact mul_add _ _ _] at D
  change relativeWallIndex a x-relKappa a x=relativeWallIndex a z-relKappa a z at D
  rw [Rel,ZL,ZK,Ordinal.add_sub_cancel] at D
  have κle := relKappa_le_relLh A.pos KB
  change relKappa a x ≤ relativeWallIndex a x at κle
  rw [Rel] at κle
  have Eq := Ordinal.add_sub_cancel_of_le κle
  rw [D] at Eq
  obtain ⟨m,J⟩ := (relKappa_dvd_iff A x Ki).2 (dvd_mul_right _ _)
  have EQ := congrArg (·/a) Eq
  rw [J,Ordinal.mul_add_div _ ap.ne',Ordinal.div_eq_zero_of_lt βA,add_zero] at EQ
  change m=(a*cutExp a δ+β)/a at EQ
  rw [Ordinal.mul_add_div _ ap.ne',Ordinal.div_eq_zero_of_lt βA,add_zero] at EQ
  have K : relKappa a x=x := J.trans (congrArg (a*·) EQ)
  have H := relLh_spec A.pos KB
  change ReachWall (rel1 a) (relKappa a x) (relativeWallIndex a x) at H
  rw [K,Rel] at H
  exact ⟨K,Rel,H⟩

theorem all_cut_grid_wall_bound {a : O} (E : IsEps a) :
    ∀ δ < a,relativeWallIndex a (cutGrid a δ) ≤ cutGrid a δ+a+1 := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro B
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨q,rfl⟩|L
    · exact (zero_cut_wall E).le
    · have Q := (Order.lt_succ q).trans B
      have S : cutGrid a (Order.succ q)=cutGrid a q+a := by
        rw [cutGrid,cutExp,Order.succ_eq_add_one,←add_assoc,mul_add_one]
        rfl
      rw [S,relativeWall_add_base E (cut_grid_lt_next E Q)]
      have Abs : a+1+a=a+a := by
        rw [add_assoc,(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
      have Z := add_le_add_left (IH q (Order.lt_succ q) Q) a
      rw [add_assoc (cutGrid a q) a 1,add_assoc (cutGrid a q),Abs] at Z
      exact Z.trans (by rw [←add_assoc]; exact (lt_add_one _).le)
    · obtain ⟨q,Q,β,P,_,F,_⟩ := limit_index_aligned_last_power L
      have G := (principal_tail_after_cut_grid E P (F.symm.trans_lt B) (IH q Q (Q.trans B))).2.1
      have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
      rw [←F] at G
      rw [G,add_assoc]
      exact (add_le_add_iff_left _).2 (βA.le.trans (lt_add_one a).le)

theorem raw_cut_grid_of_limit {a δ : O} (E : IsEps a) (B : δ < a) (L : IsSuccLimit δ) :
    ∃ β,0 < β ∧ β < a ∧ (ω:O)^β ≤ δ ∧
      relKappa a (cutGrid a δ)=cutGrid a δ ∧
      relativeWallIndex a (cutGrid a δ)=cutGrid a δ+β ∧
        ReachWall (rel1 a) (cutGrid a δ) (cutGrid a δ+β) := by
  obtain ⟨q,Q,β,P,_,F,_⟩ := limit_index_aligned_last_power L
  have T : (ω:O)^β ≤ δ := F ▸ le_add_self
  have G := principal_tail_after_cut_grid E P (F.symm.trans_lt B)
    (all_cut_grid_wall_bound E q (Q.trans B))
  rw [←F] at G
  exact ⟨β,P,((Ordinal.right_le_opow β one_lt_omega0).trans T).trans_lt B,T,G⟩

theorem raw_grid_wall_at_principal_limit {a η : O} (E : IsEps a) (P : 0 < η) (B : η < a) :
    let δ := (ω:O)^η
    relKappa a (cutGrid a δ)=cutGrid a δ ∧
    relativeWallIndex a (cutGrid a δ)=cutGrid a δ+η ∧
      ReachWall (rel1 a) (cutGrid a δ) (cutGrid a δ+η) := by
  have X := principal_tail_after_cut_grid (q:=0) E P
    (by simpa only [zero_add] using ((isNormal_opow one_lt_omega0).strictMono B).trans_eq E)
    (zero_cut_wall E).le
  simpa only [zero_add] using X

#print axioms all_cut_grid_wall_bound
#print axioms raw_cut_grid_of_limit
#print axioms raw_grid_wall_at_principal_limit
end
end LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRaw
