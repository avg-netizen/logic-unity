import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalDonors
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRepaired

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalTransfinite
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
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
noncomputable section
set_option maxHeartbeats 3500000


theorem wide_cut_exp_lt_next {a δ : O} (E : IsEps a) (D : δ<nextEps a) :
    cutExp a δ<nextEps a := by
  have A := nextEps_isEps a
  have B := lt_nextEps a
  exact (principal_of_eps A) ((epsMult₁₉ A).1 B ((omega0_le_of_opow_self E).trans_lt B)) D

theorem wide_cut_grid_lt_next {a δ : O} (E : IsEps a) (D : δ<nextEps a) :
    cutGrid a δ<nextEps a :=
  (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (wide_cut_exp_lt_next E D)

theorem added_subbase_lt_next {a δ : O} (_E : IsEps a) (D : δ<a) :
    a+δ<nextEps a := (principal_of_eps (nextEps_isEps a)) (lt_nextEps a) (D.trans (lt_nextEps a))

theorem principal_tail_after_wide_grid {a q β : O} (E : IsEps a) (P : 0 < β)
    (βA : β<a) (B : q+(ω:O)^β<nextEps a) (W : relativeWallIndex a (cutGrid a q) ≤ cutGrid a q+a+1) :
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
  have XW : x < nextEps a := wide_cut_grid_lt_next E B
  have QW : g < nextEps a := le_self_add.trans_lt (X.symm.trans_lt XW)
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

theorem post_transfinite_grid_wall_bound {a : O} (E : IsEps a) :
    ∀ δ<a,relativeWallIndex a (cutGrid a (a+δ))≤cutGrid a (a+δ)+a+1 := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro B
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨q,rfl⟩|L
    · simp only [add_zero]
      have W := (raw_diagonal_adjacent_grid E).2.1
      change relativeWallIndex a (cutGrid a a)=a*(diagonalExp a+1) at W
      rw [W,mul_add_one]
      exact le_self_add
    · have Q := (Order.lt_succ q).trans B
      have J : cutGrid a (a+Order.succ q)=cutGrid a (a+q)+a := by
        rw [cutGrid,cutGrid,Order.succ_eq_add_one,←add_assoc,cutExp_succ,mul_add_one]
      rw [J,relativeWall_add_base E (wide_cut_grid_lt_next E (added_subbase_lt_next E Q))]
      have Abs : a+1+a=a+a := by
        rw [add_assoc,(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
      have Z := add_le_add_left (IH q (Order.lt_succ q) Q) a
      rw [add_assoc (cutGrid a (a+q)) a 1,add_assoc (cutGrid a (a+q)),Abs] at Z
      exact Z.trans (by rw [←add_assoc]; exact (lt_add_one _).le)
    · obtain ⟨q,Q,β,P,_,F,_⟩ := limit_index_aligned_last_power L
      have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
      have Eq : (a+q)+(ω:O)^β=a+δ := by rw [add_assoc,←F]
      have B' := Eq.trans_lt (added_subbase_lt_next E B)
      have G := (principal_tail_after_wide_grid E P βA B' (IH q Q (Q.trans B))).2.1
      rw [Eq] at G
      rw [G,add_assoc]
      exact (add_le_add_iff_left _).2 (βA.le.trans (lt_add_one a).le)

theorem raw_post_transfinite_limit_grid {a δ : O} (E : IsEps a) (B : δ<a) (L : IsSuccLimit δ) :
    ∃ β,β=logend δ ∧ 0<β ∧ β<a ∧ relKappa a (cutGrid a (a+δ))=cutGrid a (a+δ) ∧
      relativeWallIndex a (cutGrid a (a+δ))=cutGrid a (a+δ)+β ∧
      ReachWall (rel1 a) (cutGrid a (a+δ)) (cutGrid a (a+δ)+β) := by
  obtain ⟨q,Q,β,P,Align,F,_⟩ := limit_index_aligned_last_power L
  have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
  have Eq : (a+q)+(ω:O)^β=a+δ := by rw [add_assoc,←F]
  have G := principal_tail_after_wide_grid E P βA (Eq.trans_lt (added_subbase_lt_next E B))
    (post_transfinite_grid_wall_bound E q (Q.trans B))
  rw [Eq] at G
  obtain ⟨k,J⟩ := Align
  have F0 : δ=(ω:O)^β*(k+1) := by rw [F,J,mul_add_one]
  exact ⟨β,(logend_eq_of_last_power F0).symm,P,βA,G⟩

theorem raw_post_diagonal_positive_grid_exact_reach {a δ : O} (E : IsEps a)
    (P : 0<δ) (B : δ<a) :
    ReachWall (rel1 a) (cutGrid a (a+δ)) (cutGrid a (a+δ)+logend δ) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨t,rfl⟩|L
  · exact (P.ne' Z).elim
  · rw [Order.succ_eq_add_one,finite_logend_add_one,add_zero,cutGrid,←add_assoc,cutExp_succ]
    exact rel_isLh_succ_mul (one_lt_of_eps E).pos
  · obtain ⟨β,F,_,_,_,_,G⟩ := raw_post_transfinite_limit_grid E B L
    exact F ▸ G

def postMixedExp (a δ : O) : O := cutExp a (a+δ)
def postMixedIndex (a δ : O) : O := (ω:O)^postMixedExp a δ

theorem post_mixed_powerCap_exact {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) :
    ∀ δ : O,ω≤δ → δ<a → postMixedIndex a δ<muVal R a →
      powerCap R a (postMixedExp a δ)=a*(postMixedExp a δ+1) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro W B Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨t,rfl⟩|L
    · exact (omega0_pos.not_ge W).elim
    · have T : ω≤t := le_of_not_gt fun T=>W.not_gt
        ((Order.succ_eq_add_one t).trans_lt (isSuccLimit_omega0.add_one_lt T))
      have Eq : postMixedExp a (Order.succ t)=postMixedExp a t+1 := by
        simp only [postMixedExp,Order.succ_eq_add_one,←add_assoc,cutExp_succ]
      have Q0 : postMixedIndex a t<muVal R a := by
        change (ω:O)^postMixedExp a t<muVal R a
        change (ω:O)^postMixedExp a (Order.succ t)<muVal R a at Q
        rw [Eq] at Q
        exact ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans Q
      have J := IH t (Order.lt_succ t) T ((Order.lt_succ t).trans B) Q0
      change (ω:O)^postMixedExp a (Order.succ t)<muVal R a at Q
      rw [Eq] at Q ⊢
      rw [powerCap_succ hR AA E Q,J,mul_add_one a (postMixedExp a t+1)]
    · obtain ⟨β,_,BP,BA,_,G,_⟩ := raw_post_transfinite_limit_grid E B L
      have L0 : IsSuccLimit (postMixedExp a δ) := cutExp_limit a (isSuccLimit_add _ L)
      have D := nonterminal_limit_cap_exact hR AA E L0 Q
      have No : ¬∃ j,relativeWallIndex a (cutGrid a (a+δ))=a*(j+1) := by
        rw [G]
        rintro ⟨j,J⟩
        have Q : (cutGrid a (a+δ)+β)%a=0 := by rw [J,mul_mod]
        rw [cutGrid,mul_add_mod_self,Ordinal.mod_eq_of_lt BA] at Q
        exact BP.ne' Q
      have C := D.2 No
      change powerCap R a (postMixedExp a δ)=relativeWallIndex a (cutGrid a (a+δ))+a at C
      rw [G,add_assoc,(principal_of_eps E).add_eq_right BA] at C
      rw [C,mul_add_one]
      rfl

theorem post_mixed_nonterminal_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (W : ω≤δ) (B : δ<a)
    (Q : postMixedIndex a δ<muVal R a) :
    nuWidth R a (postMixedIndex a δ)=kappaVal R a*(postMixedExp a δ+1) := by
  have V := post_mixed_powerCap_exact hR AA E δ W B Q
  have K : powerWidthIdx R a (postMixedExp a δ)=postMixedExp a δ+1 :=
    mul_left_cancel₀ (one_lt_of_eps E).pos.ne' V
  change nuWidth R a ((ω:O)^postMixedExp a δ)=_
  rw [←powerWidthIdx_mul hR AA E Q,K]

theorem post_mixed_terminal_bounds {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (W : ω≤δ) (B : δ<a)
    (Q : muVal R a=postMixedIndex a δ) :
    a*postMixedExp a δ≤terminalCap R a (postMixedExp a δ) ∧
      terminalCap R a (postMixedExp a δ)<a*(postMixedExp a δ+1) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨t,rfl⟩|L
  · exact (omega0_pos.not_ge W).elim
  · have T : ω≤t := le_of_not_gt fun T=>W.not_gt
      ((Order.succ_eq_add_one t).trans_lt (isSuccLimit_omega0.add_one_lt T))
    have Eq : postMixedExp a (Order.succ t)=postMixedExp a t+1 := by
      simp only [postMixedExp,Order.succ_eq_add_one,←add_assoc,cutExp_succ]
    change muVal R a=(ω:O)^postMixedExp a (Order.succ t) at Q
    rw [Eq] at Q ⊢
    have Q0 : postMixedIndex a t<muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (postMixedExp a t))).trans_eq Q.symm
    obtain ⟨r,RB,C⟩ := terminal_succ_cap hR AA E Q.symm
    rw [post_mixed_powerCap_exact hR AA E t T ((Order.lt_succ t).trans B) Q0] at C
    rw [C,mul_add_one a (postMixedExp a t+1)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 RB⟩
  · obtain ⟨β,_,_,BA,_,G,_⟩ := raw_post_transfinite_limit_grid E B L
    have L0 : IsSuccLimit (postMixedExp a δ) := cutExp_limit a (isSuccLimit_add _ L)
    obtain ⟨w,W0,Lo,Hi⟩ := terminal_limit_root_wall hR AA E L0 Q.symm
    change w=relativeWallIndex a (cutGrid a (a+δ)) at W0
    rw [W0,G] at Lo Hi
    rw [add_assoc,(principal_of_eps E).add_eq_right BA] at Hi
    exact ⟨le_self_add.trans Lo,Hi.trans_eq (mul_add_one _ _).symm⟩

theorem post_mixed_exp_finite_succ (a : O) (n : ℕ) :
    postMixedExp a ((n+1:ℕ):O)=postExp a n := by
  rw [postMixedExp,postExp,diagonalExp,cutExp,cutExp,Nat.cast_succ,add_assoc,add_assoc]

theorem post_diagonal_positive_band_bar_geometry {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (P : 0<δ) (B : δ<a) :
    (postMixedIndex a δ<muVal R a →
      nuWidth R a (postMixedIndex a δ)=kappaVal R a*(postMixedExp a δ+1)) ∧
    (muVal R a=postMixedIndex a δ →
      a*postMixedExp a δ≤terminalCap R a (postMixedExp a δ) ∧
        terminalCap R a (postMixedExp a δ)<a*(postMixedExp a δ+1)) := by
  rcases lt_or_ge δ ω with F|F
  · obtain ⟨n,N⟩ := lt_omega0.1 F
    have NP : n≠0 := by intro Z; exact P.ne' (by simpa [Z] using N)
    obtain ⟨m,M⟩ := Nat.exists_eq_succ_of_ne_zero NP
    rw [N,M]
    unfold postMixedIndex
    rw [post_mixed_exp_finite_succ]
    exact ⟨post_nonterminal_width hR AA E,post_terminal_cap_bounds hR AA E⟩
  · exact ⟨post_mixed_nonterminal_width hR AA E F B,post_mixed_terminal_bounds hR AA E F B⟩

#print axioms principal_tail_after_wide_grid
#print axioms post_transfinite_grid_wall_bound
#print axioms raw_post_transfinite_limit_grid
#print axioms raw_post_diagonal_positive_grid_exact_reach
#print axioms post_mixed_powerCap_exact
#print axioms post_mixed_nonterminal_width
#print axioms post_mixed_terminal_bounds
#print axioms post_diagonal_positive_band_bar_geometry
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalTransfinite
