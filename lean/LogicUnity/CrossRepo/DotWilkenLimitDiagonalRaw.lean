import LogicUnity.CrossRepo.DotWilkenLimitDiagonalLocation
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
def limitEdge (a : O) : O := a*(ω+ω)

theorem limit_edge_pow {a : O} (E : IsEps a) :
    (ω:O)^limitEdge a=a^(ω+ω) := by
  rw [limitEdge,opow_mul,show (ω:O)^a=a from E]

theorem limit_edge_isSuccLimit {a : O} (E : IsEps a) : IsSuccLimit (limitEdge a) :=
  (isNormal_mul_right (one_lt_of_eps E).pos).map_isSuccLimit (isSuccLimit_add ω isSuccLimit_omega0)

theorem edges_cofinal_limit {a u : O} (E : IsEps a) (U : u<limitEdge a) :
    ∃ n : ℕ,u<edge a (n+1) := by
  let f : O→O := (a*·)
  have N : IsNormal f := isNormal_mul_right (one_lt_of_eps E).pos
  change u<f (ω+ω) at U
  rw [N.apply_of_isSuccLimit (isSuccLimit_add ω isSuccLimit_omega0)] at U
  obtain ⟨v,V⟩ := Ordinal.lt_iSup_iff.1 U
  have Z (n : ℕ) : edge a n=f (ω+(n:O)) := by simp only [edge,cutExp,f,mul_add]
  rcases lt_or_ge v.1 ω with L|L
  · exact ⟨0,V.trans_le ((N.monotone (L.le.trans le_self_add)).trans_eq (Z 1).symm)⟩
  obtain ⟨s,S⟩ := exists_add_of_le L
  obtain ⟨n,rfl⟩ := lt_omega0.1 ((add_lt_add_iff_left _).1
    (S.symm.trans_lt (show v.1<ω+ω from v.2)))
  exact ⟨n,V.trans_le ((N.monotone (S.trans_le ((add_le_add_iff_left _).2
    (by rw [Nat.cast_succ]; exact (lt_add_one (n:O)).le)))).trans_eq (Z (n+1)).symm)⟩

theorem raw_limit_edge {a : O} (E : IsEps a) :
    let g := a*limitEdge a
    relKappa a g=g ∧ relativeWallIndex a g=g+a+1 ∧
      ReachWall (rel1 a) g (g+a+1) := by
  let g := a*limitEdge a
  let β := a+1
  let d := a*(ω:O)^β
  have ap := (one_lt_of_eps E).pos
  have A0 := addIndec_of_eps E
  have C := nextEps_isEps a
  have ac := lt_nextEps a
  have bc := (NativeMuFirstLevel.eps_limit C (one_lt_of_eps C).pos).add_one_lt ac
  have dc : d<nextEps a := (epsMult₁₉ C).1 ac
    (((isNormal_opow one_lt_omega0).strictMono bc).trans_eq C)
  have G : g=d+d := by
    simp only [g,limitEdge,β,d,mul_add,opow_add,opow_one,show (ω:O)^a=a from E]
  have gc := G.trans_lt ((principal_of_eps C) dc dc)
  have dk : relKappa a d=d := relKappa_mul_opow_eq A0 _ (belowRelEps_of_lt_nextEps A0.pos (nextEps_spec a) dc)
  have Ar := relativeWall_add_base (x:=0) E (ap.trans ac)
  have Wβ : relativeWallIndex a β=β := by
    have H := relativeWall_add_subbase E ac ((one_lt_of_eps E) : (1:O)<a)
    have Wa : relativeWallIndex a a=a := by simpa only [relativeWall_lt_base E ap,zero_add] using Ar
    change relativeWallIndex a (a+1)=a+1
    rw [H,Wa]
  have D : relativeWallIndex a d=d+β := by
    change relativeWallIndex a (a*(ω:O)^β)=_
    rw [relativeWall_principal_grid E dc,Wβ]
  have c : β<d := by
    have T : (ω:O)^β=a*ω := by change (ω:O)^(a+1)=_; rw [opow_add,opow_one,show (ω:O)^a=a from E]
    have H : a+1<a*ω := by
      calc
        a+1 < a+a := (add_lt_add_iff_left _).2 (one_lt_of_eps E)
        _ = a*2 := (Ordinal.mul_two a).symm
        _ ≤ a*ω := mul_le_mul_right (by simpa using (natCast_lt_omega0 2).le) a
    exact H.trans_le (T.symm.trans_le (by
      conv_lhs => rw [←one_mul ((ω:O)^β)]
      exact mul_le_mul_left (one_lt_of_eps E).le _))
  have DP : IsPrincipal (·+·) d := by
    change IsPrincipal (·+·) (a*(ω:O)^β)
    rw [←show (ω:O)^a=a from E,←opow_add]
    exact isPrincipal_add_omega0_opow _
  have Wg : relativeWallIndex a g=g+a+1 := by
    rw [G,relativeWall_add E (G.symm.trans_lt gc),D,add_assoc d β (d+β),←add_assoc β d β,
      DP.add_eq_right c,←add_assoc]
    change d+d+(a+1)=_
    rw [←add_assoc]
  obtain ⟨HD,BD⟩ := has_below_nextEps A0 (nextEps_spec a) dc
  obtain ⟨HG,BG⟩ := has_below_nextEps A0 (nextEps_spec a) gc
  have F := (relLh_mul_add_opow_shift (q₀:=(ω:O)^β) (β:=β) A0
    (lt_add_one a).bot_lt HD BD HD BD).2
  rw [mul_add,←show d=a*(ω:O)^β from rfl,←G] at F
  change relativeWallIndex a g-relKappa a g=relativeWallIndex a d-relKappa a d at F
  rw [Wg,D,dk,Ordinal.add_sub_cancel] at F
  have L : relKappa a g≤g+a+1 := (relKappa_le_relLh A0.pos BG).trans_eq Wg
  have C0 := Ordinal.add_sub_cancel_of_le L
  rw [F] at C0
  change relKappa a g+(a+1)=g+a+1 at C0
  rw [←add_assoc (relKappa a g) a 1] at C0
  have C1 : relKappa a g+a=g+a := Order.succ_injective
    (by simpa only [Order.succ_eq_add_one] using C0)
  obtain ⟨j,J⟩ := (relKappa_dvd_iff A0 g HG).2 (dvd_mul_right _ _)
  have C2 : j+1=limitEdge a+1 := mul_left_cancel₀ ap.ne'
    (by rw [mul_add_one,mul_add_one,←J]; exact C1)
  have K : relKappa a g=g := J.trans (congrArg (a*·)
    (Order.succ_injective (by simpa only [Order.succ_eq_add_one] using C2)))
  refine ⟨K,Wg,?_⟩
  have H := relLh_spec A0.pos BG
  change ReachWall (rel1 a) (relKappa a g) (relativeWallIndex a g) at H
  rwa [K,Wg] at H

#print axioms edges_cofinal_limit
#print axioms raw_limit_edge
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw
