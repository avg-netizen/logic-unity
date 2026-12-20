import LogicUnity.CrossRepo.DotWilkenThirdDiagonalReflect
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalFinite
open DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalGrid
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgePostDiagonalFan (post_fan_base)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgePostDiagonalFan (post_fan_base)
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


/-- After a complete signed carry chain, count ordinary strict row-two marks. -/
def BandFan (R : Rows) (n : ℕ) (x : O) : ℕ→O→Prop
  | 0,p => CarryChain R x n p
  | m+1,p => ∃ s<p,BandFan R n x m s ∧ R 2 x p

theorem band_fan_rows {R : Rows} {n m : ℕ} {x p : O} (P : BandFan R n x m p) :
    x<p ∧ R 2 x p ∧ ∃ s≤p,CarryChain R x n s := by
  induction m generalizing p with
  | zero => exact ⟨(chain_rows P).1,(chain_rows P).2.1,p,le_rfl,P⟩
  | succ m IH =>
    obtain ⟨s,S,F,R2⟩ := P
    obtain ⟨X,_,t,T,J⟩ := IH F
    exact ⟨X.trans S,R2,t,T.trans S.le,J⟩

theorem band_fan_support {R : Rows} {n m : ℕ} {x p : O} (P : BandFan R n x m p) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ (∀ y∈U,x≤y ∧ y≤p) ∧
      ∀ f : O→O,IsCovering R U f→BandFan R n (f x) m (f p) := by
  induction m generalizing p with
  | zero => exact chain_support P
  | succ m IH =>
    obtain ⟨s,SP,F,R2⟩ := P
    obtain ⟨D,X,S,B,Map⟩ := IH F
    have I {y} (Y : y∈D) : y∈insert p D := Finset.mem_insert_of_mem Y
    have PP : p∈insert p D := Finset.mem_insert_self _ _
    refine ⟨insert p D,I X,PP,?_,?_⟩
    · intro y Y
      rcases Finset.mem_insert.1 Y with rfl|Y
      · exact ⟨(band_fan_rows F).1.le.trans SP.le,le_rfl⟩
      · exact ⟨(B _ Y).1,(B _ Y).2.trans SP.le⟩
    · intro f C
      exact ⟨f s,C.1 _ (I S) _ PP SP,Map f
        ⟨(fun a A b B=>C.1 a (I A) b (I B)),
         (fun a A b B=>C.2.1 a (I A) b (I B)),
         (fun a A b B=>C.2.2 a (I A) b (I B))⟩,C.2.2 _ (I X) _ PP R2⟩

theorem band_fan_support_end {R : Rows} {n m : ℕ} {x p t : O}
    (P : BandFan R n x m p ∧ p≤t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→BandFan R n (f x) m (f p) ∧ f p≤f t := by
  obtain ⟨U,X,Y,B,F⟩ := band_fan_support P.1
  have I {v} (V : v∈U) : v∈insert t U := Finset.mem_insert_of_mem V
  refine ⟨insert t U,I X,I Y,Finset.mem_insert_self _ _,?_,?_⟩
  · intro y Y'
    rcases Finset.mem_insert.1 Y' with rfl|Y'
    · exact ⟨(B p Y).1.trans P.2,le_rfl⟩
    · exact ⟨(B y Y').1,(B y Y').2.trans P.2⟩
  · intro f C
    refine ⟨F f ⟨(fun p U q V=>C.1 p (I U) q (I V)),
      (fun p U q V=>C.2.1 p (I U) q (I V)),(fun p U q V=>C.2.2 p (I U) q (I V))⟩,?_⟩
    rcases P.2.lt_or_eq with L|L
    · exact (C.1 _ (I Y) _ (Finset.mem_insert_self _ _) L).le
    · exact (congrArg f L).le

theorem band_finite_exp (n m : ℕ) (a : O) :
    bandExp n a (m:O)=edge a (n+1)+((m:O)+1) := by
  rw [bandExp,modeExp,if_pos (natCast_lt_omega0 m)]

theorem band_fan_grid {R : Rows} (hR : presents (·≤2) false R) {a ξ : O}
    (AA : a<A) (E : IsEps a) (Q : ξ≤muVal R a)
    {n m : ℕ} {p : O} (P : BandFan R n (nuVal R a ξ) m p) :
    ∃ j,p=nuVal R a ξ+kappaVal R a*j ∧ bandExp n a (m:O)≤j := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  induction m generalizing p with
  | zero =>
    obtain ⟨j,J,X⟩ := chain_grid hR AA E Q P
    exact ⟨j,J,by rw [band_finite_exp,Nat.cast_zero,zero_add]; exact add_one_le_of_lt X⟩
  | succ m IH =>
    obtain ⟨s,S,F,R2⟩ := P
    obtain ⟨k,X,Y⟩ := IH F
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 R2
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PP.2 (in_bar_lower PP.1)
    have KJ := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (X.symm.trans_lt (S.trans_eq J)))
    refine ⟨j,J,?_⟩
    rw [band_finite_exp] at Y ⊢
    rw [Nat.cast_succ,←add_assoc]
    exact add_one_le_of_lt (Y.trans_lt KJ)

theorem band_realize_fan {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (n m : ℕ) (B : nuVal R a ξ+bandGrid n a (m:O)∈blockJBar R a ξ) :
    BandFan R n (nuVal R a ξ) m (nuVal R a ξ+bandGrid n a (m:O)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  induction m with
  | zero =>
    rw [bandGrid,band_finite_exp,Nat.cast_zero,zero_add] at B ⊢
    exact chain_in_bar hR AH E Q n B
  | succ m IH =>
    have SP : nuVal R a ξ+bandGrid n a (m:O)<nuVal R a ξ+bandGrid n a ((m+1:ℕ):O) := by
      rw [bandGrid,bandGrid,band_finite_exp,band_finite_exp,Nat.cast_succ]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
        ((add_lt_add_iff_left _).2 (lt_add_one ((m:O)+1))))
    have V := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
    have Va : a∣nuVal R a ξ := (congrArg (fun k=>k∣nuVal R a ξ) K).mp V
    exact ⟨_,SP,IH (bar_bounds B le_self_add SP.le),
      (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
        ⟨B,by rw [K]; exact dvd_add Va (dvd_mul_right a _)⟩⟩

def band_finite_marker {R : Rows} (hR : presents (·≤2) false R) (n m : ℕ) :
    BandMarker n R (m:O) where
  test x p t := BandFan R n x m p ∧ p≤t
  bounds := by
    rintro x p t ⟨F,U⟩
    obtain ⟨XP,R2,s,SP,S⟩ := band_fan_rows F
    obtain ⟨d,DS,D⟩ := chain_start S
    obtain ⟨d',D',y,z,w,q,_,G,L,P,_⟩ := post_fan_base (n:=0) D
    exact ⟨XP,U,R2,y,z,w,q,G,(L.trans P).le.trans (D'.trans (DS.trans (SP.trans U)))⟩
  support := band_fan_support_end
  realize := by
    rintro a r ⟨D,AH,E,Q⟩ _ W
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    exact ⟨band_realize_fan hR AH E Q n m (bandRoom_in_bar hR AA E K D Q W le_self_add),le_self_add⟩
  read := by
    rintro a ξ p t D AH E Cut Q _ ⟨F,_⟩
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    obtain ⟨j,J,JP⟩ := band_fan_grid hR AA E Q F
    have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 (band_fan_rows F).2.1).1
    have low : (ω:O)^edge a (n+1)≤muVal R a := le_of_not_gt fun Small=>by
      have L := before_edge hR AA E Cut Small Q Z J
      exact L.not_ge (le_self_add.trans JP)
    refine ⟨le_of_not_gt fun Small=>?_,fun _=>?_⟩
    · obtain ⟨_,L⟩ := band_grid_read hR AA E D low Small.le Q Z J
      exact Small.ne (L (JP.antisymm' (band_grid_read hR AA E D low Small.le Q Z J).1)).2
    · rw [J,K,bandGrid]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right JP _)
  baseline := by
    rintro a ⟨D,AH,E,Q⟩
    rw [finite_logend,lhVal_zero]
    exact bandRoom_zero hR AH E D Q

#print axioms band_fan_grid
#print axioms band_realize_fan
#print axioms band_finite_marker
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalFinite
