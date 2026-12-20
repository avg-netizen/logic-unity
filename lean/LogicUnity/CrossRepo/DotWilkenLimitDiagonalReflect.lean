import LogicUnity.CrossRepo.DotWilkenLimitDiagonalDetector
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonalReflect
open DotWilkenLimitDiagonalDetector
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw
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
open RnKappaIndex (laws)
theorem limit_carry_support {R : Rows} {x q : O} (J : LimitCarry R x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f → LimitCarry R (f x) (f q) := by
  obtain ⟨s,p,t,C,SP,PT,TQ,RP,RT,RQ,RX⟩ := J
  obtain ⟨D,DX,DS,B,Map⟩ := chain_support C
  let U := insert p (insert t (insert q D))
  have I {u : O} (D : u∈D) : u∈U :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem D))
  have PP : p∈U := Finset.mem_insert_self _ _
  have TT : t∈U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have QQ : q∈U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have XP := (chain_rows C).1.trans SP
  refine ⟨U,I DX,QQ,?_,?_⟩
  · intro y Y
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨XP.le,(PT.trans TQ).le⟩
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨(XP.trans PT).le,TQ.le⟩
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨(XP.trans (PT.trans TQ)).le,le_rfl⟩
    · exact ⟨(B _ Y).1,(B _ Y).2.trans (SP.trans (PT.trans TQ)).le⟩
  · intro f F
    exact ⟨f s,f p,f t,Map f
      ⟨(fun y Y z Z=>F.1 y (I Y) z (I Z)),
        (fun y Y z Z=>F.2.1 y (I Y) z (I Z)),(fun y Y z Z=>F.2.2 y (I Y) z (I Z))⟩,
      F.1 _ (I DS) _ PP SP,F.1 _ PP _ TT PT,F.1 _ TT _ QQ TQ,
      F.2.2 _ (I DX) _ PP RP,F.2.2 _ (I DX) _ TT RT,F.2.1 _ PP _ QQ RQ,
      F.2.1 _ (I DX) _ QQ RX⟩

theorem reflect_limit_carry {R : Rows} (hR : presents (·≤2) false R)
    {a q L : O} (H : R 1 a L) (T : q<L) (P : ∃ x,0<x ∧ LimitCarry R x q) :
    ∃ t<a,∃ x,0<x ∧ LimitCarry R x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := limit_carry_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f q,FA _ (I DQ),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

/-- A positive copy of the signed detector forces a genuinely earlier
carrier of the double-omega edge. -/
theorem limit_carry_forces_power {R : Rows} (hR : presents (·≤2) false R)
    {x q : O} (QH : q<nativeChainIndex 1) (X : 0<x) (P : LimitCarry R x q) :
    ∃ a<q,a≤nativeChainIndex 1 ∧ IsEps a ∧ a^(ω+ω)≤muVal R a := by
  have P0 := P
  obtain ⟨s,p,t,C,SP,PT,TQ,_,_,_,RX⟩ := P
  obtain ⟨y,z,w,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from F)
    ((DE.trans ES).le.trans (SP.trans (PT.trans TQ)).le) RX
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  obtain ⟨D,DX,DT,Bounds,Map⟩ := limit_carry_support P0
  have P' : LimitCarry R v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  exact ⟨a,W.base_lt,AH,E,limit_carry_read_grid hR AH E Cut W.admitted W.endpoint P'⟩

#print axioms limit_carry_support
#print axioms reflect_limit_carry
#print axioms limit_carry_forces_power
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonalReflect
