import LogicUnity.CrossRepo.WilkenLocationRangeBound

/-!
# Finite diagrams detecting a prescribed number of diagonal reaches
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePostDiagonalTransfinite DotWilkenBridgeMixedCapGeometry
open DotAnswerCoreWall (native_kappa_gt_one on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalFan DotWilkenBridgePostDiagonalRealize
open DotWilkenBridgeMixedCapExact
open RnKappaIndex (laws)
noncomputable section
set_option maxHeartbeats 5400000

/-- Stage zero includes one diagonal reach. Each subsequent pair marks
another row-one reach in the row-two grid above the same root. -/
def CarryChain (R : Rows) (x : O) : ℕ→O→Prop
  | 0,t => LaterGridCarry R x t
  | n+1,t => ∃ s p,CarryChain R x n s ∧ s<p ∧ p<t ∧
    R 2 x p ∧ R 2 x t ∧ R 1 p t ∧ R 1 x t

theorem chain_rows {R : Rows} {n : ℕ} {x t : O} (P : CarryChain R x n t) :
    x<t ∧ R 2 x t ∧ R 1 x t := by
  induction n generalizing t with
  | zero => exact post_fan_root_and_rows (n:=0) P
  | succ n IH =>
    obtain ⟨s,p,F,G,H,_,U,_,V⟩ := P
    exact ⟨(IH F).1.trans (G.trans H),U,V⟩

theorem chain_start {R : Rows} {n : ℕ} {x t : O} (P : CarryChain R x n t) :
    ∃ e≤t,LaterGridCarry R x e := by
  induction n generalizing t with
  | zero => exact ⟨t,le_rfl,P⟩
  | succ n IH =>
    obtain ⟨s,p,F,G,H,_⟩ := P
    obtain ⟨e,E,U⟩ := IH F
    exact ⟨e,E.trans (G.trans H).le,U⟩

theorem chain_support {R : Rows} {n : ℕ} {x t : O} (P : CarryChain R x n t) :
    ∃ Y : Finset O,x∈Y ∧ t∈Y ∧ (∀ u∈Y,x≤u ∧ u≤t) ∧
      ∀ f : O→O,IsCovering R Y f→CarryChain R (f x) n (f t) := by
  induction n generalizing t with
  | zero => exact post_fan_support (n:=0) P
  | succ n IH =>
    obtain ⟨s,p,F,G,H,Rp,Rt,Rpt,Rxt⟩ := P
    obtain ⟨D,DX,DS,Bounds,M⟩ := IH F
    let Y := insert p (insert t D)
    have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem U)
    have TY : t∈Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have PY : p∈Y := Finset.mem_insert_self _ _
    refine ⟨Y,I DX,TY,?_,?_⟩
    · intro u U
      have xp := (Bounds _ DS).1.trans_lt G
      rcases Finset.mem_insert.1 U with rfl|U
      · exact ⟨xp.le,H.le⟩
      rcases Finset.mem_insert.1 U with rfl|U
      · exact ⟨(xp.trans H).le,le_rfl⟩
      exact ⟨(Bounds _ U).1,(Bounds _ U).2.trans (G.trans H).le⟩
    · intro f C
      exact ⟨f s,f p,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
        (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩,
        C.1 _ (I DS) _ PY G,C.1 _ PY _ TY H,C.2.2 _ (I DX) _ PY Rp,
        C.2.2 _ (I DX) _ TY Rt,C.2.1 _ PY _ TY Rpt,C.2.1 _ (I DX) _ TY Rxt⟩

theorem reflect_chain {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {n : ℕ} (H : R 1 a L) (T : t<L) (P : ∃ x,0<x ∧ CarryChain R x n t) :
    ∃ e<a,∃ x,0<x ∧ CarryChain R x n e := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DT,B,M⟩ := chain_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact X.trans ((chain_rows F).1.trans T)
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f t,FA _ (I DT),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

#print axioms chain_rows
#print axioms chain_start
#print axioms chain_support
#print axioms reflect_chain
end
end LogicUnity.CrossRepo.WilkenLocation
