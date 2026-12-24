import LogicUnity.CrossRepo.RoadWeakBaseForRow
import LogicUnity.CrossRepo.RoadWeakBaseLinTree
import LogicUnity.CrossRepo.RoadWeakBaseRstCov

/-!
# WEAK BASE: print, the parser and the canonical codes by one formula in all models of RCA₀

`dfSt` (stream), `dfMv` (moves), `dfDD`, **`dfPrs`** (parser), `dfPrt` (print), `dfSrcT`; **`dCod`** (canonical codes), **`dcLt`** (their order), `dRcg` (recognized tapes), `dCov` (covering). The sentences are stated elsewhere.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
attribute [local irreducible] nu app nth leng mns tak drp tot can sh RR Tb trel tunr tup tdn nod stm fac slo Bl dbl T0 Tn Lb snc dat pce frs mvR std kfx kpc kun evt wid nch ecn pak plk fxd shf mdt fsh mvI mvO Mv

/-! ### The stream -/

noncomputable def dfStd : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (std (v 0) (v 1) (v 2) : 𝔐.N) := by unfold std; dff
noncomputable def dfKfx : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (kfx (v 0) (v 1) : 𝔐.N) := by unfold kfx; dff [dfTup.app3, dfTot.app1]
noncomputable def dfKpc : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (kpc (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold kpc; dff [dfTak.app2, dfDrp.app2, dleng.app1, dfKfx.app2]
noncomputable def dfKun : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (kun (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold kun; dff [dfNu, dfTunr.app2, dfTdn.app3, dmns.app2, dleng.app1, dfTot.app1, dfKpc.app4]
noncomputable def dfEvt : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (evt (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by
  unfold evt elk ekd; dff [dfNu, dleng.app1, dfTak.app2, dfNod.app2, dfTot.app1, dfKfx.app2, dfTup.app3, dfTrel.app3, dmns.app2, dfKun.app4, dfKpc.app4]
noncomputable def dfWid : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (wid (v 0) (v 1) (v 2) : 𝔐.N) := by unfold wid; dff [dleng.app1, dfKfx.app2, dmns.app2]
noncomputable def dfNch : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (nch (v 0) (v 1) (v 2) : 𝔐.N) := by unfold nch; dff [dleng.app1, dfDrp.app2, dfKfx.app2]
noncomputable def dfEcn : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (ecn (v 0) (v 1) : 𝔐.N) := by unfold ecn; dff
/-- **The stream.** -/
noncomputable def dfSt : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (St (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  refine .rec3 (fun 𝔐 _ X c xs V => if V = 0 then 1 else fir (nch c xs V) fun i => if wid c xs i = 0 then 0 else ecn (evt c xs V i) (X c (snc xs (wid c xs i)) (drp V (wid c xs i))))
    (.ite (by dff) .one (.fir (by dff [dfNch.app3]) (by dff [dfWid.app3, dfEcn.app2, dfEvt.app4, dfSnc.app2, dfDrp.app2])))
    (fun _ _ _ _ V => V) (fun _ _ => .var 2) (fun _ _ => fn_St) (fun _ _ => St_ex.choose_spec.2) fun _ _ _ _ c xs V e => ?_
  split_ifs with h
  · rfl
  · refine fir_congr fun i _ => ?_
    split_ifs with w
    · rfl
    · rw [e _ _ _ (drp_lt h w)]

attribute [local irreducible] St

/-! ### Moves -/

noncomputable def dfPkK : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (pkK (v 0) : 𝔐.N) := by
  classical
  exact .rec1 (fun 𝔐 _ X s => if s = 0 then 0 else cons (if hd (hd s) = 0 then 0 else tl (hd s)) (X (tl s))) (by dff) (fun _ _ s => s) (fun _ _ => .var 0) (fun _ _ => fn_pkK)
    (fun _ _ s => by
      by_cases h : s = 0
      · rw [if_pos h, h, pkK_nil]
      · rw [if_neg h, pkK_ne h]) fun _ _ _ _ s e => by
    by_cases h : s = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, e _ (tl_lt h)]
noncomputable def dfPkW : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pkW (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  exact .rec3 (fun 𝔐 _ X d i s => if s = 0 then 0 else cons (if hd (hd s) = 0 then d + tl (hd s) else i) (X d (i + 1) (tl s))) (by dff) (fun _ _ _ _ s => s) (fun _ _ => .var 2) (fun _ _ => fn_pkW)
    (fun _ _ d i s => by
      by_cases h : s = 0
      · rw [if_pos h, h, pkW_nil]
      · rw [if_neg h, pkW_ne d i h]) fun _ _ _ _ d i s e => by
    by_cases h : s = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, e _ _ _ (tl_lt h)]
attribute [local irreducible] pkK pkW
noncomputable def dfPak : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pak (v 0) (v 1) (v 2) : 𝔐.N) := by unfold pak; dff [dmov.app4, dfPkK.app1, dfPkW.app3, dleng.app1]
noncomputable def dfPlk : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (plk (v 0) (v 1) : 𝔐.N) := by unfold plk; dff [dfSlo.app1, dleng.app1, dfTb.app2]
noncomputable def dfFxd : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (fxd (v 0) (v 1) : 𝔐.N) := by unfold fxd; dff [dapp.app2, dfTb.app2, dfSlo.app1, dfBl.app3, dfPlk.app2]
noncomputable def dfShf : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (shf (v 0) (v 1) : 𝔐.N) := by unfold shf; dff [dfNu, dmns.app2, dleng.app1, dfBl.app3, dfSlo.app1, dfPlk.app2]
noncomputable def dfMdt : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mdt (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold mdt; dff [dfStd.app3, dfLb.app4, dfRR.app2, dfSlo.app1, dfFrs.app3]
noncomputable def dfFsh : DfF (n := 5) (k := 0) fun 𝔐 _ v _ => (fsh (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by unfold fsh; dff [dfSt.app3, dfMdt.app4, dfPak.app3]
noncomputable def dfMvI : DfF (n := 5) (k := 0) fun 𝔐 _ v _ => (mvI (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by
  unfold mvI; dff [dfNu, dfTrel.app3, dmns.app2, dfPlk.app2, dfShf.app2, dfTunr.app2, dfTak.app2, dfFsh.app5, dfDrp.app2]
noncomputable def dfMvO : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mvO (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by
  unfold mvO
  exact .ite (by dff [dfTak.app2, dleng.app1, dfFxd.app2]) (.fir (g := fun 𝔐 _ v _ => mvI (v 0) (v 1) (v 3) (drp (v 2) (leng (fxd (v 1) (v 3))))) (by dff [dleng.app1, dfDrp.app2, dfFxd.app2])
    (dfMvI.app5 (.var 1) (.var 2) (.var 4) (by dff [dfDrp.app2, dleng.app1, dfFxd.app2]) (.var 0))) .zero
/-- **A move.** -/
noncomputable def dfMv : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (Mv (v 0) (v 1) (v 2) : 𝔐.N) := by
  unfold Mv
  exact .fir (g := fun 𝔐 _ v _ i => mvO (v 0) (v 1) (v 2) (tak (v 2) i)) (by dff [dleng.app1]) (dfMvO.app4 (.var 1) (.var 2) (.var 3) (by dff [dfTak.app2]))

/-! ### The parser and print -/

noncomputable def dfDst : DfF (n := 5) (k := 0) fun 𝔐 _ v _ => (dst (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by unfold dst; dff [drai.app1, dfNu, dfFac, dfTak.app2, dleng.app1, dfTb.app2]
/-- **D(m,k,P).** -/
noncomputable def dfDD : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (DD (v 0) (v 1) (v 2) : 𝔐.N) := by
  refine .rec3 (fun 𝔐 _ X m k P => dst m k P (Mv (mkS (P + 1) (X (pd m) k)) k P) (X (pd m) (k + 1) P))
    (dfDst.app5 (.var 0) (.var 1) (.var 2) (dfMv.app3 (.mkS (g := fun 𝔐 _ v V Q => Uni.vl3 (V 0).1 (pd (v 0)) (v 1) Q) (by dff) (by dff)) (.var 1) (.var 2)) (by dff))
    (fun _ _ m _ _ => m) (fun _ _ => .var 0) (fun _ _ => fn_DD) (fun _ _ => DD_def) fun _ _ _ _ m k P e => ?_
  by_cases m0 : m = 0
  · unfold dst; simp only [m0, true_or, if_true]
  · rw [e _ _ _ (pd_lt m0), mkS_congr fun Q _ => e _ k Q (pd_lt m0)]
/-- **The parser.** -/
noncomputable def dfPrs : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (prs (v 0) : 𝔐.N) := by unfold prs; dff [dfNu, dfStm, dfTak.app2, dfDD.app3, dmns.app2, dleng.app1, dfDrp.app2]
/-- **Print.** -/
noncomputable def dfPrt : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (prt (v 0) : 𝔐.N) := by unfold prt; dff [dfStm, dapp.app2, dfRR.app2, dcan.app1]
noncomputable def dfSrcT : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (srcT (v 0) : 𝔐.N) := by unfold srcT; dff [dfPrs.app1]

/-! ### Canonical codes -/

/-- **"U is a canonical code."** -/
noncomputable def dCod : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Cod (v 0 : 𝔐.N) := by unfold Cod; dff [dfPrs.app1, dfPrt.app1, dfSrcT.app1]
/-- **"U is before V."** The order of the sources is enough, since `can` keeps it (`cLt_iff`). -/
noncomputable def dcLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cLt (v 0 : 𝔐.N) (v 1) :=
  (dsLt.ap2 (dfSrcT.app1 (.var 0)) (dfSrcT.app1 (.var 1))).cast fun _ _ _ _ => cLt_iff.symm
/-- "U is a recognized tape": the parser is defined at U. -/
noncomputable def dRcg : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Rcg (v 0 : 𝔐.N) := by unfold Rcg; dff [dfPrs.app1]
/-- **"U is covered by V."** -/
noncomputable def dCov : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Cov (v 0 : 𝔐.N) (v 1) := by unfold Cov; dff [dfPrs.app1, dEmb.ap2, dsh.app1, dfSrcT.app1]

end LogicUnity.CrossRepo.WeakBase.Uni
