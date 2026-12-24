import LogicUnity.CrossRepo.RoadWeakBaseFnfArw

/-!
# WEAK BASE: formulas without set variables: the parser, recognized tapes, covering

The definitions of `RoadWeakBaseForParse` up to the parser, and `dRcg`, `dCov`, in the class `Af` of `RoadWeakBaseFnfArr`: the same clauses, with tables that are numbers. The names are the same, in the namespace `Fnf.Num`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Num
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

attribute [local irreducible] nu app nth leng mns tak drp tot can sh RR Tb trel tunr tup tdn nod stm fac slo Bl dbl T0 Tn Lb snc dat pce frs mvR std kfx kpc kun evt wid nch ecn pak plk fxd shf mdt fsh mvI mvO Mv

/-! ### The stream -/

noncomputable def dfStd : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (std (v 0) (v 1) (v 2) : 𝔐.N) := by unfold std; afr
noncomputable def dfKfx : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => (kfx (v 0) (v 1) : 𝔐.N) := by unfold kfx; afr [dfTup.app3, dfTot.app1]
noncomputable def dfKpc : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => (kpc (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold kpc; afr [dfTak.app2, dfDrp.app2, dleng.app1, dfKfx.app2]
noncomputable def dfKun : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => (kun (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold kun; afr [dfNu, dfTunr.app2, dfTdn.app3, dmns.app2, dleng.app1, dfTot.app1, dfKpc.app4]
noncomputable def dfEvt : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => (evt (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by
  unfold evt elk ekd; afr [dfNu, dleng.app1, dfTak.app2, dfNod.app2, dfTot.app1, dfKfx.app2, dfTup.app3, dfTrel.app3, dmns.app2, dfKun.app4, dfKpc.app4]
noncomputable def dfWid : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (wid (v 0) (v 1) (v 2) : 𝔐.N) := by unfold wid; afr [dleng.app1, dfKfx.app2, dmns.app2]
noncomputable def dfNch : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (nch (v 0) (v 1) (v 2) : 𝔐.N) := by unfold nch; afr [dleng.app1, dfDrp.app2, dfKfx.app2]
noncomputable def dfEcn : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => (ecn (v 0) (v 1) : 𝔐.N) := by unfold ecn; afr
/-- **The stream.** -/
noncomputable def dfSt : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (St (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  refine .rec3 (fun 𝔐 _ X c xs V => if V = 0 then 1 else fir (nch c xs V) fun i => if wid c xs i = 0 then 0 else ecn (evt c xs V i) (X c (snc xs (wid c xs i)) (drp V (wid c xs i))))
    (.ite (by afr) .one (.fir (by afr [dfNch.app3]) (by afr [dfWid.app3, dfEcn.app2, dfEvt.app4, dfSnc.app2, dfDrp.app2])))
    (fun _ _ _ _ V => V) (fun _ _ c xs V => c + mkS (nch c xs V) (fun i => snc xs (wid c xs i)) + V) (fun _ _ => .var 2) (fun _ _ => .add (.add (.var 0) (.mkS (fn_nch.app3 (.var 0) (.var 1) (.var 2)) (g := fun v i => snc (v 1) (wid (v 0) (v 1) i)) (fn_snc.app2 (.var 2) (fn_wid.app3 (.var 1) (.var 2) (.var 0))))) (.var 2)) (fun _ _ => fn_St) (fun _ _ => St_ex.choose_spec.2) fun _ _ _ _ c xs V e => ?_
  split_ifs with h
  · rfl
  · refine fir_congr fun i hi => ?_
    split_ifs with w
    · rfl
    · have sp := (mkS_spec (g := fun i => snc xs (wid c xs i)) (fn_snc.app2 (.const _) (fn_wid.app3 (.const _) (.const _) (.var 0))) (nch c xs V)).2.2 i hi
      have le : snc xs (wid c xs i) ≤ mkS (nch c xs V) (fun i => snc xs (wid c xs i)) := by rw [← sp]; exact ent_le _ _
      rw [e _ _ _ (drp_lt h w) (le_self_add.trans le_self_add) (le.trans (le_add_self.trans le_self_add)) ((drp_lt h w).le.trans le_add_self)]

attribute [local irreducible] St

/-! ### Moves -/

noncomputable def dfPkK : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => (pkK (v 0) : 𝔐.N) := by
  classical
  exact .reco (fun 𝔐 _ X s => if s = 0 then 0 else cons (if hd (hd s) = 0 then 0 else tl (hd s)) (X (tl s))) (by afr) (fun _ _ => fn_pkK)
    (fun _ _ s => by
      by_cases h : s = 0
      · rw [if_pos h, h, pkK_nil]
      · rw [if_neg h, pkK_ne h]) fun _ _ _ _ s e => by
    by_cases h : s = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, e _ (tl_lt h)]
noncomputable def dfPkW : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pkW (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  exact .rec3 (fun 𝔐 _ X d i s => if s = 0 then 0 else cons (if hd (hd s) = 0 then d + tl (hd s) else i) (X d (i + 1) (tl s))) (by afr) (fun _ _ _ _ s => s) (fun _ _ d i s => d + (i + 1) + s) (fun _ _ => .var 2) (fun _ _ => .add (.add (.var 0) (.add (.var 1) (.const _))) (.var 2)) (fun _ _ => fn_pkW)
    (fun _ _ d i s => by
      by_cases h : s = 0
      · rw [if_pos h, h, pkW_nil]
      · rw [if_neg h, pkW_ne d i h]) fun _ _ _ _ d i s e => by
    by_cases h : s = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, e _ _ _ (tl_lt h) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bd)]
attribute [local irreducible] pkK pkW
noncomputable def dfPak : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pak (v 0) (v 1) (v 2) : 𝔐.N) := by unfold pak; afr [dmov.app4, dfPkK.app1, dfPkW.app3, dleng.app1]
noncomputable def dfPlk : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => (plk (v 0) (v 1) : 𝔐.N) := by unfold plk; afr [dfSlo.app1, dleng.app1, dfTb.app2]
noncomputable def dfFxd : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => (fxd (v 0) (v 1) : 𝔐.N) := by unfold fxd; afr [dapp.app2, dfTb.app2, dfSlo.app1, dfBl.app3, dfPlk.app2]
noncomputable def dfShf : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => (shf (v 0) (v 1) : 𝔐.N) := by unfold shf; afr [dfNu, dmns.app2, dleng.app1, dfBl.app3, dfSlo.app1, dfPlk.app2]
noncomputable def dfMdt : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mdt (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold mdt; afr [dfStd.app3, dfLb.app4, dfRR.app2, dfSlo.app1, dfFrs.app3]
noncomputable def dfFsh : AfF (n := 5) (k := 0) fun 𝔐 _ v _ => (fsh (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by unfold fsh; afr [dfSt.app3, dfMdt.app4, dfPak.app3]
noncomputable def dfMvI : AfF (n := 5) (k := 0) fun 𝔐 _ v _ => (mvI (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by
  unfold mvI; afr [dfNu, dfTrel.app3, dmns.app2, dfPlk.app2, dfShf.app2, dfTunr.app2, dfTak.app2, dfFsh.app5, dfDrp.app2]
noncomputable def dfMvO : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mvO (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by
  unfold mvO
  exact .ite (by afr [dfTak.app2, dleng.app1, dfFxd.app2]) (.fir (g := fun 𝔐 _ v _ => mvI (v 0) (v 1) (v 3) (drp (v 2) (leng (fxd (v 1) (v 3))))) (by afr [dleng.app1, dfDrp.app2, dfFxd.app2])
    (dfMvI.app5 (.var 1) (.var 2) (.var 4) (by afr [dfDrp.app2, dleng.app1, dfFxd.app2]) (.var 0))) .zero
/-- **A move.** -/
noncomputable def dfMv : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (Mv (v 0) (v 1) (v 2) : 𝔐.N) := by
  unfold Mv
  exact .fir (g := fun 𝔐 _ v _ i => mvO (v 0) (v 1) (v 2) (tak (v 2) i)) (by afr [dleng.app1]) (dfMvO.app4 (.var 1) (.var 2) (.var 3) (by afr [dfTak.app2]))

/-! ### The parser and print -/

noncomputable def dfDst : AfF (n := 5) (k := 0) fun 𝔐 _ v _ => (dst (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by unfold dst; afr [drai.app1, dfNu, dfFac, dfTak.app2, dleng.app1, dfTb.app2]
/-- **D(m,k,P).** -/
noncomputable def dfDD : AfF (n := 3) (k := 0) fun 𝔐 _ v _ => (DD (v 0) (v 1) (v 2) : 𝔐.N) := by
  refine .rec3 (fun 𝔐 _ X m k P => dst m k P (Mv (mkS (P + 1) (X (pd m) k)) k P) (X (pd m) (k + 1) P))
    (dfDst.app5 (.var 0) (.var 1) (.var 2) (dfMv.app3 (.mkS (g := fun 𝔐 _ v _ Q => tv3 (v 3) (pd (v 0)) (v 1) Q) (by afr) (by afr)) (.var 1) (.var 2)) (by afr))
    (fun _ _ m _ _ => m) (fun _ _ m k P => m + (k + 1) + P) (fun _ _ => .var 0) (fun _ _ => .add (.add (.var 0) (.add (.var 1) (.const _))) (.var 2)) (fun _ _ => fn_DD) (fun _ _ => DD_def) fun _ _ _ _ m k P e => ?_
  by_cases m0 : m = 0
  · unfold dst; simp only [m0, true_or, if_true]
  · have a : pd m ≤ m + (k + 1) + P := (pd_le m).trans (le_self_add.trans le_self_add)
    have b : k + 1 ≤ m + (k + 1) + P := le_add_self.trans le_self_add
    rw [e _ _ _ (pd_lt m0) a b le_add_self, mkS_congr fun Q hQ => e _ k Q (pd_lt m0) a (le_self_add.trans b) (((RCA0.lt_succ_le _ _).mp hQ).trans le_add_self)]
/-- **The parser.** -/
noncomputable def dfPrs : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => (prs (v 0) : 𝔐.N) := by unfold prs; afr [dfNu, dfStm, dfTak.app2, dfDD.app3, dmns.app2, dleng.app1, dfDrp.app2]noncomputable def dfSrcT : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => (srcT (v 0) : 𝔐.N) := by unfold srcT; afr [dfPrs.app1]
/-- "U is a recognized tape": the parser is defined at U. -/
noncomputable def dRcg : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Rcg (v 0 : 𝔐.N) := by unfold Rcg; afr [dfPrs.app1]
/-- **"U is covered by V."** -/
noncomputable def dCov : Af (n := 2) (k := 0) fun 𝔐 _ v _ => Cov (v 0 : 𝔐.N) (v 1) := by unfold Cov; afr [dfPrs.app1, dEmb.ap2, dsh.app1, dfSrcT.app1]

end LogicUnity.CrossRepo.WeakBase.Fnf.Num
