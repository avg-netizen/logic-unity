import LogicUnity.CrossRepo.RoadWeakBasePitArw
import LogicUnity.CrossRepo.RoadWeakBaseFnfArp

/-!
# WEAK BASE: decidable relations: the parser, recognized tapes, covering

The definitions of `RoadWeakBaseFnfArp` in the class `Pf` of `RoadWeakBasePitArr`: the same clauses, now with one formula ∃x θ, θ bounded, for the relation and one for its negation. The names are the same, in the namespace `Fnf.Pit`. The file was made from that one by a change of names; the size and the bound of each recursion are now given by `PfF`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

attribute [local irreducible] nu app nth leng mns tak drp tot can sh RR Tb trel tunr tup tdn nod stm fac slo Bl dbl T0 Tn Lb snc dat pce frs mvR std kfx kpc kun evt wid nch ecn pak plk fxd shf mdt fsh mvI mvO Mv

/-! ### The stream -/

noncomputable def dfStd : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (std (v 0) (v 1) (v 2) : 𝔐.N) := by unfold std; pfr
noncomputable def dfKfx : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (kfx (v 0) (v 1) : 𝔐.N) := by unfold kfx; pfr [dfTup.app3, dfTot.app1]
noncomputable def dfKpc : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (kpc (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold kpc; pfr [dfTak.app2, dfDrp.app2, dleng.app1, dfKfx.app2]
noncomputable def dfKun : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (kun (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold kun; pfr [dfNu, dfTunr.app2, dfTdn.app3, dmns.app2, dleng.app1, dfTot.app1, dfKpc.app4]
noncomputable def dfEvt : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (evt (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by
  unfold evt elk ekd; pfr [dfNu, dleng.app1, dfTak.app2, dfNod.app2, dfTot.app1, dfKfx.app2, dfTup.app3, dfTrel.app3, dmns.app2, dfKun.app4, dfKpc.app4]
noncomputable def dfWid : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (wid (v 0) (v 1) (v 2) : 𝔐.N) := by unfold wid; pfr [dleng.app1, dfKfx.app2, dmns.app2]
noncomputable def dfNch : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (nch (v 0) (v 1) (v 2) : 𝔐.N) := by unfold nch; pfr [dleng.app1, dfDrp.app2, dfKfx.app2]
noncomputable def dfEcn : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (ecn (v 0) (v 1) : 𝔐.N) := by unfold ecn; pfr
/-- **The stream.** -/
noncomputable def dfSt : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (St (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  refine .rec3 (fun 𝔐 _ X c xs V => if V = 0 then 1 else fir (nch c xs V) fun i => if wid c xs i = 0 then 0 else ecn (evt c xs V i) (X c (snc xs (wid c xs i)) (drp V (wid c xs i))))
    (.ite (by pfr) .one (.fir (by pfr [dfNch.app3]) (by pfr [dfWid.app3, dfEcn.app2, dfEvt.app4, dfSnc.app2, dfDrp.app2])))
    (fun _ _ _ _ V => V) (fun _ _ c xs V => c + mkS (nch c xs V) (fun i => snc xs (wid c xs i)) + V) (.var 2) (.add (.add (.var 0) (.mkS (g := fun 𝔐 _ v V i => snc (v 1) (wid (v 0) (v 1) i)) (dfNch.app3 (.var 0) (.var 1) (.var 2)) (dfSnc.app2 (.var 2) (dfWid.app3 (.var 1) (.var 2) (.var 0))))) (.var 2)) (fun _ _ => fn_St) (fun _ _ => St_ex.choose_spec.2) fun _ _ _ _ c xs V e => ?_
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

noncomputable def dfPkK : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (pkK (v 0) : 𝔐.N) := by
  classical
  exact .reco (fun 𝔐 _ X s => if s = 0 then 0 else cons (if hd (hd s) = 0 then 0 else tl (hd s)) (X (tl s))) (by pfr) (fun _ _ => fn_pkK)
    (fun _ _ s => by
      by_cases h : s = 0
      · rw [if_pos h, h, pkK_nil]
      · rw [if_neg h, pkK_ne h]) fun _ _ _ _ s e => by
    by_cases h : s = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, e _ (tl_lt h)]
noncomputable def dfPkW : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pkW (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  exact .rec3 (fun 𝔐 _ X d i s => if s = 0 then 0 else cons (if hd (hd s) = 0 then d + tl (hd s) else i) (X d (i + 1) (tl s))) (by pfr) (fun _ _ _ _ s => s) (fun _ _ d i s => d + (i + 1) + s) (.var 2) (.add (.add (.var 0) (.add (.var 1) (.one))) (.var 2)) (fun _ _ => fn_pkW)
    (fun _ _ d i s => by
      by_cases h : s = 0
      · rw [if_pos h, h, pkW_nil]
      · rw [if_neg h, pkW_ne d i h]) fun _ _ _ _ d i s e => by
    by_cases h : s = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, e _ _ _ (tl_lt h) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bde)]
attribute [local irreducible] pkK pkW
noncomputable def dfPak : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pak (v 0) (v 1) (v 2) : 𝔐.N) := by unfold pak; pfr [dmov.app4, dfPkK.app1, dfPkW.app3, dleng.app1]
noncomputable def dfPlk : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (plk (v 0) (v 1) : 𝔐.N) := by unfold plk; pfr [dfSlo.app1, dleng.app1, dfTb.app2]
noncomputable def dfFxd : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (fxd (v 0) (v 1) : 𝔐.N) := by unfold fxd; pfr [dapp.app2, dfTb.app2, dfSlo.app1, dfBl.app3, dfPlk.app2]
noncomputable def dfShf : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (shf (v 0) (v 1) : 𝔐.N) := by unfold shf; pfr [dfNu, dmns.app2, dleng.app1, dfBl.app3, dfSlo.app1, dfPlk.app2]
noncomputable def dfMdt : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mdt (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold mdt; pfr [dfStd.app3, dfLb.app4, dfRR.app2, dfSlo.app1, dfFrs.app3]
noncomputable def dfFsh : PfF (n := 5) (k := 0) fun 𝔐 _ v _ => (fsh (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by unfold fsh; pfr [dfSt.app3, dfMdt.app4, dfPak.app3]
noncomputable def dfMvI : PfF (n := 5) (k := 0) fun 𝔐 _ v _ => (mvI (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by
  unfold mvI; pfr [dfNu, dfTrel.app3, dmns.app2, dfPlk.app2, dfShf.app2, dfTunr.app2, dfTak.app2, dfFsh.app5, dfDrp.app2]
noncomputable def dfMvO : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (mvO (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by
  unfold mvO
  exact .ite (by pfr [dfTak.app2, dleng.app1, dfFxd.app2]) (.fir (g := fun 𝔐 _ v _ => mvI (v 0) (v 1) (v 3) (drp (v 2) (leng (fxd (v 1) (v 3))))) (by pfr [dleng.app1, dfDrp.app2, dfFxd.app2])
    (dfMvI.app5 (.var 1) (.var 2) (.var 4) (by pfr [dfDrp.app2, dleng.app1, dfFxd.app2]) (.var 0))) .zero
/-- **A move.** -/
noncomputable def dfMv : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (Mv (v 0) (v 1) (v 2) : 𝔐.N) := by
  unfold Mv
  exact .fir (g := fun 𝔐 _ v _ i => mvO (v 0) (v 1) (v 2) (tak (v 2) i)) (by pfr [dleng.app1]) (dfMvO.app4 (.var 1) (.var 2) (.var 3) (by pfr [dfTak.app2]))

/-! ### The parser and print -/

noncomputable def dfDst : PfF (n := 5) (k := 0) fun 𝔐 _ v _ => (dst (v 0) (v 1) (v 2) (v 3) (v 4) : 𝔐.N) := by unfold dst; pfr [drai.app1, dfNu, dfFac, dfTak.app2, dleng.app1, dfTb.app2]
/-- **D(m,k,P).** -/
noncomputable def dfDD : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (DD (v 0) (v 1) (v 2) : 𝔐.N) := by
  refine .rec3 (fun 𝔐 _ X m k P => dst m k P (Mv (mkS (P + 1) (X (pd m) k)) k P) (X (pd m) (k + 1) P))
    (dfDst.app5 (.var 0) (.var 1) (.var 2) (dfMv.app3 (.mkS (g := fun 𝔐 _ v _ Q => tv3 (v 3) (pd (v 0)) (v 1) Q) (by pfr) (by pfr)) (.var 1) (.var 2)) (by pfr))
    (fun _ _ m _ _ => m) (fun _ _ m k P => m + (k + 1) + P) (.var 0) (.add (.add (.var 0) (.add (.var 1) (.one))) (.var 2)) (fun _ _ => fn_DD) (fun _ _ => DD_def) fun _ _ _ _ m k P e => ?_
  by_cases m0 : m = 0
  · unfold dst; simp only [m0, true_or, if_true]
  · have a : pd m ≤ m + (k + 1) + P := (pd_le m).trans (le_self_add.trans le_self_add)
    have b : k + 1 ≤ m + (k + 1) + P := le_add_self.trans le_self_add
    rw [e _ _ _ (pd_lt m0) a b le_add_self, mkS_congr fun Q hQ => e _ k Q (pd_lt m0) a (le_self_add.trans b) (((RCA0.lt_succ_le _ _).mp hQ).trans le_add_self)]
/-- **The parser.** -/
noncomputable def dfPrs : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (prs (v 0) : 𝔐.N) := by unfold prs; pfr [dfNu, dfStm, dfTak.app2, dfDD.app3, dmns.app2, dleng.app1, dfDrp.app2]noncomputable def dfSrcT : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (srcT (v 0) : 𝔐.N) := by unfold srcT; pfr [dfPrs.app1]
/-- "U is a recognized tape": the parser is defined at U. -/
noncomputable def dRcg : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Rcg (v 0 : 𝔐.N) := by unfold Rcg; pfr [dfPrs.app1]
/-- **"U is covered by V."** -/
noncomputable def dCov : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Cov (v 0 : 𝔐.N) (v 1) := by unfold Cov; pfr [dfPrs.app1, dEmb.ap2, dsh.app1, dfSrcT.app1]

end LogicUnity.CrossRepo.WeakBase.Fnf.Pit
