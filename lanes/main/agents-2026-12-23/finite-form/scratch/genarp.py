exec(open('genarl.py').read().split("H='''import")[0])
FR='RoadWeakBaseForRow.lean'; FP='RoadWeakBaseForParse.lean'
HD='''
namespace LogicUnity.CrossRepo.WeakBase.Fnf.Num
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

'''
s='''import RoadWeakBaseFnfArl

/-!
# WEAK BASE: formulas without set variables: rows, bases, the rows of a source

The definitions of `RoadWeakBaseForRow` (and `drai`, `dmov` of `RoadWeakBaseFosCan`) in the class `Af` of `RoadWeakBaseFnfArr`: the same clauses, with tables that are numbers. The names are the same, in the namespace `Fnf.Num`.
-/
'''+HD
s+='noncomputable section\n'+one(FC,'drai')+one(FC,'dmov')+'end\n\n'
t=cv(rd(FR,'section','end LogicUnity'))
def seg(t,name,*ps):   # replace inside one definition
    i=t.index('def '+name+' '); j=t.find('\n/-',i+1); k=t.find('\nnoncomputable def',i+1); m=t.find('\nattribute',i+1); e=min(x for x in (j,k,m,len(t)) if x>0)
    return t[:i]+sub(t[i:e],*ps)+t[e:]
for n in ('dfTak','dfDrp'):
    t=seg(t,n,*M2(),('e _ _ (tl_lt (not_or.mp h).1)','e (tl l) (pd i) (tl_lt (not_or.mp h).1) (by bd) (by bd)'))
t=seg(t,'dfTot',*M1)
for n in ('dfRact','dfAct'):
    t=seg(t,n,('.rec2 (','.recq ('),('(fun _ _ _ w => w) (fun _ _ => .var 1) ',''),('e _ _ (tl_lt h)','e _ (tl_lt h)'))
t=seg(t,'dfTb',('(fun _ _ k _ => k) (fun _ _ => .var 0)','(fun _ _ k _ => k) (fun _ _ k j => k + j) (fun _ _ => .var 0) (fun _ _ => .add (.var 0) (.var 1))'),('e _ _ (pd_lt h)','e (pd k) j (pd_lt h) (by bd) (by bd)'))
t=seg(t,'dfWr',('(fun _ _ _ _ w => w) (fun _ _ => .var 2)','(fun _ _ _ _ w => w) (fun _ _ c xs w => c + snc xs (leng (pce c xs (hd w))) + w) (fun _ _ => .var 2) (fun _ _ => by rdd [fn_snc.app2, fn_leng.app1, fn_pce.app3, fn_pd.app1])'),
  ('e _ _ _ (tl_lt h)','e _ _ _ (tl_lt h) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bd)'))
t=re.sub(r'\.vl2 \((\.add \(\.var 0\) \.one|\.var 0)\) (\([^()]*(?:\([^()]*\))?[^()]*\)) 0',r'.tv2 (.var 2) (\1) \2',t)
t=t.replace('.vl2 (.var 0) (dmp1.app1 (.var 1)) 0','.tv2 (.var 2) (.var 0) (dmp1.app1 (.var 1))')
t=sub(t,('def AfF.fir ','def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.AfF.fir '))
t=seg(t,'dfRP',('.rec2 (F','.recp (F'),('(fun _ _ _ x => x) (fun _ _ => .var 1)','(fun _ _ k _ => k + 1) (fun _ _ => .add (.var 0) (.const _))'),
  ('src_congr (fun h => by rw [e _ _ (tl_lt h)])','src_congr (fun h => by rw [e _ _ (tl_lt h) le_rfl])'),('rw [e _ _ a, e _ _ b, e _ _ c]','rw [e _ _ a le_self_add, e _ _ b le_self_add, e _ _ c le_self_add]'),('rw [e _ _ (hd_lt h), e _ _ (tl_lt h)]','rw [e _ _ (hd_lt h) le_self_add, e _ _ (tl_lt h) le_self_add]'))
s+=t+'end LogicUnity.CrossRepo.WeakBase.Fnf.Num\n'
s=re.sub(r'\baff\b','afr',s)
open('RoadWeakBaseFnfArw.lean','w').write(s)

s='''import RoadWeakBaseFnfArw

/-!
# WEAK BASE: formulas without set variables: the parser, recognized tapes, covering

The definitions of `RoadWeakBaseForParse` up to the parser, and `dRcg`, `dCov`, in the class `Af` of `RoadWeakBaseFnfArr`: the same clauses, with tables that are numbers. The names are the same, in the namespace `Fnf.Num`.
-/
'''+HD
t=cv(rd(FP,'attribute [local irreducible]','/-- **Print.** -/')).replace(' pak plk',' pak plk')
t=seg(t,'dfSt',('(fun _ _ _ _ V => V) (fun _ _ => .var 2)','(fun _ _ _ _ V => V) (fun _ _ c xs V => c + mkS (nch c xs V) (fun i => snc xs (wid c xs i)) + V) (fun _ _ => .var 2) (fun _ _ => .add (.add (.var 0) (.mkS (fn_nch.app3 (.var 0) (.var 1) (.var 2)) (g := fun v i => snc (v 1) (wid (v 0) (v 1) i)) (fn_snc.app2 (.var 2) (fn_wid.app3 (.var 1) (.var 2) (.var 0))))) (.var 2))'),
  ('fir_congr fun i _ => ?_','fir_congr fun i hi => ?_'),
  ('rw [e _ _ _ (drp_lt h w)]','''have sp := (mkS_spec (g := fun i => snc xs (wid c xs i)) (fn_snc.app2 (.const _) (fn_wid.app3 (.const _) (.const _) (.var 0))) (nch c xs V)).2.2 i hi
      have le : snc xs (wid c xs i) ≤ mkS (nch c xs V) (fun i => snc xs (wid c xs i)) := by rw [← sp]; exact ent_le _ _
      rw [e _ _ _ (drp_lt h w) (le_self_add.trans le_self_add) (le.trans (le_add_self.trans le_self_add)) ((drp_lt h w).le.trans le_add_self)]'''))
t=seg(t,'dfPkK',('.rec1 (','.reco ('),(' (fun _ _ s => s) (fun _ _ => .var 0)',''))
t=seg(t,'dfPkW',('(fun _ _ _ _ s => s) (fun _ _ => .var 2)','(fun _ _ _ _ s => s) (fun _ _ d i s => d + (i + 1) + s) (fun _ _ => .var 2) (fun _ _ => .add (.add (.var 0) (.add (.var 1) (.const _))) (.var 2))'),
  ('e _ _ _ (tl_lt h)','e _ _ _ (tl_lt h) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bd)'))
t=seg(t,'dfDD',('(.mkS (g := fun 𝔐 _ v V Q => Uni.vl3 (V 0).1 (pd (v 0)) (v 1) Q) (by aff) (by aff))','(.mkS (g := fun 𝔐 _ v _ Q => tv3 (v 3) (pd (v 0)) (v 1) Q) (by aff) (by aff))'),
  ('(fun _ _ m _ _ => m) (fun _ _ => .var 0)','(fun _ _ m _ _ => m) (fun _ _ m k P => m + (k + 1) + P) (fun _ _ => .var 0) (fun _ _ => .add (.add (.var 0) (.add (.var 1) (.const _))) (.var 2))'),
  ('rw [e _ _ _ (pd_lt m0), mkS_congr fun Q _ => e _ k Q (pd_lt m0)]','''have a : pd m ≤ m + (k + 1) + P := (pd_le m).trans (le_self_add.trans le_self_add)
    have b : k + 1 ≤ m + (k + 1) + P := le_add_self.trans le_self_add
    rw [e _ _ _ (pd_lt m0) a b le_add_self, mkS_congr fun Q hQ => e _ k Q (pd_lt m0) a (le_self_add.trans b) (((RCA0.lt_succ_le _ _).mp hQ).trans le_add_self)]'''))
s+=t
for n in ('dfSrcT','dRcg','dCov'): s+=one(FP,n)
s+='\nend LogicUnity.CrossRepo.WeakBase.Fnf.Num\n'
s=re.sub(r'\baff\b','afr',s)
open('RoadWeakBaseFnfArp.lean','w').write(s)
