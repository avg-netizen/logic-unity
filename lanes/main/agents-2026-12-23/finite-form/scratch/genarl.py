from gen import *
def one(f,name,kind='def '):   # the whole definition `name` of file f, with doc comments and "open Classical in" above it
    s=open(L+f).read().split('\n'); i=next(k for k,x in enumerate(s) if re.match(r'(noncomputable )?(def|theorem) '+re.escape(name)+r'\b',x)); j=i+1
    while j<len(s) and s[j].startswith(' '): j+=1
    a=i
    while s[a-1].startswith(('open Classical in','/-- ')): a-=1
    return cv('\n'.join(s[a:j]))+'\n'
def sub(t,*ps):
    for a,b in ps:
        assert t.count(a)>=1,(a,t[:300]); t=t.replace(a,b)
    return t
M1=[('.rec1 (','.reco ('),(' (fun _ _ l => l) (fun _ _ => .var 0)','')]
def M2(a='l',b='k'): return [('(fun _ _ l _ => l) (fun _ _ => .var 0)','(fun _ _ l _ => l) (fun _ _ l k => l + k) (fun _ _ => .var 0) (fun _ _ => .add (.var 0) (.var 1))')]
FL='RoadWeakBaseFosList.lean'; FN='RoadWeakBaseFosNot.lean'; FC='RoadWeakBaseFosCan.lean'; FS='RoadWeakBaseFosScr.lean'
H='''import RoadWeakBaseFnfArr
import RoadWeakBaseFnfPow
import LogicUnity.CrossRepo.RoadWeakBaseFosScr

/-!
# WEAK BASE: formulas without set variables: lists, scripts, sources, the tree of a source, the embedding

The definitions of `RoadWeakBaseFosList`, `RoadWeakBaseFosScr`, `RoadWeakBaseLinTree` (`dEmb`), `RoadWeakBaseSocSrc` (`dLs`), as far as covering needs them, in the class `Af` of `RoadWeakBaseFnfArr`: the same clauses, now with tables that are numbers. The names are the same, in the namespace `Fnf.Num`. New are the bounds for the calls, and `dpw`, the power of `RoadWeakBaseFnfPow`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Num
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false
set_option linter.unusedVariables false

/-- Bounds a ≤ b + c for a call. -/
syntax "bd" : tactic
macro_rules
  | `(tactic| bd) => `(tactic| first
      | exact le_rfl | exact le_self_add | exact le_add_self
      | exact (tl_le _).trans le_self_add | exact (tl_le _).trans le_add_self
      | exact (hd_le _).trans le_self_add | exact (hd_le _).trans le_add_self
      | exact (pd_le _).trans le_self_add | exact (pd_le _).trans le_add_self)

noncomputable section
/-! ### Lists -/

'''
s=H
s+=sub(one(FL,'dapp'),*M2(),('h _ _ (tl_lt e)','h (tl l) k (tl_lt e) (by bd) (by bd)'))
s+=sub(one(FL,'dnth'),*M2(),('h _ _ (tl_lt e)','h (tl l) (pd i) (tl_lt e) (by bd) (by bd)'))
s+=sub(one(FL,'dleng'),*M1)
s+=one(FL,'dmns')+one(FL,'dsrc')
s+='''open Classical in
/-- "l is a list." -/
def dLs : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Ls (v 0 : 𝔐.N) :=
  (Af.eqF (AfF.reco (F := fun 𝔐 _ l => if Ls l then 1 else 0) (fun 𝔐 _ G l => if l = 0 ∨ l = cons (hd l) (tl l) ∧ G (tl l) = 1 then 1 else 0) (by afr) (fun 𝔐 _ => .ite sig_ls (.const _) (.const _))
    (fun 𝔐 _ l => by
      have e (x : 𝔐.N) : ((if Ls x then (1 : 𝔐.N) else 0) = 1) = Ls x := by by_cases c : Ls x <;> simp [c, one_ne.symm]
      simp only [e, ← ls_iff]) fun 𝔐 _ G G' l h => by
        by_cases e : l = 0
        · simp [e]
        · simp only [h _ (tl_lt e)]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : Ls (v 0 : 𝔐.N) <;> simp [c, one_ne.symm]
open Classical in
/-- **The power.** -/
def dpw : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => pw (v 0) (v 1) :=
  .recq (fun _ _ G M t => if t = 0 then 1 else G M (pd t) * M) (by afr) (fun _ _ => fn_pw) (fun _ _ M t => pw_ex.choose_spec.2 M t) fun _ _ G G' M t h => by
    by_cases e : t = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]

/-! ### Scripts -/

'''
for n in ['dsay','dseq','dloop','dpa','dpb','dscr']: s+=one(FS,n)
t=one(FS,'DfF.recS') if False else cv(rd(FS,'/-- **Recursion on scripts**','open Classical in'))
t=sub(t,('.recp (fun','.recq (fun'),('(.vl2 (.var 0) (dpa.app1 (.var 1)) 0)','(.tv2 (.var 2) (.var 0) (dpa.app1 (.var 1)))'),('(.vl2 (.var 0) (dpb.app1 (.var 1)) 0)','(.tv2 (.var 2) (.var 0) (dpb.app1 (.var 1)))'),('h _ _ (pa_lt e)','h _ (pa_lt e)'),('h _ _ (pb_lt e)','h _ (pb_lt e)'))
t=t.replace('def AfF.recS','def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.AfF.recS')
s+=t+'\n'
s+=one(FS,'dlv')
s+=sub(one(FS,'dsl'),('fun 𝔐 _ => sl_def','fun 𝔐 _ => Uni.sl_def'))
s+=sub(one(FS,'dsn'),('fun 𝔐 _ => sn_def','fun 𝔐 _ => Uni.sn_def'))
s+=one(FS,'ditems')+one(FS,'dstp')
s+=sub(one(FS,'dfold'),('(fun _ _ _ _ l => l) (fun _ _ => .var 2)','(fun _ _ _ _ l => l) (fun _ _ i x l => i + x + l) (fun _ _ => .var 2) (fun _ _ => .add (.add (.var 0) (.var 1)) (.var 2))'),
  ('h _ _ _ (tl_lt e)','h i x (tl l) (tl_lt e) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bd)'))
s+=one(FS,'dproc')
s+=sub(one(FS,'drd'),('(by afr [dproc.app3, dsay.app1])','(by afr [dproc.app3, dsay.app1]) (fun _ _ i _ => i + 1) (fun _ _ => .add (.var 0) (.const _))'),('h _ _ (tl_lt e)','h _ _ (tl_lt e) le_rfl'))
s+='\n/-! ### Sources and trees -/\n\n'
for n in ['dmp1','dmp2','dmpk','dmpw']: s+=one(FS,n)
s+=sub(one(FS,'dsA'),('dnth.app2]) (fun','dnth.app2]) (fun _ _ T _ => T) (fun _ _ => .var 0) (fun'),('rw [h _ _ (pa_lt e), h _ _ (pb_lt e)]','rw [h _ _ (pa_lt e) le_rfl, h _ _ (pb_lt e) (by first | exact le_rfl | exact _root_.zero_le)]'))
o='(by first | exact le_rfl | exact _root_.zero_le)'; i=s.index(o); s=s[:i]+'le_rfl'+s[i+len(o):]; s=s.replace(o,'_root_.zero_le')
s+=sub(one(FS,'dshp'),('.rec1 (F','.reco (F'),(' (fun _ _ x => x) (fun _ _ => .var 0)',''))
s+=one(FS,'dsh')
s+='''/-- **s embeds in t.** -/
def dEmb : Af (n := 2) (k := 0) fun 𝔐 _ v _ => Emb (v 0) (v 1) :=
  .rec2 (P := fun _ _ s t => Emb s t) (fun 𝔐 _ R s t => (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (R s (t1 t) ∨ R s (t2 t) ∨ R s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ R (t1 s) (t1 t) ∧ R (t2 s) (t2 t) ∧ R (t3 s) (t3 t))))) (by afr)
    (fun _ _ _ t => t) (fun _ _ s t => s + t) (fun _ _ => .var 1) (fun _ _ => .add (.var 0) (.var 1)) (fun _ _ => sig_emb) (fun _ _ _ _ => emb_iff) fun 𝔐 _ R R' s t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · have a1 : t1 s ≤ s := (hd_le _).trans (tl_le _)
        have a2 : t2 s ≤ s := (hd_le _).trans ((tl_le _).trans (tl_le _))
        have a3 : t3 s ≤ s := (tl_le _).trans ((tl_le _).trans (tl_le _))
        have b1 := (t1_lt e).le
        have b2 := (t2_lt e).le
        have b3 := (t3_lt e).le
        have k {q y : 𝔐.N} (l : y < t) (u : q ≤ s) : R q y ↔ R' q y := h q y l (u.trans le_self_add) (l.le.trans le_add_self)
        rw [k (t1_lt e) le_rfl, k (t2_lt e) le_rfl, k (t3_lt e) le_rfl, k (t1_lt e) a1, k (t2_lt e) a2, k (t3_lt e) a3]
end
end LogicUnity.CrossRepo.WeakBase.Fnf.Num
'''
open('RoadWeakBaseFnfArl.lean','w').write(s)
