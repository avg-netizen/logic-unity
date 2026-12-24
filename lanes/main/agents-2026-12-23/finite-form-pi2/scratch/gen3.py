import re
exec(open('gen_arr.py').read().split("def between")[0])
def sites(t):
    t=re.sub(r'\(fun _ _ => (\.var \d)\)',r'(\1)',t)
    t=re.sub(r'\(fun _ _ => (\.add \((?:[^()]|\([^()]*\)|\((?:[^()]|\([^()]*\))*\))*\) \((?:[^()]|\([^()]*\))*\))\)',lambda m:'('+m.group(1).replace('.const _','.one')+')',t)
    return t
hd='''/-!
# WEAK BASE: decidable relations: %s

The definitions of `RoadWeakBase%s` in the class `Pf` of `RoadWeakBasePitArr`: the same clauses, now with one formula ∃x θ, θ bounded, for the relation and one for its negation. The names are the same, in the namespace `Fnf.Pit`. The file was made from that one by a change of names; the size and the bound of each recursion are now given by `PfF`.
-/
'''
def go(src,dst,imp,what,fix=[]):
    t=open(S+'RoadWeakBase%s.lean'%src).read()
    t=re.sub(r'/-!.*?-/\n',lambda m:hd%(what,src),t,count=1,flags=re.S)
    t=sites(ren(t)).replace('Fnf.Num','Fnf.Pit').replace('syntax "bd"','syntax "bde"').replace('tactic| bd)','tactic| bde)')
    t=re.sub(r'\bby bd\b','by bde',t)
    t=re.sub(r'(import LogicUnity.*\n)+','\n'.join('import LogicUnity.CrossRepo.RoadWeakBase'+i for i in imp)+'\n',t,count=1)
    for a,b in fix:
        assert t.count(a)==1,(src,t.count(a),a); t=t.replace(a,b)
    open('RoadWeakBase%s.lean'%dst,'w').write(t)
go('FnfArl','PitArl',['PitArr','FnfArl'],'lists, scripts, sources, the tree of a source, the embedding')
w=open(S+'RoadWeakBaseFnfArw.lean').read()
i=w.index("/-- The first value ≠ 0. -/"); j=w.index("end\n\n/-! ### Lists -/")
fir=sites(ren(w[i:j]))
newfir='''/-- The first value ≠ 0. -/
def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.PfF.fir {B : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF B) {g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N}
    (hg : PfF (n := n+1) (k := k) fun 𝔐 _ w V => g 𝔐 (fun i => w i.succ) V (w 0)) : PfF fun 𝔐 _ v V => WeakBase.fir (B 𝔐 v V) (g 𝔐 v V) :=
  .the (R := fun 𝔐 _ v y V => IsFir (B 𝔐 v V) (g 𝔐 v V) y) (fun _ _ _ _ _ _ h k => h.uniq k)
    (fun 𝔐 _ v V => ⟨_, fir_spec (g := g 𝔐 v V) (Fn.comp (hg.fn 𝔐 V) (σ := Fin.cons (fun w => w 0) fun i _ => v i) fun i => Fin.cases (.var 0) (fun _ => .const _) i) (B 𝔐 v V)⟩)
    (.or (.bex (B := fun 𝔐 _ w V => B 𝔐 (fun j => w j.succ) V) (R := fun 𝔐 _ w i V => g 𝔐 (fun j => w j.succ) V i = w 0 ∧ w 0 ≠ 0 ∧ ∀ j, j < i → g 𝔐 (fun j => w j.succ) V j = 0) h.up
        (.and (.eqF ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩ (.var 1)) (.and (.neF (.var 1) .zero)
          (.ball (B := fun 𝔐 _ w V => w 0) (R := fun 𝔐 _ w j V => g 𝔐 (fun j => w j.succ.succ) V j = 0) (.var 0) (.eqF ⟨hg.d.ren (m := n+4) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ.succ)) id⟩ .zero)))))
      (.and (.eqF (.var 0) .zero) (.ball (B := fun 𝔐 _ w V => B 𝔐 (fun j => w j.succ) V) (R := fun 𝔐 _ w i V => g 𝔐 (fun j => w j.succ) V i = 0) h.up
        (.eqF ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩ .zero))))
'''
go('FnfArw','PitArw',['PitArl','FnfArw'],'rows, bases, the rows of a source',[(fir,newfir),("(fun _ _ => by rdd [fn_snc.app2, fn_leng.app1, fn_pce.app3, fn_pd.app1])","(by pfr [dfSnc.app2, dleng.app1, dfPce.app3])")])
p=open(S+'RoadWeakBaseFnfArp.lean').read()
i=p.index("(fun _ _ => .add (.add (.var 0) (.mkS"); j=p.index("(fun _ _ => fn_St)")
go('FnfArp','PitArp',['PitArw','FnfArp'],'the parser, recognized tapes, covering',[(p[i:j],"(.add (.add (.var 0) (.mkS (g := fun 𝔐 _ v V i => snc (v 1) (wid (v 0) (v 1) i)) (dfNch.app3 (.var 0) (.var 1) (.var 2)) (dfSnc.app2 (.var 2) (dfWid.app3 (.var 1) (.var 2) (.var 0))))) (.var 2)) ")])
