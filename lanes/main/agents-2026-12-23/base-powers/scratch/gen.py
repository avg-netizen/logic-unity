import re
D='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRootComposeR'
def body(n):
    s=open(D+n+'.lean').read()
    return s
T=body('Term'); I=body('Index'); P=body('Tape'); L=body('Place')
def cut(s,a,b):
    i=s.index(a); j=s.index(b,i) if b else len(s); return s[i:j]
term=cut(T,'/-- `pw e r` is','end Tm')
idx=cut(I,'/-- The index of the largest','/-! ## Notes below')+cut(I,'def rep (e','def ofNote')
tape=cut(P,'noncomputable def bv','theorem bot_block')+cut(P,'theorem bot_block','/-- Every index in a term')+cut(P,'theorem sT_block','end Tm')
pl=cut(L,'structure Lib','/-- Cuts below a layer')
s=term+'\n'+idx+'\n'+tape+'\n'+pl
s=s.replace('NONote','ι').replace('f.repr','(κ f)').replace('g.repr','(κ g)').replace('k.repr','(κ k)')
s=re.sub(r'\bTm\b(?!\.)','Te ι',s)
s=re.sub(r'(inductive|namespace) Te ι',lambda m:m.group(1)+(' Te (ι : Type)' if m.group(1)=='inductive' else ' Te'),s)
for nm,ar in [('val','κ'),('Nf','κ'),('Zone','κ'),('bv','κ'),('tv','κ'),('Loc','κ'),('Lib','κ π'),('bot','π'),('tow','π'),('pT','π'),('pTape','π'),('sT','π')]:
    s=re.sub(r'(?<![\w.])'+nm+r'(?= [\w(\[{]| ⟨)(?! :)',nm+' '+ar,s)
s=s.replace('def val κ :','def val :')
s=re.sub(r'(def|theorem|structure) (\w+) (κ π|κ|π)(?= )',r'\1 \2',s)
open('raw.lean','w').write(s)
