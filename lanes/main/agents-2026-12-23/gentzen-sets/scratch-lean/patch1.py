s=open('mkred.py').read()
a="open('red_a.txt','w').write(H+A+B)"
assert a in s
s=s.replace(a,r"""import re as _r
X=H+A+B
X=_r.sub(r'(?<![\w.])tri (?=[(k])','Gtz.tri ',X)
X=_r.sub(r'(?<![\w.])tri\]','Gtz.tri]',X); X=_r.sub(r'unfold (\w+) tri;',r'unfold \1 Gtz.tri;',X)
X=X.replace(':= rec_call (𝔐',':= Gtz.rec_call (𝔐').replace('ev_ins false (','ev_ins (')
open('red_a.txt','w').write(X)""")
s=s.replace("open('red_k.txt','w').write(R+K)",r"""TN='''theorem tru_ng {C : 𝔐.N} (h : Tru C) : Fls (ng C) := by rcases tru_cases h with ⟨a, rfl⟩ | ⟨a, b, n, rfl⟩ <;> simp [Fls, *]
'''
K=K.replace('(e ▸ t.ng)','(e ▸ tru_ng t)')
open('red_k.txt','w').write(R+TN+K)""")
open('mkred.py','w').write(s)
