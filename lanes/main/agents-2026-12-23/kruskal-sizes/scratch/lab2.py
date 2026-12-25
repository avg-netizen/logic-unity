import sys
sys.argv=['x','1']
src=open('small_labels.py').read().split("T=set()")[0]
exec(src)
def tr(t):
    if t[0]=='a': return str(t[1])
    return ('+' if t[1]==0 else '^')+'('+tr(t[2])+','+tr(t[3])+')'
def pe(a):
    if a==O: return '0'
    e,n,r=a; return 'w^['+pe(e)+']'+(str(n) if n>1 else '')+('+'+pe(r) if r!=O else '')
Ex={}
for _ in range(4000):
    a=om(rn(3)); Ex.setdefault(AX([],read(1,(0,)+tg(1,pw(a))))[3],a)
L=sorted(Ex,key=sz); print(len(L))
bad=[]
for s in L:
    for t in L:
        if le(lab(s),lab(t)) and not emb(s,t): bad.append((sz(s)+sz(t),pe(Ex[s]),tr(s),pe(Ex[t]),tr(t)))
bad.sort()
for b in bad[:12]: print(b)
print('mono', sum(emb(s,t) and nc(Ex[s],Ex[t])>0 for s in L for t in L))
for t in L[:14]: print(pe(Ex[t]),tr(t))
