# cw_all.py: the values of cw5.log read back as tracking chains; the coverings of four patterns that need longer chains are given by hand and checked; all pairs against the ranks of pq.
import cw,re
Z,ONE=cw.Z,cw.ONE; num=cw.num; add=cw.add
def parse(s):
    t=re.findall(r'phi|e|w|\d+|[()+^.,]',s); i=0
    def ordi():
        nonlocal i
        r=term()
        while i<len(t) and t[i]=='+': i+=1; r=r+term()
        return r
    def term():
        nonlocal i
        x=t[i]; i+=1
        if x.isdigit(): return num(int(x)) if int(x) else Z
        if x=='phi': i+=1; a=ordi(); i+=1; b=ordi(); i+=1; r=((a,b),)
        elif x=='e': i+=1; b=ordi(); i+=1; r=((ONE,b),)
        elif t[i:i+1]==['^']: i+=2; b=ordi(); i+=1; r=((Z,b),)
        else: r=cw.W
        if t[i:i+1]==['.']: r=r*int(t[i+1]); i+=2
        return r
    out=[]; i=1
    while i<len(t)-1:
        if t[i]==',': i+=1; continue
        i+=1; c=[ordi()]
        while t[i]==',': i+=1; c.append(ordi())
        i+=1; out.append(tuple(c))
    return tuple(out)
def regular(c): # Definitions 3.55, 3.61, 3.62 below Gamma_0
    for i in range(len(c)):
        t=cw.end(c[i][0]); l=cw.unit(c,i); new=l<0 or cw.cp(cw.end(c[l][0]),t)<0
        if len(c[i])==2 and not (cw.isE(t) and new and cw.cm(c[i][1],cw.mu(t))<=0): return False
        if i+1<len(c) and not (cw.cm(c[i+1][0],cw.rho(c[:i+1]))<0 and not (len(c[i])==1 and cw.isE(t) and new and c[i+1][0]==(t,))): return False
    return True
def rel(x,y): # greatest m with x <=_m y, x < y, by Theorem 4.2
    p1=[y[:i] for i in range(1,len(y))]; r=x in p1
    for i in range(len(y)):
        if len(y[i])==2 and x[:i]==y[:i] and len(x)==i+1 and x[i][0]==y[i][0] and (len(x[i])==1 or cw.cm(x[i][1],y[i][1])<0): r=True
    if not r: return 0
    i=len(y)-1
    while True:
        l=cw.unit(y,i)
        if l<0: return 1
        if y[:l+1]==x: return 2
        i=l
pat={cw.mat(p):p for n in range(1,6) for p in cw.patterns(n)}
v={}
for l in open('cw5.log'):
    if l.startswith('(0,0)'): w=l.split(None,3); v[w[0]]=parse(w[3].strip())
assert all(regular(c) for c in v.values())
def give(m,cs):
    cs=[parse(c) for c in cs]; assert all(regular(c) for c in cs) and all(cw.less(cs[i],cs[i+1]) for i in range(len(cs)-1)); _,r1,r2=pat[m]
    assert all(rel(cs[i],cs[j])>=(2 if (i,j) in r2 else 1) for i,j in r1); assert m not in v or cw.less(cs[-1],v[m]); v[m]=cs[-1]; print('lower covering checked:',m,cw.cname(cs[-1]))
give('(0,0)(1,0)(2,1)(2,0)(1,1)',['((e(w+1), w))','((e(w+1), w), (e(w), w))','((e(w+1), w), (e(w), w), (e(w)))','((e(w+1), w), (e(w), w), (e(w)+1))','((e(w+1), w), (e(w+1)))'])
F='phi(w^(2),0)'; a='((%s, w^(w^(2)))'%F; b=a+', (w^(%s+2))'%F
give('(0,0)(1,1)(2,0)(2,0)',[a+')',b+')',b+', (1))',b+', (2))'])
give('(0,0)(1,0)(1,1)(2,0)(2,0)',[a+')',a+', (1))',b+')',b+', (1))',b+', (2))'])
G='phi(w,0)'; a='((w^(%s+1))'%G; c=a+', (%s, w^(w))'%G
give('(0,0)(1,0)(2,1)(3,0)(1,0)',[a+')',c+')',c+', (w^(%s+1)))'%G,c+', (w^(%s+1)), (1))'%G,a+', (%s+1))'%G])
r={l.split()[2]:int(l.split()[1]) for l in open('rank.log') if l.startswith('rank ')}; k=list(v); bad=n=0
for i,x in enumerate(k):
    for y in k[:i]:
        n+=1; c=0 if v[x]==v[y] else (-1 if cw.less(v[x],v[y]) else 1)
        if c!=(r[x]>r[y])-(r[x]<r[y]): bad+=1; print('differ',x,y)
print('patterns',len(k),'values',len(set(v.values())),'classes',len({r[x] for x in k}),'pairs',n,'differ',bad)
