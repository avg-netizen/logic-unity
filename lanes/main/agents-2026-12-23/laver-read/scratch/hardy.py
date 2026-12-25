# ordinals below eps0 as tuples of exponents (non-increasing), H as in Qi Def 3.17
import sys; sys.setrecursionlimit(100000)
def fs(a,n):  # fundamental sequence, Def 3.11
    g=a[-1]; b=a[:-1]
    if g==(): raise ValueError
    if g[-1]==(): return b+(g[:-1],)*n
    return b+(fs(g,n),)
def H(a,n,cap=10**5):
    while a!=():
        if a[-1]==(): a=a[:-1]; n+=1
        else: a=fs(a,n); n+=1
        if n>cap: return None
    return n
z=(); one=(z,); w=(one,); w2=((z,z),); ww=(w,)
def show(name,l):
    for n in range(1,8):
        A=H(fs(l,n+1),n); B=H(l,n)
        print(name,n,'H_{l[n+1]}(n)=',A,' H_l(n)=',B, ' H_{l[n]}(n)=',H(fs(l,n),n))
show('w',w); show('w*2',(one,one)); show('w^2',w2)
