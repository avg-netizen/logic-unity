# ordinals below e_0: tuple of exponents (non-increasing), each an ordinal
import re
Z=();ONE=(Z,);W=(ONE,)
def add(a,b):
    if not b:return a
    return tuple(p for p in a if p>=b[0])+b      # tuple order = ordinal order for CNF lists
def parse(s):
    s=s.replace(' ','')
    pos=0
    def summ():
        nonlocal pos
        v=term()
        while pos<len(s) and s[pos]=='+':
            pos+=1;v=add(v,term())
        return v
    def term():
        nonlocal pos
        v=pw()
        while pos<len(s) and s[pos]=='*':
            pos+=1;j=pos
            while pos<len(s) and s[pos].isdigit():pos+=1
            v=v*int(s[j:pos])
        return v
    def pw():
        nonlocal pos
        if s[pos]=='w':
            pos+=1
            if pos<len(s) and s[pos]=='^':
                pos+=1;return (pw(),)
            return W
        if s[pos]=='(':
            pos+=1;v=summ();assert s[pos]==')';pos+=1;return v
        j=pos
        while pos<len(s) and s[pos].isdigit():pos+=1
        return ONE*int(s[j:pos])
    v=summ();assert pos==len(s),s
    return v
def succ(x):return bool(x) and x[-1]==Z
def tower(x):
    return x==ONE or (len(x)==1 and tower(x[0]))
def std(x,i):
    e=x[-1]
    return x[:-1]+((e[:-1],)*(i+1) if succ(e) else (std(e,i),))
def delta(x,d=0):
    """1 when the path of last exponents ends, at depth >= 2 and as a whole, in T*w"""
    e=x[-1]
    if succ(e):
        return int(d>=2 and len(x)==1 and tower((e[:-1],)))
    return delta(e,d+1)
def fs(x,n):return std(x,2**(n+1)-1+delta(x))
if __name__=='__main__':
    import sys
    bad=ok=0
    r=[]
    for f in sys.argv[1:]:
        r=[]
        for l in open(f):
            if l.startswith('=='):r.append('?')
            elif l.startswith('rank:'):
                v=l[5:].split('   (')[0].strip()
                if re.fullmatch(r'[w0-9^()+* ]+',v):r[-1]=v
        for i in range(0,len(r),3):
            if '?' in r[i:i+3]:continue
            x,a,b=map(parse,r[i:i+3])
            if fs(x,0)==a and fs(x,1)==b:ok+=1
            else:
                bad+=1;print('BAD',r[i:i+3],delta(x))
    print('ok',ok,'bad',bad)
