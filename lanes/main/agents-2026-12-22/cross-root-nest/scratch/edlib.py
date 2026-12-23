import re
def load(f): return open(f).read()
def save(f,s): open(f,'w').write(s)
class E:
    def __init__(s,f): s.f=f; s.t=load(f)
    def rep(s,a,b,cnt=1):
        assert s.t.count(a)==cnt,(s.f,s.t.count(a),a[:120]); s.t=s.t.replace(a,b)
    def before(s,a,b): s.rep(a,b+a)
    def after(s,a,b): s.rep(a,a+b)
    def done(s): save(s.f,s.t)
