"""Common part of the ports from RoadWeakBaseCovUp* (namespace Cup.Box) to RoadWeakBaseGamUp* (Gup.Box)."""
import re,os
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'; O=os.path.dirname(os.path.abspath(__file__))+'/'
class T:
    def __init__(s,name): s.t=open(R+name+'.lean').read()
    def r(s,a,b,n=1):
        assert s.t.count(a)==n,(s.t.count(a),a[:100]); s.t=s.t.replace(a,b)
    def cut(s,a,b,new=''):
        assert s.t.count(a)==1 and s.t.count(b)>=1,(s.t.count(a),s.t.count(b),a[:70],b[:70])
        i=s.t.index(a); j=s.t.index(b,i); s.t=s.t[:i]+new+s.t[j:]
    def head(s,new): i=s.t.index('namespace LogicUnity'); s.t=new+s.t[i:]
    def sub(s,a,b): s.t=re.sub(a,b,s.t)
    def common(s):
        """no explicit S, no Cup names, boxes k without a bound"""
        s.t=s.t.replace('LogicUnity.CrossRepo.WeakBase.Cup.Box','LogicUnity.CrossRepo.WeakBase.Gup.Box')
        s.t=s.t.replace('variable (S : LS 𝔐)\n','variable [LS 𝔐]\n').replace('(S : LS 𝔐) ','')
        s.sub(r'\bS\.(sig_ok|sig_mem|fn_quo)\b',r'(LS.\1 (𝔐 := 𝔐))'); s.sub(r'(?<![\w.])S\.(\w+)',r'LS.\1')
        s.t=s.t.replace('(Q S)','Q'); s.sub(r"\((\w+'?) S\)",r'\1'); s.sub(r"(?<=[\w)']) S(?=[ ),⟩\]\n])(?! ⟹)",'')
        s.sub(r'\bfn_v\.app1','(LS.fn_v (𝔐 := 𝔐)).app1'); s.sub(r'(?<![\w.])v (?=\(|L\b)','LS.v ')
    def save(s,name):
        assert not re.search(r"(?<![\w.])S(?![\w.(])",s.t.split('-/\n\nnamespace')[1]), [m.group(0) for m in re.finditer(r"(?s).{0,40}(?<![\w.])S(?![\w.(]).{0,20}",s.t.split('-/\n\nnamespace')[1])]
        open(O+name+'.lean','w').write(s.t)
