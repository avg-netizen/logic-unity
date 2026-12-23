"""defs.py ROOT[,ROOT] name…: every declaration of the names in the import closure of the module ROOT (short name after CrossRepo), with file and line."""
import re,sys,os
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/'
def path(m): return L+m.replace('.','/')+'.lean'
def closure(rs):
    seen=set(); st=['LogicUnity.CrossRepo.'+r for r in rs]
    while st:
        m=st.pop()
        if m in seen or not os.path.exists(path(m)): continue
        seen.add(m); st+=re.findall(r'^(?:public )?import ([\w.]+)',open(path(m)).read(),re.M)
    return sorted(seen)
if __name__=='__main__':
    C=closure(sys.argv[1].split(','))
    src={m:open(path(m)).read() for m in C}
    for n in sys.argv[2:]:
        print('=====',n)
        pat=re.compile(r'^(?:@\[[^\]]*\] *)?(?:noncomputable |private |protected )*(?:theorem|lemma|def|abbrev|inductive|structure) (?:[\w.]+\.)?'+re.escape(n)+r'(?![\w\'.])',re.M)
        for m,t in src.items():
            for x in pat.finditer(t):
                j=x.start(); pre=t[:j].rstrip(); d=''
                if pre.endswith('-/') and pre.rfind('/--')>=0: d=pre[pre.rfind('/--'):]+'\n'
                body=t[j:].split('\n\n')[0]
                if re.match(r'(?:@\[.*?\] *)?(theorem|lemma)',body): body=re.split(r':=',body)[0]
                print('--',m.split('.')[-1],t[:j].count('\n')+1); print(d+body[:3500])
