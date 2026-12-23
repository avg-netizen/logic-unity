"""words of the main text and the appendices without citations, tables and example blocks; citations lost against the version of a commit"""
import re,subprocess,sys
F='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md'
old=subprocess.run(['git','-C',F.rsplit('/',4)[0],'show','e5058ff:lanes/main/cross-root/EXPOSITION.md'],capture_output=True,text=True).stdout
new=open(sys.argv[1] if len(sys.argv)>1 else F).read()
def words(t,full=False):
    if not full:
        t=re.sub(r'```.*?```','',t,flags=re.S); t='\n'.join(l for l in t.split('\n') if not l.startswith('|')); t=re.sub(r'\[[^\]]*`[^\]]*\]','',t)
    return len(t.split())
def cites(t): return {x for b in re.findall(r'\[([^\]]*`[^\]]*)\]',t) for x in re.findall(r'`([^`]+)`',b)}
for n,t in (('old',old),('new',new)):
    m,a=t.split('# Appendices'); print(n,'main',words(m),words(m,True),'appendices',words(a),words(a,True),'cited',len(cites(t)))
    print('  by section',[(s.split('\n')[0][:12],words(s)) for s in re.split(r'\n## ',m)])
print('lost',sorted(cites(old)-cites(new))); print('added',sorted(cites(new)-cites(old)))
