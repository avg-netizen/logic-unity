import re,sys,subprocess
def f(s):
    m=s[:s.index('\n# Appendices')]
    n=re.sub(r'```.*?```','',m,flags=re.S);n=re.sub(r' ?\[[^\]]*`[^\]]*\]','',n)
    return len([w for w in n.split() if re.search(r'\w',w)])
R='/home/other/storage/projects/palace2/projects/logic-unity/'
P='lanes/main/cross-root/EXPOSITION.md'
print('now',f(open(R+P).read()))
for c in subprocess.check_output(['git','-C',R,'log','--format=%h','-4','--',P],text=True).split(): print(c,f(subprocess.check_output(['git','-C',R,'show',c+':'+P],text=True)))
