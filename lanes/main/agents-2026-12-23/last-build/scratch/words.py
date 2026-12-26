# words.py FROM: in the modules added or changed since the commit FROM, code without comments and strings: sorry, admit, native_decide, axiom, unsafe, opaque, partial, implemented_by, extern, csimp, skipKernelTC, addDeclWithoutChecking, ofReduceBool
import re,subprocess,sys,os
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
fs=[f for f in subprocess.run(['git','diff','--name-only','--diff-filter=AM',sys.argv[1],open('lanes/main/agents-2026-12-23/last-build/scratch/base.txt').read().strip(),'--','lean'],capture_output=True,text=True).stdout.split() if f.endswith('.lean')]
def strip(t):
    out=[];i=0;d=0
    while i<len(t):
        if t[i:i+2]=='/-': d+=1;i+=2
        elif t[i:i+2]=='-/' and d: d-=1;i+=2
        elif d: out.append('\n' if t[i]=='\n' else '');i+=1
        elif t[i:i+2]=='--':
            while i<len(t) and t[i]!='\n': i+=1
        elif t[i]=='"':
            i+=1
            while i<len(t) and t[i]!='"': i+=2 if t[i]=='\\' else 1
            i+=1
        else: out.append(t[i]);i+=1
    return ''.join(out)
n=0
for f in fs:
    for k,l in enumerate(strip(open(f).read()).split('\n'),1):
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|opaque|partial|implemented_by|extern|csimp|ofReduceBool|addDeclWithoutChecking)\b|skipKernelTC',l): n+=1; print(f.split('/')[-1],k,l.strip()[:160])
print(len(fs),'files,',n,'lines found')
