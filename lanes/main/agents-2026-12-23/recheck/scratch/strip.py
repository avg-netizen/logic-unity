"""After corrections.py apply: for each module given by `corrections.py modules`, the file in HEAD and the file on disk are compared without their comments.
Second reading, independent of corrections.py: comments are removed by counting /- and -/ with a regular expression; also the diff lines are counted."""
import re,subprocess,sys  # python3 strip.py [commit before the change, else HEAD]
R='/home/other/storage/projects/palace2/projects/logic-unity/'
def strip(t):
    o=[];d=0
    for x in re.split(r'(/-|-/|"(?:\\.|[^"\\])*"|--[^\n]*)',t):
        if x=='/-': d+=1
        elif x=='-/' and d: d-=1
        elif d: continue
        elif x.startswith('--'): continue
        else: o.append(x)
    assert d==0; return ''.join(o)
ms=subprocess.run(['python3','corrections.py','modules'],capture_output=True,text=True).stdout.split();same=diff=0
for m in ms:
    f='lean/'+m.replace('.','/')+'.lean'
    a=subprocess.run(['git','-C',R,'show',(sys.argv[1] if len(sys.argv)>1 else 'HEAD')+':'+f],capture_output=True,text=True).stdout;b=open(R+f).read()
    if a==b: print('no change at all',m)
    if strip(a)==strip(b): same+=1
    else: diff+=1;print('CODE DIFFERS',m)
print(same,'modules the same without comments,',diff,'not')
