import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
def rd(f,a,b):  # lines from the first that starts with a up to (not including) the next that starts with b
    s=open(L+f).read().split('\n'); i=next(k for k,x in enumerate(s) if x.startswith(a)); j=next(k for k in range(i+1,len(s)) if s[k].startswith(b)); return '\n'.join(s[i:j])
def cv(t):
    for a,b in [('DfF','AfF'),('DfO','AfO'),('Df','Af'),('dff','aff'),('dfr','afr')]: t=re.sub(r'\b'+a+r'\b',b,t)
    return t
