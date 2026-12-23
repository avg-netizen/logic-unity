import re
def paras(t):
    out=[];cur=[];fence=False
    for l in t.split('\n'):
        if l.startswith('```'): fence=not fence
        if l=='' and not fence:
            if cur: out.append('\n'.join(cur)); cur=[]
        else: cur.append(l)
    if cur: out.append('\n'.join(cur))
    return out
if __name__=='__main__':
    P=paras(open('old.md').read())
    for i,p in enumerate(P): print(i,len(p.split()),p[:95].replace('\n',' / '))
