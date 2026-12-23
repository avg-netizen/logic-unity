import time,json,re,subprocess,sys,os,gen
spec,out=sys.argv[1]+'.txt',sys.argv[2]
fx=json.load(open(out+'.fix.json')) 
T='T'+out
def errs():
    import time
    while True:
        r=subprocess.run(['bash','checkfull.sh',T,'600'],capture_output=True,text=True).stdout
        gx=re.search(r'EXIT (\d+)',r)
        if gx and gx.group(1) in '01': break
        print('retry',r[-80:].strip(),flush=True); time.sleep(20)
    t=open(T+'.log').read(); L=open(T+'.lean').read().split('\n'); bad=set()
    for k in re.findall(r'\.lean:(\d+):\d+: error',t):
        k=int(k)-1
        # section containing line k
        j=k
        while j<len(L) and not re.match(r'(theorem|noncomputable def) (\S+)',L[j]): j+=1
        i=k
        while i>=0 and not re.match(r'(theorem|noncomputable def) (\S+)|section',L[i]): i-=1
        h=L[i] if i>=0 else ''
        g=re.match(r'(theorem|noncomputable def) ([^\s:({\[]+)',h) or (re.match(r'(theorem|noncomputable def) ([^\s:({\[]+)',L[j]) if j<len(L) else None)
        if g: bad.add(g.group(2))
        else: print('?',k)
    if gx.group(1)=='1' and not bad: print('!! exit 1 without a named error',flush=True); bad=set(cur)
    return bad
ct=json.load(open(out+'.ctx.json')) if os.path.exists(out+'.ctx.json') else {}
cur={}
if '-n' not in sys.argv:
    import pre
    f=pre.prefilter(spec,ct); cur=gen.main(spec,T,fx,f,True); b=errs(); print('prefilter bad',b,flush=True)
    ct={**ct,**{n:v for n,v in f.items() if n not in b}}; json.dump(ct,open(out+'.ctx.json','w'),ensure_ascii=False,indent=0)
cur=gen.main(spec,T,fx,ct,True); b=errs()
print('start',len(cur),'bad',b)
if b: sys.exit(1)
# chunked greedy: remove blocks of size c, then 1
import copy
for c in (6,1):
    pos={n:len(p) for n,p in cur.items()}
    while any(v>0 for v in pos.values()):
        tr=copy.copy(cur); did=set()
        for n in cur:
            if pos[n]>0:
                lo=max(0,pos[n]-c); tr[n]=cur[n][:lo]+cur[n][pos[n]:]; pos[n]=lo; did.add(n)
        gen.main(spec,T,fx,tr,True); b=errs()
        for n in did-b: cur[n]=tr[n]
    json.dump(cur,open(out+'.ctx.json','w'),ensure_ascii=False,indent=0)
    print(c,sum(map(len,cur.values())),max(map(len,cur.values())),time.strftime('%T'),flush=True)
gen.main(spec,T,fx,cur,True); print('end bad',errs())
gen.main(spec,out,fx,cur)
