import re,glob,os,subprocess,time,sys
I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
W='/tmp/claude-1002/s/862958720427/scratchpad/doti/'
O=W+'ol2/LogicUnity/CrossRepo/'; os.makedirs(O,exist_ok=True)
R='/home/other/storage/projects/palace2/projects/'
ks=':'.join(sorted(glob.glob(R+'logic-unity/lean/.lake/packages/*/.lake/build/lib/lean')))
env=dict(os.environ,LEAN_PATH='/tmp/claude-1002/s/862958720427/scratchpad/doti/ol2:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/Cli/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/batteries/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/Qq/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/aesop/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/plausible/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/alexander-thesis-3-1-1-lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/.lake/build/lib/lean:/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/lib/lean')
fs={os.path.basename(f)[:-5]:open(f).read() for f in glob.glob(I+'DotIClosurePositiveRepair*.lean')}
dep={n:[d for d in re.findall(r'^import LogicUnity\.CrossRepo\.(\S+)',t,re.M) if d in fs] for n,t in fs.items()}
done={}
def go(n):
    if n in done: return
    for d in dep[n]: go(d)
    t0=time.time()
    p=subprocess.run(['/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot','timeout','1200','/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean','-j2','-R',I,'-o',O+n+'.olean',I+n+'.lean'],env=env,capture_output=True,text=True,cwd=W)
    out=p.stdout+p.stderr
    open(W+n+'.log','w').write(out); done[n]=p.returncode
    print(n,'exit',p.returncode,'%ds'%(time.time()-t0),'errors',out.count('error'),flush=True)
for n in sorted(fs): go(n)
print('TOTAL',len(done),'ok',sum(v==0 for v in done.values()))
