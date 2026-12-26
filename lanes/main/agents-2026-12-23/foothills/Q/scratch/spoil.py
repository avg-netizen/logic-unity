"""negative test for the Lean certificates: change one entry of one table or tree of RoadFootAutoLex, 24 times; every changed file has to fail.
Each changed theorem list is put into one file per change, in namespaces; Lean must report an error in every namespace."""
import re,sys,random
src,out=sys.argv[1:3]; s=open(src).read(); random.seed(5)
i=s.index('namespace '); head,body=s[:i],s[i:]; body=body[:body.index('theorem step_iff')]
o=[head[:head.index('/-!')]]; k=0
def emit(b,what):
    global k
    k+=1; o.append(re.sub(r'^namespace \S+',f'/- {what} -/\nnamespace Spoil{k}',b)+f'end Spoil{k}\n')
for d,w,n in (('LD',2,64),('LD',2,64),('LD',2,64),('LD',2,64),('LD',2,64),('LD',2,64),('RD',3,96),('RD',3,96),('RD',3,96),('RD',3,96)):
    e=random.randrange(n); m=re.search(rf'def {d} : ℕ := (0x[0-9a-f]+)',body); v=int(m.group(1),16)^(1<<(w*e+random.randrange(w)))
    emit(body[:m.start(1)]+hex(v)+body[m.end(1):],f'{d} entry {e}')
for t in ('t1','t2','t3','t4'):
    m=re.search(rf'def {t} : T := (.*)',body)
    for _ in range(2):
        N=list(re.finditer(r'\.l (\d+) (\d+) \.l',m.group(1))); x=random.choice(N); a=m.start(1)+x.start(); b=m.start(1)+x.end()
        emit(body[:a]+'.l 999999 0 .l'+body[b:],f'{t} node {x.group(1)} replaced')
m=re.search(r'Nat.testBit (0x[0-9a-f]+)⟩\ndef A',body)
for bit in (0,1,2,3): emit(body[:m.start(1)]+hex(int(m.group(1),16)^(1<<bit))+body[m.end(1):],f'accepting state {bit}')
open(out,'w').write('\n'.join(o)); print(k,'changed certificates')
