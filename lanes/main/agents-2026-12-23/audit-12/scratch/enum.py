# enum.py: all valid tapes with N rows, from the text of RowAt and Valid (RawBLPWellFormed.lean) alone, by trying every list of numbers and every step.
# Not used: the shape of rows known from other programs. usage: enum.py N > list ; the numbers per place on stderr
import sys, itertools
def step_ok(n,l): return (n%2==1 and 2*l+1==n) or (n==4 and l==1) or (4<n and n%2==0 and (2*l==n or 2*l+2==n))
def rows_at(i):
    out=[]
    # increasing with last entry i+1: every entry is one of 0..i+1; the entries are tried over 0..i+3 and rejected by the conditions
    for n in range(0,i+5):
        for r in itertools.combinations(range(i+4),n):
            if n<3 or r[-2]!=i or r[-1]!=i+1: continue
            out+=[(r,l) for l in range(0,n+4) if step_ok(n,l)]
    return out
base=(((0,1,2),1),((0,1,2,3),1))
N=int(sys.argv[1]); R={i:rows_at(i) for i in range(1,N+1)}
print({i:len(R[i]) for i in R},file=sys.stderr)
assert base[0] in R[1] and base[1] in R[2]
sh=lambda r:','.join(map(str,r[0]))+'/'+str(r[1]); c=0; w=sys.stdout.write
for t in itertools.product([base[0]],[base[1]],*[R[i] for i in range(3,N+1)]): c+=1; w(' '.join(map(sh,t))+'\n')
print('tapes',c,file=sys.stderr)
