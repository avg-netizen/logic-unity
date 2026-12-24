# The page before section 5 against the program: every row written there, and every renaming.
import sys,re
sys.path.insert(0,sys.argv[1]); from defs import *
t=open(sys.argv[2]).read(); t=t[t.index('**Example:** p = move'):t.index('**The parser on this tape')]
U=prt(M(S,S,[S],[0,1])); n=0
for line in t.split('\n'):
    m=re.match(r'\| (\d+)(?:–(\d+))? \|',line)
    if not m: continue
    a=int(m[1])
    for k,(xs,l) in enumerate(re.findall(r'\(([\d,]+);(\d)\)',line)):
        assert U[a-1+k]==(tuple(map(int,xs.split(','))),int(l)),(a,k); n+=1
assert (tuple([0,1,2,25,46,47]),3)==U[45]==node(25,46)
c=lambda a,d,z:act(lambda x:x if x<3 else a if x==3 else x+d,F)==U[z-1:z+4]
assert c(3,0,4) and c(13,11,15) and c(11,16,20) and c(29,27,31) and c(27,32,36) and c(25,37,41)
assert U[24:40]==L(0,F,F,25) and U[8:24]==L(0,F,F,9)
print(n,'rows of the page agree; renamings agree')
