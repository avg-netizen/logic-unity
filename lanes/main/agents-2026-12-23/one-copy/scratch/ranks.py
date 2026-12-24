# ranks.py <file of tapes> <seconds>: ranks by the tape tool, kept in ranks.txt (tape <tab> text)
import sys,subprocess,os
f,lim=sys.argv[1],sys.argv[2]
R={}
if os.path.exists('ranks.txt'):
    for l in open('ranks.txt'):
        a,b=l.rstrip('\n').split('\t'); R[a]=b
Q=[l.strip() for l in open(f) if l.startswith('(0,1,2)/1')]
Q=[q for q in dict.fromkeys(Q) if q not in R]
open('batch.tmp','w').write(''.join('--limit %s %s\n'%(lim,q) for q in Q))
if Q:
    p=subprocess.Popen(['../../tape-tool/tape.sh','--batch','batch.tmp'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
    out=open('ranks.txt','a'); i=-1; got=None; last=''
    def put():
        if i>=0: out.write(Q[i]+'\t'+(got if got is not None else '? '+last)+'\n'); out.flush()
    for l in p.stdout:
        l=l.rstrip('\n')
        if l.startswith('== '): put(); i+=1; got=None; last=''
        elif l.startswith('rank:'): got=l[5:].split('   (')[0].strip()
        elif l: last=l[:80]
    put()
    print(len(Q),'asked,',i+1,'answered')
