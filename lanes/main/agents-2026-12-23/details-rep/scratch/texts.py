# replaces six long paragraphs of ROADMAP-DETAILS.md; checks: each old text occurs once, no name, path, number or grade is lost; writes a patched copy
import sys,re
D='/home/other/storage/projects/palace2/projects/logic-unity/'; H=D+'lanes/main/agents-2026-12-23/details-rep/scratch/'
s=open(sys.argv[2] if len(sys.argv)>2 else D+'ROADMAP-DETAILS.md').read(); L=s.split('\n')
def para(start):
    c=[l for l in L if l.startswith(start)]
    assert len(c)==1,(start,len(c)); return c[0]
rd=lambda f: open(H+f).read().rstrip('\n')
T=[]
T.append(('named map',para('**Strength of the level with one named map (`rep S`)** ['),rd('new65.md')))
T.append(('closed sets',para('Beyond the level, for all countable well-orders X given by their order relation alone'),rd('new232.md')))
o=para('**For every base step, 24 December**')
# only cut into points; two small changes
n=o
def r(a,b):
    global n
    assert n.count(a)==1,(n.count(a),a); n=n.replace(a,b)
r(' In Lean, in every model of RCA₀, for steps that also','\n\n- *In Lean*, in every model of RCA₀, for steps that also')
r(' The modules `RoadWeakBaseBat*` do the same','\n- *Without that condition:* the modules `RoadWeakBaseBat*` do the same')
r(' There the canonical tapes over T are a set','\n- *As a set:* the canonical tapes over T are a set')
r(' With T as a set variable these are single sentences:','\n- *With T as a set variable* these are single sentences:')
r('unique reading (`stpUni_prv`)','that two legal sources have the same tape iff their values are equivalent (`stpUni_prv`)')
r(' On ℕ each `Segment T`','\n- *On ℕ* each `Segment T`')
r(' Not in Lean: the parser','\n- *Not in Lean:* the parser')
r(' Open: whether','\n- *Open:* whether')
T.append(('base step',o,n))
T.append(('toward Lean',para('**Toward a proof in Lean** ('),rd('new462.md')))
T.append(('calibration',para('**Calibration:** the order has type'),rd('new464.md')))
T.append(('status of the Lean proof','a proof in Lean stays the ideal and is open. The paper proof is complete','a proof in Lean stayed the ideal; since 24 December it is there for the well-order of the canonical codes from KT(Σ), in every model of RCA₀ and as a derivable sentence (`rca_main`, below). The paper proof is complete'))
norm=lambda t: re.sub(r'`?lanes/main/agents-2026-12-23/([a-z0-9-]+)/NOTE\.md`?',r'N:\1',t)
def names(t):
    t=norm(t); b=set()
    for x in re.findall(r'`([^`]+)`',t):
        if '{' in x:
            p,i,q=re.match(r'(.*)\{(.*)\}(.*)',x).groups(); b|={p+y+q for y in i.split(',')}
        else: b.add(x)
    return b
last=lambda x:x.split('.')[-1] if '/' not in x else x
import hashlib
SHA={'named map': 'a5c8902bc8b4', 'closed sets': 'e2b05dfada6d', 'base step': '28451c12a217', 'toward Lean': '161c1cf11a66', 'calibration': '9ffc6bf294b3', 'status of the Lean proof': '5955cc152927'}
ALT={'named map':'40a3a8eb5b10'} # the same paragraph with texts 2 and 3 of one-list/NOTE.md installed
bad=0; out=s
for w,a,b in T:
    if hashlib.sha256(a.encode()).hexdigest()[:12] not in (SHA[w],ALT.get(w)): print('CHANGED since the comparison:',w); bad+=1; continue
    if s.count(a)!=1: print('COUNT',s.count(a),w); bad+=1; continue
    N={last(x) for x in names(b)}; allN=norm(b)
    lost=sorted(x for x in names(a) if last(x) not in N and x not in allN and 'N:'+x not in allN)
    nn=sorted(set(re.findall(r'N:[a-z0-9-]+',norm(a)))-set(re.findall(r'N:[a-z0-9-]+',norm(b))))
    g={k:(a.count(k),b.count(k)) for k in('[hand','[source','[computation','[Lean')}
    print(w,'| lost names',lost,'| lost notes',nn,'|',g,'| paragraphs',len([l for l in b.split('\n') if l]),'longest',max(map(len,b.split('\n'))),'was',len(a))
    out=out.replace(a,b)
if len(sys.argv)>1 and not bad: open(sys.argv[1]+'/ROADMAP-DETAILS.md','w').write(out); print('written',len(s),'->',len(out))
print('bad',bad)
