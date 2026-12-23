"""gen.py Spec.txt Out  -- restatement module. Spec: lines '#mod Name' (extra import), '## text' (section docs),
'@ Module thm newname [n]' followed by docstring lines. The statement and its context (open, variable, notation) are copied from the source."""
import json,re,sys,os
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
C='/home/other/storage/projects/palace2/projects/inverse/alexander-open-problems-results/alexander-dissertation-lean/Alexander313/Carlson/'
def src(m):
    for p,i in ((R,'LogicUnity.CrossRepo.'),(C,'Alexander313.Carlson.')):
        if os.path.exists(p+m+'.lean'): return open(p+m+'.lean').read().split('\n'),i+m
    raise SystemExit('no module '+m)
CTX=re.compile(r'^(open|variable|universe|local notation|local infix|local prefix|local postfix|scoped notation|include|omit|set_option (?!maxH|linter)|attribute \[local|local macro|local instance|private abbrev|local syntax)')
def find(m,t):
    L,imp=src(m); pre=[];prei=-99; ns=[];stack=[];ctx=[]; i=0; incom=0
    while i<len(L):
        l=L[i]
        if incom or l.lstrip().startswith('/-'):
            incom+=l.count('/-')-l.count('-/'); i+=1; continue
        s=re.match(r'^(noncomputable section|public section|section|namespace|mutual|end)\b\s*(\S*)',l)
        if s:
            k,n=s.groups()
            if k=='end':
                a=stack.pop(); ctx=ctx[:a[1]]; ns=ns[:a[2]]
            else:
                stack.append((k,len(ctx),len(ns)))
                if k=='namespace':
                    for part in n.split('.'):
                        ns.append(part)
                        if '.'.join(ns) not in ('LogicUnity','LogicUnity.CrossRepo'): ctx.append('open '+'.'.join(ns))
            i+=1; continue
        h=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:protected |noncomputable )*(theorem|lemma|def|instance|abbrev)\s+([^\s:({\[]+)',l)
        if h and h.group(2)==t:
            b=l[l.index(t,l.index(h.group(1))+len(h.group(1)))+len(t):]; j=i
            while True:
                q=b.find(':=')
                # skip := within brackets
                d=0;cut=None
                for x,c in enumerate(b):
                    if c in '([{⟨': d+=1
                    if c in ')]}⟩': d-=1
                    if d==0 and b[x:x+2]==':=': cut=x;break
                w=re.search(r'\bwhere\b',b)
                if cut is not None: b=b[:cut];break
                if w: b=b[:w.start()];break
                j+=1
                if re.match(r'\s*\|\s',L[j]) : break
                b+='\n'+L[j]
            return h.group(1),b.rstrip(),ctx+(pre if pre and not any(re.match(r'(theorem|lemma|def) ',z) for z in L[prei:i]) else []),'.'.join(ns+[t]),imp
        if re.match(r'^(open|include|omit)\b.* in\s*$',l): pre=(pre if prei==i-1 else [])+[l[:l.rindex(' in')]]; prei=i; i+=1; continue
        if CTX.match(l) and not re.match(r'^open .* in\s*$',l) and not re.match(r'.* in\s*$',l):
            b=l
            while i+1<len(L) and L[i+1].startswith((' ','\t')): i+=1; b+='\n'+L[i]
            pa=re.match(r'^private abbrev (\S+)\s*(?::[^=]*)?:=\s*(.*)$',b,re.S)
            if pa: b='set_option quotPrecheck false in\n'+f'local notation "{pa.group(1)}" => {pa.group(2)}'
            ctx.append(b)
        i+=1
    raise SystemExit(f'no {t} in {m}')
def args(b):
    out=[];d=0;st=''
    for x,c in enumerate(b):
        if d==0 and c==':' : break
        if c in '([{⟨':
            if d==0: st=x
            d+=1
        if c in ')]}⟩':
            d-=1
            if d==0 and b[st]=='(':
                out+= b[st+1:x].split(':')[0].split()
    return out
DR='' if '-w' in sys.argv else 'set_option linter.all false\nset_option linter.unreachableTactic false\nset_option linter.unusedTactic false\n\n'
def split(ctx):
    out=[]
    for c in ctx:
        if c.startswith('open ') and '(' not in c and ' hiding ' not in c and ' renaming ' not in c:
            w=c.split()[1:]; h='open '
            if w[0]=='scoped': h='open scoped '; w=w[1:]
            out+=[h+x for x in w]
        elif c.startswith('variable'):
            d=0;st=0
            for x,ch in enumerate(c):
                if ch in '([{⟨':
                    if d==0: st=x
                    d+=1
                elif ch in ')]}⟩':
                    d-=1
                    if d==0: 
                        e=re.sub(r'\s+',' ',c[st:x+1]); g=re.match(r'^([({])([^:⟨]*):(.*)([)}])$',e)
                        if g and len(g.group(2).split())>1: out+=[f'variable {g.group(1)}{v} :{g.group(3)}{g.group(4)}' for v in g.group(2).split()]
                        else: out.append('variable '+e)
        elif c.startswith('include '): out+=['include '+x for x in c.split()[1:]]
        elif c.startswith('universe '): out+=['universe '+x for x in c.split()[1:]]
        else: out.append(c)
    return list(dict.fromkeys(out)) if False else out
def join(p):
    out=[]
    for c in p:
        for h in ('open scoped ','open ','variable ','include ','universe '):
            if c.startswith(h):
                r=c[len(h):]
                if out and out[-1][0]==h and '(' not in (r+out[-1][1] if h=='open ' else '') and not(h=='open ' and (r.startswith('scoped') )):
                    last=out[-1][1].split('\n')[-1]
                    if h=='variable ':
                        # join equal binders
                        g=re.match(r'^([({])(\S+) :(.*)([)}])$',r); q=re.search(r'([({])([^(){}:\[\]]*?) :([^(){}\[\]]*)([)}])$',out[-1][1])
                        if g and q and g.group(1)==q.group(1) and g.group(3)==q.group(3):
                            out[-1][1]=out[-1][1][:q.start()]+f'{q.group(1)}{q.group(2)} {g.group(2)} :{q.group(3)}{q.group(4)}'; break
                    out[-1][1]+=('\n  ' if len(last)+len(r)>92 else ' ')+r
                else: out.append([h,r])
                break
        else: out.append(['',c])
    return [h+r for h,r in out]
def parse(spec):
    imps=[];secs=[];cur=None;heads=[]
    for l in open(spec).read().split('\n'):
        if l.startswith('#mod'): imps.append(src(l.split()[1])[1])
        elif l.startswith('## '): cur=['sec',l[3:]]; secs.append(cur)
        elif l.startswith('#raw '): cur=['raw',open(l.split()[1]).read()]; secs.append(cur)
        elif l.startswith('@ '):
            p=l.split(); cur=['thm',p[1],p[2],p[3],[],' '.join(p[4:])]; secs.append(cur)
        elif l.startswith('% '): cur.append(l[2:].split(' => '))
        elif l.startswith('! '): heads.append(l[2:])
        elif cur and cur[0]=='sec' and l.strip(): cur[1]+='\n'+l
        elif cur and cur[0]=='thm' and l.strip(): cur[4].append(l)
    return imps,secs,heads
def main(spec,out,fixed,trim=None,alone=False):
    trim=trim or {}
    imps,secs,heads=parse(spec); body=[];last=None;where={}
    for s in secs:
        if s[0]!='thm':
            if last is not None: body.append('end\n'); last=None
            if s[0]=='sec':
                t,_,r=s[1].partition('\n'); body.append('/-! ### '+t+('\n'+r if r else '')+' -/\n')
            else: body.append(s[1])
            continue
        _,m,t,n,doc,pf=s[:6]
        k,st,ctx,full,imp=find(m,t)
        for x,y in s[6:]: st=st.replace(x,y)
        if imp not in imps: imps.append(imp)
        p=trim[n] if n in trim else split(ctx); key=tuple(p)
        if key!=last or alone:
            if last is not None: body.append('end\n')
            body.append('section\n'+'\n'.join(join(p))+'\n'); last=key
        a=args(st)
        if n in fixed: proof=fixed[n]
        elif pf: proof=pf.replace('$',full)
        else:
            alts=[' '.join([full]+['_']*u+a) for u in range(0,6)]
            proof='by first '+' '.join(f'| (exact {x}; trace "W {n} {x}")' for x in alts)+f' | (apply {full} <;> (first | assumption | infer_instance); trace "W {n} by apply {full} <;> first | assumption | infer_instance")'
        where[n]=p
        body.append('/-- '+'\n'.join(doc)+' -/\n'+('theorem ' if k in('theorem','lemma','instance') else 'noncomputable def ')+n+st+' :=\n  '+proof+'\n')
    if last is not None: body.append('end\n')
    title=heads[0]; doc='\n'.join(heads[1:])
    o='\n'.join('import '+i for i in imps)+f'\n\n/-!\n# {title}\n\n{doc}\n-/\n\nnamespace LogicUnity.CrossRepo.{out}\n\nset_option autoImplicit false\n\n'+DR+'\n'.join(body)+f'\nend LogicUnity.CrossRepo.{out}\n'
    o=o.replace('section\n\n/--','section\n/--')
    open(out+'.lean','w').write(o)
    return where
if __name__=='__main__':
    spec,out=sys.argv[1:3]
    fx=json.load(open(out+'.fix.json')) if os.path.exists(out+'.fix.json') else {}
    if '-w' in sys.argv:
        for l in re.sub(r'\n(?![^\n]*?\.lean:|W )',' ',open(out+'.log').read()).split('\n'):
            w=re.search(r'\bW (\S+) (.*)$',l)
            if w: fx[w.group(1)]=re.sub(r'\s+',' ',w.group(2)).strip()
        json.dump(fx,open(out+'.fix.json','w'),ensure_ascii=False,indent=0)
    tr=json.load(open(out+'.ctx.json')) if os.path.exists(out+'.ctx.json') else {}
    main(spec,out,fx,tr)
