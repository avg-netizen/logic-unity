"""Writes lanes/main/cross-root/MODULES.md. Input: mods.txt, graph.txt (Graph.lean), edges.txt (Edges.lean), lines.txt (one line in words for each module, by hand),
guess.txt (what a module is that no main result uses, by hand), ROADMAP.md, the sources. `make.sh` does all steps."""
import subprocess
from survey import *
mod,cm,kind,name,E,M,fam,hand=data()
idx={n:i for i,n in fam.items()}
LET=[('M','`mainResults`'),('W','`moreResults`'),('A','`arithResults`'),('P','`rootResults`'),('L','`runResults`'),('J','`jointResults`'),('N','`countResults`'),('B','`baseResults`'),('F','`benchmark`, the completion test'),('Q','`mainQuestion_iff`'),('R','a theorem named in the row CROSS-ROOT of ROADMAP.md or in STATE.md'),
 ('0','stage 0'),('2b','stage 2b'),('2c','stage 2c'),('3','stage 3'),('K','Track A'),('T','the gap theorem `TreeGap.gap_theorem`')]
G=groups();col=[n for n,_ in next(g for g in G if g[0].startswith('Collections'))[2]]
use=collections.defaultdict(set);rs={}
for g,x,j in M:
    r=reach(E,j);rs[j]=r
    for k in {cm[a] for a in r}: use[k]|=set(g)
mr=set().union(*rs.values())
cr=set()
for n in col:
    for x,j in hand[idx[n]]: cr|=reach(E,j)
cu={cm[a] for a in cr}
cite=collections.defaultdict(set)
for j,e in enumerate(E):
    for k in e:
        if cm[j]!=cm[k]: cite[k].add(cm[j])
by=collections.defaultdict(set)
for k,s in cite.items(): by[cm[k]]|=s
src={i:open(R+'lean/'+mod[i][0].replace('.','/')+'.lean').read() for i in fam}
L={i:src[i].count('\n') for i in fam}
def chief(i):
    """the theorem to name: the first one in bold in the header, else the first theorem in backticks there, else the last one of the file (the main results themselves come first)"""
    q=[x for _,x,j in M if cm[j]==i]
    if q: return '`, `'.join(q[:3])
    h=re.search(r'/-!(.*?)-/',src[i],re.S);h=h.group(1) if h else ''
    H={x.split('.')[-1]:x for x,_ in hand[i]}; F={x for x,_ in hand[i]}
    for blk in re.findall(r'\*\*(.*?)\*\*',h,re.S)+[h]:
        for x in re.findall(r'`([^`\s:]+)',blk):
            if x in F: return x
            if x.split('.')[-1] in H: return H[x.split('.')[-1]]
    if hand[i]: return hand[i][-1][0]
def letters(i):
    s=[a for a,_ in LET if a in use[i]]
    if s: return ' '.join(s)
    return 'C' if i in cu else '–'
title={}
for i in fam:
    m=re.search(r'^\s*#+ (.*)',src[i][src[i].find('/-!'):] if '/-!' in src[i] else '',re.M);title[fam[i]]=(m.group(1) if m else '').replace('CROSS-ROOT: ','').rstrip('.')
o=[];w=o.append
head=subprocess.run(['git','-C',R,'log','-1','--format=%h, %ad','--date=format:%d %B %H:%M'],capture_output=True,text=True).stdout.strip()
fams=set(fam);un=[i for i in fam if i not in use];nh=sum(len(h) for h in hand.values())
w('# The modules of CROSS-ROOT: what each one proves, and what rests on it\n')
w(f'Made by a program (`lanes/main/agents-2026-12-23/library-map/scratch/make.sh`) from the compiled files at commit {head}; the lines in words and the guesses in section 3 are written by hand. {len(fam)} modules `LogicUnity.CrossRepo.RoadCrossRoot…`, {sum(L.values())} lines, {nh} theorems. The prefix `RoadCrossRoot` is left out below.\n')
w('New here? Read [START-HERE.md](START-HERE.md) and [EXPOSITION.md](EXPOSITION.md) first; they explain the words tape, row, call, rank, chain, and the classes. Then section 2.1 below.\n')
w('## 1. How to read the table\n')
w('Each line gives the module, what it proves, one of its theorems, and in brackets the main results that rest on it. "Rests on" is read from the proofs, theorem by theorem: some definition or theorem of the module occurs, directly or through others, in the proof or the statement of the main result.\n')
w('| Letter | Main result | Rests on so many modules |\n|---|---|---|')
for a,t in LET:
    c=sum(1 for i in fam if a in use[i]);k=sum(1 for g,_,_ in M if a in g)
    if k: w(f'| {a} | {t}{f" ({k} theorems)" if k>1 else ""} | {c} |')
w(f'| C | none of these, but a theorem of the collections (section 2.2) | {sum(1 for i in un if i in cu)} |')
w(f'| – | neither | {sum(1 for i in un if i not in cu)} |\n')
w('Limits. A tactic, a notation or a rewriting step that holds by definition leaves no trace in a proof: so `MainCompTac`, the tactic behind the results on computability, shows too little. ROADMAP.md names more modules than theorems; a module that is only named there has no letter for it. A theorem that the compiler generated twice is counted in one of the two modules. The letters say what is used, not what is worth reading.\n')
w('The theorems meant by the letters with several: '+'; '.join(f'**{a}** '+', '.join(f'`{x}`' for g,x,_ in M if a in g) for a,_ in LET if sum(1 for g,_,_ in M if a in g)>1)+'.\n')
w('## 2. The modules by subject\n')
done=set();sec={n:k for k,g in enumerate(G,1) for n,_ in g[2]};D=collections.defaultdict(collections.Counter)
for k,s in by.items():
    if k in fam:
        for i in s:
            if i in fam and sec.get(fam[i])!=sec.get(fam[k]) and fam[i] in sec and fam[k] in sec: D[sec[fam[i]]][sec[fam[k]]]+=1
ba=sum(c for a,d in D.items() if a>2 for b,c in d.items() if b<a);al=sum(c for a,d in D.items() if a>2 for c in d.values())
w(f'From 2.3 on the sections stand so that a later one rests on earlier ones: {100*ba//al} of 100 citations between them go backwards. "Cites most" lists the sections with at least a tenth of the citations; sections 2.1 and 2.2 cite everything.\n')
for k,(t,intro,ms) in enumerate(G,1):
    ms=[(n,x) for n,x in ms if n in idx]
    if not ms: continue
    w(f'### 2.{k} {t}\n')
    tot=sum(D[k].values());q=[b for b,c in sorted(D[k].items()) if 10*c>=tot]
    if intro or q and k>2: w(((intro+' ' if intro else '')+('Cites most: '+', '.join(f'2.{b}' for b in q)+'.' if q and k>2 else '')).rstrip()+'\n')
    for n,x in ms:
        i=idx[n];done.add(i);c=chief(i);x=(x or title[n]+'.').rstrip();x=x[0].upper()+x[1:] if x[0].isalpha() else x
        w(f'- **`{n}`** {x}'+(f' `{c}`' if c and f'`{c}`' not in x else '')+f' [{letters(i)}]')
    w('')
rest=[i for i in fam if i not in done]
if rest:
    w('### Not yet sorted\n\nNew modules; the text is the title of the file.\n')
    for i in rest: c=chief(i);w(f'- **`{fam[i]}`** {title[fam[i]]}.'+(f' `{c}`' if c else '')+f' [{letters(i)}]')
    w('')
w('## 3. What no main result uses\n')
hr=sum(j in mr for h in hand.values() for _,j in h);hc=sum(j in mr or j in cr for h in hand.values() for _,j in h)
w(f'**Whole modules.** {len(un)} of the {len(fam)} modules ({sum(L[i] for i in un)} of {sum(L.values())} lines) are used by none of the main results; {sum(1 for i in un if i in cu)} of them are used by the collections. Counted by theorems: {hr} of {nh} theorems lie under a main result, {hc} with the collections. The rest is not waste: a theorem can be a result of its own.\n')
ix={m[0]:i for i,m in enumerate(mod)}
und=set();st=[cm[j] for _,_,j in M]
while st:
    i=st.pop()
    if i not in und: und.add(i);st+=[ix[y] for y in mod[i][1] if y in ix]
w(f'**Not used does not mean that it can go**: {sum(1 for i in un if i in und)} of the {len(un)} are still imported, directly or through others, by the files of the main results.\n')
w('The column "what it seems to be" is a **guess** for the user to decide; nothing was deleted or moved.\n')
N={'collection':'Collection','side':'Side result, worth keeping','superseded':'Superseded, by the guess','tool':'Part of the command-line tool','test':'Test or example'}
gs=[l.rstrip('\n').split('|') for l in open('guess.txt') if l[0]!='#'];seen=set()
w('| What it seems to be | Modules (lines) | Why |\n|---|---|---|')
for k in ('superseded','side','test','tool','collection'):
    for a,ms,y in gs:
        if a!=k: continue
        q=[idx[n] for n in ms.split() if n in idx and idx[n] in un];seen|=set(q)
        if q: w(f'| {N[k]} | '+', '.join(f'`{fam[i]}`'+('' if i in cu else '°')+f' ({L[i]})' for i in q)+f' | {y} |')
q=[i for i in un if i not in seen]
if q: w('| Not yet judged | '+', '.join(f'`{fam[i]}` ({L[i]})' for i in q)+' | |')
w('\n° also not used by the collections.\n')
ex=[(fam[i],sorted(fam[k] for k in by[i] if k in fams and k not in un)) for i in un]
part=[]
for i in fam:
    if i in un or fam[i] in col: continue
    h=hand[i];r=sum(j in mr for _,j in h);c=sum(j in mr or j in cr for _,j in h)
    if len(h)>=8 and 4*r<=len(h): part.append((r/len(h),fam[i],r,c,len(h),L[i]))
w('**Larger parts of modules that are used.** At least 8 theorems, and at most a quarter of them under a main result: often the main result uses only a definition or one lemma.\n')
w('| Module | Theorems | Under a main result | With the collections | Lines |\n|---|---|---|---|---|')
for _,n,r,c,k,l in sorted(part,key=lambda p:-p[5]): w(f'| `{n}` | {k} | {r} | {c} | {l} |')
w('')
try: w(open('imports.md').read())
except FileNotFoundError: pass
open(R+'lanes/main/cross-root/MODULES.md','w').write('\n'.join(o).rstrip()+'\n')
print(len(o),'lines;',len(rest),'not sorted;',len(q),'not judged;',len(part),'partly')
