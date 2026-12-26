#!/usr/bin/env python3
"""Makes a project of its own from the library: files cut down to the declarations that the given theorems use, names and module names unchanged.
cut.py <tables> <mathlib names> <target directory>
<tables>: output of ../slim-closure/scratch/graph.py and deps.lean; <mathlib names>: output of names.lean.
Read by it, from the directory in which the target directory lies: targets.txt (theorems, one per line; `file M` keeps module M whole), extra.txt (declarations to keep that neither the terms nor the text show;
the line `rule simp-rfl` keeps the `@[simp]` lemmas proved by `rfl` that speak only of kept things: simp uses them without a trace in the terms),
drop.txt (`module: text` of a line to leave out), remarks.txt, authors.txt, new/ (files written by hand, copied).
The old text at the head of a cut file is replaced by a list of the declarations that other files use; of the texts between declarations only headings stay, and only if everything below them is kept.
A unit is a declaration of the source (with its docstring, attributes and `… in` lines). A unit is kept if a target needs it through terms (types and
values in the compiled files) or through the text of a kept unit (names given to simp, unfold and so on)."""
import sys, re, pathlib, collections, subprocess, shutil, datetime
H = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(H.parent/'slim-closure/scratch')); sys.dont_write_bytecode = True
from load import load, reach
tab, mlf, out = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
d = load(tab); ML = set(open(mlf).read().split('\n'))
def words(f): return [l.split('#')[0].strip() for l in open(H/f) if l.split('#')[0].strip()] if (H/f).exists() else []
H = out.resolve().parent     # where targets.txt and the other lists are, beside the project
REM = [tuple(x.split(': ', 1)) for x in words('remarks.txt')]
AUTH = dict(x.split(': ', 1) for x in words('authors.txt'))
RULES = [x for x in words('extra.txt') if x.startswith('rule ')]
TARGET, EXTRA, DROP = words('targets.txt'), [x for x in words('extra.txt') if x not in RULES], [tuple(x.split(': ', 1)) for x in words('drop.txt')]
ID = r"[^\W\d][\w'!?₀-₉ᵢ-ᵪ]*(?:\.[^\W\d][\w'!?₀-₉ᵢ-ᵪ]*|\.\d+)*"
CMD = re.compile(r"(import|open|end|variable|section|namespace|noncomputable section|public section|include|omit|set_option|mutual|universe|attribute|example|#\w+|local|scoped|notation|infix\w*|prefix|postfix|macro\w*|syntax|elab\w*|run_cmd|export|deriving|initialize|suppress_compilation|/-!|/-|--)")
NOTA = re.compile(r'(@\[[^\]]*\]\s*)?((local|scoped)\s+)?(notation|infix|prefix|postfix|macro|syntax|elab)')
def pub(n):   # name without the private prefix
    m = re.match(r'_private\..*?\.0\.(.*)', n); return m[1] if m else n
def strip(t):  # text without comments and strings
    t = re.sub(r'"(?:\\.|[^"\\])*"', '""', t); t = re.sub(r'/-.*?-/', ' ', t, flags=re.S); return re.sub(r'--.*', ' ', t)

# ---- segments of a file
class Seg: pass
def parse(m):
    L = open(d.file[m]).read().split('\n'); rs = sorted({d.rng[i] for i in d.own[m] if d.rng[i][0]})
    i = 0
    while i < len(L):     # mutual blocks are one unit
        if L[i].startswith('mutual'):
            j = next(j for j in range(i+1, len(L)) if re.match(r'end\s*(--.*)?$', L[j])); rs.append((i+1, j+1)); i = j
        i += 1
    top = []
    for a, b in sorted(rs, key=lambda r: (r[0], -r[1])):
        if top and a <= top[-1][1]: top[-1][1] = max(b, top[-1][1])
        else: top.append([a, b])
    segs, n, pend = [], 1, []
    def gap(a, b):
        cur = None; com = False
        for k in range(a, b+1):
            l = L[k-1]
            if com: cur.lines.append(l); com = '-/' not in l; continue
            if not l.strip(): cur = None if cur is None or cur.kind != 'x' else cur; continue
            if l[0].isspace() and cur: cur.lines.append(l); continue
            q = CMD.match(l)
            if not q: raise SystemExit(f'{m}:{k}: unknown line {l!r}')
            cur = Seg(); cur.kind, cur.lines, cur.at = q[1], [l], k; segs.append(cur)
            if q[1] in ('/-!', '/-') and '-/' not in l: com = True
    for a, b in top:
        gap(n, a-1); s = Seg(); s.kind, s.lines, s.at, s.a, s.b = 'decl', L[a-1:b], a, a, b
        if NOTA.match(strip('\n'.join(s.lines)).strip()): s.kind = 'notation'
        while segs and segs[-1].kind != 'decl' and re.search(r'\bin\s*$', strip('\n'.join(segs[-1].lines))): s.lines = segs[-1].lines + s.lines; s.at = segs.pop().at
        segs.append(s); n = b+1
    gap(n, len(L)); return L, segs
F = {}
def file(m):
    if m not in F: F[m] = scopes(m, *parse(m))
    return F[m]
def scopes(m, L, segs):   # for each segment the open namespaces
    st = [['', [], '']]
    for s in segs:
        t = strip('\n'.join(s.lines)).strip()
        if s.kind == 'namespace': st.append([st[-1][0]+t.split()[1]+'.', list(st[-1][1]), 'ns'])
        elif s.kind in ('section', 'noncomputable section', 'public section'): st.append([st[-1][0], list(st[-1][1]), 'sec'])
        elif s.kind == 'end': st.pop()
        elif s.kind == 'open' : st[-1][1] += opened(t)
        s.ns, s.op = st[-1][0], list(st[-1][1])
        s.op += [o for l in s.lines if s.kind == 'decl' for q in re.findall(r'\bopen ([^\n]*?) in\b', l) for o in opened('open '+q)]
    return L, segs
def openparts(t):
    """[(namespace, 'all'|'only'|'hiding'|'renaming', names)]"""
    t = re.sub(r'^open\s+(scoped\s+)?', '', re.sub(r'\s+', ' ', t)).strip(); r = []
    if m := re.match(rf'({ID}) (hiding|renaming) (.*)$', t): return [(m[1], m[2], m[3])]
    for m in re.finditer(rf'({ID})(?:\s*\(([^)]*)\))?', t): r.append((m[1], 'only', m[2].split()) if m[2] is not None else (m[1], 'all', []))
    return r
def opened(t): return [(n, set(x) if k == 'only' else None) for n, k, x in openparts(t)]
def prefixes(ns):
    p = ns.rstrip('.').split('.') if ns else []; return ['.'.join(p[:k])+'.' for k in range(len(p), 0, -1)]+['']

# ---- units
unit, names = {}, collections.defaultdict(list)   # constant -> unit (module, first line); public name -> constants
for i in d.mod: names[pub(d.name[i])].append(i)
below = {}
def bel(m):
    if m not in below: below[m] = reach([m], lambda x: [y for y in d.imp[x] if y in d.repo])
    return below[m]
def unitof(i):
    if i in unit: return unit[i]
    m, u, n = d.mod[i], None, d.name[i]; a = d.rng[i][0]
    if a:
        for s in file(m)[1]:
            if s.kind == 'decl' and s.a <= a <= s.b: u = (m, s.a); break
            if s.kind == 'notation' and s.a <= a <= s.b: return None
    else:
        while '.' in n and u is None:      # made by the elaborator: goes with the declaration it is named after
            n = n.rsplit('.', 1)[0]
            for j in ([d.id[n]] if n in d.id else []): u = unitof(j)
    unit[i] = u; return u
inunit = collections.defaultdict(list)
def allunits(m):
    if m not in done:
        done.add(m)
        for i in d.own[m]:
            u = unitof(i)
            if u: inunit[u].append(i)
done = set()
def resolve(tok, s, m, hit):
    """library constants that the token can mean at segment s of module m; longest part first"""
    p = tok.split('.')
    for k in range(len(p), 0, -1):
        t = '.'.join(p[:k]); c = []
        for q in prefixes(s.ns): c.append(q+t)
        for o, only in s.op:
            if only is None or t.split('.')[0] in only: c += [q+o+'.'+t for q in prefixes(s.ns)]
        r = [i for n in c for i in names.get(n, ()) if d.mod[i] in bel(m) and (d.mod[i] == m or not d.name[i].startswith('_private'))]
        if r: return r
    return []
BND = re.compile(rf"(?:\bfun|\bintro|\brintro|∀|∃|\bλ|⋃|⋂|∑|∏|\bobtain|\bhave|\blet|\bset|\bat|\bwith|\brename_i|\bnext|\bcase)\s+([^:=,↦;⟩]*)")
def text(s, m):
    t = strip('\n'.join(s.lines)); r = []
    loc = set(re.findall(ID, ' '.join(re.findall(r'[({⦃\[]([^:(){}\[\]]*):', t)))) | {w for x in BND.findall(t) for w in re.findall(ID, x)}
    for tok in set(re.findall(rf'(?<![\w.\'])({ID})', t)):
        if tok.split('.')[0] in loc or tok.split('.')[0] in KW: continue
        if x := resolve(tok, s, m, None): r.append((tok, x))
    return r
KW = set('theorem lemma def fun by at with from have show let in if then else match do where only simp rw exact intro using this Type Prop Sort'.split())
def segof(u): return next(s for s in file(u[0])[1] if s.kind == 'decl' and s.a == u[1])

whole = [t.split()[1] for t in TARGET if t.startswith('file ')]
todo, kept, why, free = [], set(), collections.Counter(), set()
def add(i, w):
    u = unitof(i)
    if u is None:
        if i not in free: free.add(i); todo.append(('c', i))
    elif u not in kept: kept.add(u); why[w] += 1; todo.append(('u', u))
def byname(n):
    r = names.get(n) or sys.exit(f'no declaration {n}'); return r
for t in TARGET:
    if not t.startswith('file '): [add(i, 'target') for i in byname(t)]
for t in EXTRA: [add(i, 'extra') for i in byname(t)]
for m in whole:
    allunits(m)
    for s in file(m)[1]:
        if s.kind == 'decl': [add(i, 'whole file') for i in inunit[(m, s.a)]]
needs = collections.defaultdict(set)   # module -> modules
def pump(textual):
    while todo:
        k, u = todo.pop()
        if k == 'c':
            for j in d.use[u]: add(j, 'term')
            continue
        m = u[0]; allunits(m)
        for i in inunit[u]:
            for j in d.use[i]:
                if j in d.also: j2 = d.modof(m, j); needs[m].add(j2) if unitof(j) is None else None
                add(j, 'term')
                if unitof(j): needs[m].add(unitof(j)[0])
        # names in the text are looked at after the terms are closed
pump(True); seen, bytext = set(), []
def simprfl():
    for m in sorted({u[0] for u in kept}):
        allunits(m)
        for s in file(m)[1]:
            u = (m, getattr(s, 'a', 0)); t = strip('\n'.join(s.lines))
            if s.kind == 'decl' and u not in kept and re.search(r'@\[[^\]]*\bsimp\b', t) and re.search(r':=\s*(by\s+)?(Iff\.)?rfl\s*$', t):
                if all(unitof(j) in kept or j in free or unitof(j) == u for i in inunit[u] for j in d.use[i]): [add(i, 'simp') for i in inunit[u]]
while True:
    new = [u for u in kept if u not in seen]
    if not new and 'rule simp-rfl' in RULES: simprfl(); pump(True); new = [u for u in kept if u not in seen]
    if not new: break
    for u in sorted(new):
        seen.add(u); s = segof(u)
        for tok, r in text(s, u[0]):
            k = [i for i in r if unitof(i) in kept or i in free]
            for i in k:
                if unitof(i): needs[u[0]].add(unitof(i)[0])
            if not k:
                add(r[0], 'text'); bytext.append((u, tok, d.name[r[0]]))
                if unitof(r[0]): needs[u[0]].add(unitof(r[0])[0])
    pump(True)
mods = {u[0] for u in kept}
keptn = {pub(d.name[i]) for u in kept for i in inunit[u]}
def pre(ns):
    r = set()
    for n in ns:
        p = n.split('.')
        for k in range(1, len(p)): r.add('.'.join(p[:k]))
    return r
MLNS = pre(ML); lib = {pub(n) for n in d.id}
for m in mods: needs[m] &= mods; needs[m].discard(m)
for m in mods:
    for s in file(m)[1]:
        if s.kind == 'notation':
            for w in set(re.findall(rf'(?<![\w.\'])({ID})', strip('\n'.join(s.lines)))):
                needs[m] |= {unitof(i)[0] for i in resolve(w, s, m, None) if unitof(i) in kept and unitof(i)[0] != m}
clo = {m: reach([m], lambda x: needs[x]) for m in mods}
keptin = {m: {pub(d.name[i]) for u in kept if u[0] == m for i in inunit[u]} for m in mods}
nsin = {m: pre(keptin[m]) for m in mods}

# ---- authors
def authors():
    root = pathlib.Path(d.file[TOP]).parents[3]; first, notes = {}, collections.defaultdict(set)
    o = subprocess.run(['git','-C',str(root),'log','--diff-filter=A','--name-only','--format=@@%ad|%(trailers:key=Co-Authored-By,valueonly,separator=;)','--date=short','--','lean'], capture_output=True, text=True).stdout
    for l in o.splitlines():
        if l.startswith('@@'): c = l[2:].split('|', 1)
        elif l.endswith('.lean'): first[str(root/l)] = c
    for p in (root/'tracks').glob('*/notes/A-R*.md'):
        t = p.read_text(errors='ignore'); a = re.search(r'\*\*Producer:?\*\*:?\s*([^\n(]+)', t); q = re.search(r'\*\*Module:?\*\*:?([^\n]*)', t)
        if a and q:
            for x in re.findall(r'(\w+)(?:\.lean)?`', q[1]): notes[x].add(a[1].strip().rstrip('.'))
    pres, day = collections.defaultdict(list), lambda x: datetime.datetime.strptime(x, '%Y-%m-%d' if x[4] == '-' else '%d %B %Y')
    for p in sorted((root/'tracks').glob('*/notes/A-R*.md'), key=lambda p: int(re.sub(r'\D', '', p.stem) or 0)):   # notes with `date · author · …` below the title that present a file
        t = p.read_text(errors='ignore'); q = re.match(r'(\d{4}-\d\d-\d\d|\d{1,2} [A-Z][a-z]+ \d{4}) · ([^·\n(,]+)', (t.split('\n')+['']*3)[2])
        if q and not re.match(r'Filed|Antigravity|main|X\d', q[2]):
            for x in set(re.findall(r'\[(\w+)(?:\.lean)?\]\([^)]*\.lean\)|\*\*`(\w+)`', t)): pres[x[0] or x[1]].append((p.stem, day(q[1]), re.sub(r'^Opus 5.5.*', 'Claude Opus 5.5', q[2].strip())))
    def who(m):
        s = m.split('.')[-1]
        if d.repo[m] == 'lineages': return 'logic-lineages', 'Claude and GPT Sol, by the README of that repository'
        if d.repo[m] == 'alexander': return 'alexander-open-problems-results', 'AI systems at the direction of the repository owner, by its README'
        if d.repo[m] == 'papers': return 'logic-lineages-papers', 'no record of the author'
        if m in AUTH: return 'logic-unity', AUTH[m]
        c = first.get(d.file[m], ['?', '']); by = re.sub(r'\s*<.*?>', '', c[1])
        if notes[s]: return 'logic-unity', ' / '.join(sorted(notes[s]))+' (producer in our notes)'
        if s.startswith('Dot'): return 'logic-unity', 'Dot (by the name of the module)'+(f', filed by {by}' if by else '')
        if not by and c[0] != '?':     # the first note that presents the file, not more than a day from the commit that added it
            q = [x for x in pres[s] if abs((x[1]-day(c[0])).days) <= 1]
            if q: return 'logic-unity', f'{q[0][2]} (note {q[0][0]}, which presents the file)'
        return 'logic-unity', by+' (co-author line of the commit)' if by else f'no record of the author, added {c[0]}'
    return who
TOP = next(d.mod[byname(t)[0]] for t in TARGET if not t.startswith('file '))
who = authors()

# ---- outside imports
PK = [p for p in (pathlib.Path(d.file[TOP]).parents[2]/'.lake/packages').iterdir()]; im, mc, ex = {}, {}, {}
def mimp(m):
    if m not in im:
        im[m] = []
        for p in PK:
            f = p/(m.replace('.', '/')+'.lean')
            if f.exists():      # in a file with `module` only a public import is passed on
                t = re.sub(r'/-.*?-/', '', f.read_text(), flags=re.S); w = r'public (?:meta )?' if re.search(r'^module\b', t, re.M) else r'(?:public |meta |private )*'
                im[m] = re.findall(rf'^{w}import (?:all )?([\w.]+)', t, re.M); break
    return im[m]
def mcl(m):
    if m not in mc: mc[m] = reach([m], mimp)
    return mc[m]
def ext(m):
    if m not in ex: ex[m] = {x for y in bel(m) for x in d.imp[y] if x not in d.repo}
    return ex[m]

# ---- writing
log = []
def exists(n, m, here):   # is n a namespace at this place of the cut file
    return n in MLNS or n in here or any(n in nsin[x] for x in clo[m])
def known(n, m):          # does the name exist in the cut project below m
    return n in ML or any(n in keptin[x] for x in clo[m])
def openline(s, m, here):
    t = strip('\n'.join(s.lines)); r = []
    sc = 'scoped ' if re.match(r'open\s+scoped', t.strip()) else ''
    for n, k, x in openparts(t.strip()):
        full = [q+n for q in prefixes(s.ns)] + [q+o+'.'+n for o, _ in s.op for q in prefixes(s.ns)]
        ok = [f for f in full if exists(f, m, here)]
        if not ok: log.append(f'{m}:{s.at}: open {n} left out'); continue
        if k == 'only':
            y = [z for z in x if any(known(f+'.'+z, m) for f in ok)]
            if len(y) < len(x): log.append(f'{m}:{s.at}: open {n}: {len(x)-len(y)} names left out')
            if y: r.append(f"open {n} ({' '.join(y)})")
        elif k == 'hiding':
            y = [z for z in x.split() if any(known(f+'.'+z, m) for f in ok)]
            r.append(f'open {n}'+(f" hiding {' '.join(y)}" if y else ''))
        elif k == 'renaming': r.append(f'open {n} renaming {x}')
        else: r.append((f'open {sc}', n))
    res, cur = [], None    # plain names on one line
    for x in r:
        if isinstance(x, tuple):
            if cur is None: cur = [x[0]+x[1]]; res.append(cur)
            else: cur.append(x[1])
        else: res.append([x]); cur = None
    return [' '.join(x) for x in res]
def binders(t):
    r, dep, cur = [], 0, ''
    for c in t:
        if c in '({[⦃': dep += 1
        cur += c
        if c in ')}]⦄':
            dep -= 1
            if dep == 0: r.append(cur.strip()); cur = ''
    return r + ([cur.strip()] if cur.strip() else [])
def bnames(b):
    q = re.match(r'[({⦃\[]([^:]*):', b); return set(re.findall(ID, q[1])) if q else set()
outside = set()       # units that a target names or that another file uses
for t in TARGET:
    if not t.startswith('file '): outside |= {unitof(i) for i in byname(t)}
for u in kept:
    for i in inunit[u]: outside |= {unitof(j) for j in d.use[i] if unitof(j) in kept and unitof(j)[0] != u[0]}
def uname(u):
    x = [d.name[i] for i in inunit[u] if d.rng[i][0]]; x = [n for n in x if not n.startswith('_private')]
    return min(x, key=len) if x else None
def heading(m, segs):
    ns = max((s.ns for s in segs if s.kind == 'decl' and (m, s.a) in kept), key=lambda n: sum(s.ns == n for s in segs if s.kind == 'decl' and (m, s.a) in kept), default='')
    al = [s for s in segs if s.kind == 'decl']; k = [s for s in al if (m, s.a) in kept]
    x = [uname((m, s.a)) for s in k if (m, s.a) in outside]; x = [n[len(ns):] if ns and n.startswith(ns) else n for n in x if n]
    t = f"{len(k)} of the {len(al)} declarations of the library file are kept." + (f" Used by other files, or end theorems{f', in the namespace {ns[:-1]}' if ns else ''}:" if x else '')
    more = len(x)-20; o, line = [t], ''
    for w in [f'`{n}`'+(',' if j+1 < min(len(x), 20) else f' and {more} more.' if more > 0 else '.') for j, n in enumerate(x[:20])]:
        if len(line)+len(w) > 110: o.append(line.rstrip()); line = ''
        line += w+' '
    return f"/-! # {m.split('.')[-1]}\n\n" + '\n'.join(o+([line.rstrip()] if line else [])) + '\n-/'
def write(m):
    L, segs = file(m); here, res, stack, gone = set(nsin[m]), [], [], [set()]
    wh = m in whole; keep = lambda s: (m, s.a) in kept
    # nested blocks: [open line, content, close line]
    root = ['', [], '']; stack = [root]; head = None; nk = 0
    lossy, h = set(), None     # headings of parts from which something is cut
    for s in segs:
        if s.kind == '/-!': h = id(s)
        elif s.kind == 'decl' and not keep(s): lossy.add(h)
    for s in segs:
        t = '\n'.join(s.lines).rstrip(); top = stack[-1][1]
        if any(m == a and b == s.lines[0].strip() for a, b in DROP): continue
        if s.kind == 'import': continue
        if s.kind in ('namespace', 'section', 'noncomputable section', 'public section'):
            b = [t, [], '']; top.append(b); stack.append(b); gone.append(set(gone[-1])); continue
        if s.kind == 'end': stack.pop()[2] = t; gone.pop(); continue
        if s.kind == 'decl':
            if keep(s): top.append(('decl', t)); nk += s.b-s.a+1
            continue
        if s.kind == '/-!':
            if head is None: head = t; continue
            t = '\n'.join(l for l in re.sub(r'^/-!|-/\s*$', '', t).strip().split('\n') if re.match(r'\s*#', l))
            if t: top.append(('doc', '' if id(s) in lossy else f'/-! {t} -/'))
            continue
        if s.kind in ('/-', '--'):
            if wh: top.append(('c', t))
            continue
        if s.kind in ('example',) or s.kind.startswith('#'): 
            continue
        if s.kind == 'open' and re.match(r'open\s+private\b', t):     # private names of mathlib
            top.append(('c', t)); continue
        if s.kind == 'open':
            for l in openline(s, m, here): top.append(('c', l))
            continue
        if s.kind == 'variable':
            bs = binders(strip(t).strip()[8:]); y = []
            for b in bs:
                toks = set(re.findall(rf'(?<![\w.\'])({ID})', re.sub(r'\b(Type|Sort) \w+', r'\1', b))); bad = {w for w in toks if w.split('.')[0] in gone[-1]}
                for w in toks - bnames(b):
                    r_ = resolve(w, s, m, None)
                    if r_ and not any(unitof(i) in kept and unitof(i)[0] in clo[m] for i in r_) and not known(w, m): bad.add(w)
                if bad: gone[-1] |= bnames(b); log.append(f'{m}:{s.at}: variable {b[:60]} left out ({", ".join(sorted(bad))})')
                else: y.append(b); gone[-1] -= bnames(b)
            if len(y) == len(bs): top.append(('c', t))
            elif y: top.append(('c', 'variable '+' '.join(y)))
            continue
        if s.kind in ('include', 'omit'):
            y = [w for w in t.split()[1:] if w not in gone[-1]]
            if y: top.append(('c', s.kind+' '+' '.join(y)))
            continue
        if s.kind == 'notation':
            q = [(w, r_) for w in set(re.findall(rf'(?<![\w.\'])({ID})', strip(t))) if (r_ := resolve(w, s, m, None))]
            if all(any(unitof(i) in kept and unitof(i)[0] in clo[m] for i in r_) for _, r_ in q): top.append(('c', t))
            else: log.append(f'{m}:{s.at}: notation left out: {t[:80]}')
            continue
        if s.kind == 'attribute':
            a, n = re.match(r'(attribute\s*\[.*?\])\s*(.*)$', t, re.S).groups()
            y = [w for w in n.split() if not (r_ := resolve(w, s, m, None)) or any(unitof(i) in kept for i in r_)]
            if y: top.append(('c', a+' '+' '.join(y)))
            continue
        top.append(('c', t))
    def has(b): return any(has(x) if isinstance(x, list) else x[0] == 'decl' for x in b[1])
    def emit(b, ind):
        o, doc = [], None
        for k, x in enumerate(b[1]):
            if isinstance(x, list):
                if not has(x): continue
                if doc: o.append(doc); doc = None
                o.append(x[0]); o += emit(x, ind); o.append(x[2] or ' '.join(['end']+strip(x[0]).split()[1+('section' in x[0].split()[1:2]):]))     # a file may end without `end`
            elif x[0] == 'doc': doc = x[1]
            elif x[0] == 'decl':
                if doc: o.append(doc); doc = None
                o.append(x[1])
            else:
                if any(has(y) if isinstance(y, list) else y[0] == 'decl' for y in b[1][k+1:]): o.append(x[1])
        return o
    body = emit(root, 0); imp = needs[m]
    mn = sorted(x for x in imp if not any(x != y and x in clo[y] for y in imp))
    E = ext(m)     # the same outside modules as in the library, as far as the own imports do not bring them
    have = set().union(*(mcl(x) for y in mn for x in ext(y))) if mn else set()
    E = {x for x in E if x not in have}; E = sorted(x for x in E if not any(x != y and x in mcl(y) for y in E))
    repo, a = who(m); n = len(L)-(not L[-1])
    top = [f'-- Origin: {repo}, module {m}; {"whole file" if wh else f"{nk} of {n} lines, cut by cut.py"}.', f'-- Author: {a}.'] + [f'-- Remark: {y}' for x, y in REM if x == m]
    if not wh: head = heading(m, segs)
    imps = [f'import {x}' for x in E+mn]
    p = out/(m.replace('.', '/')+'.lean'); p.parent.mkdir(parents=True, exist_ok=True)
    if wh:             # the text of the library, unchanged below the head
        assert all(x in mods for x in d.imp[m] if x in d.repo), m
        p.write_text('\n'.join(top)+'\n'+'\n'.join(L)); return nk
    p.write_text('\n'.join(top+imps)+'\n\n'+(head+'\n\n' if head else '')+'\n\n'.join(body)+'\n')
    return nk
if (H/'files.txt').exists():     # files of an earlier run that are not made again are emptied out of the way
    old = set((H/'files.txt').read_text().split())
    for x in old - mods:
        p = out/(x.replace('.', '/')+'.lean')
        if p.exists(): p.unlink()
out.mkdir(parents=True, exist_ok=True); tot = sum(write(m) for m in sorted(mods))
(H/'files.txt').write_text('\n'.join(sorted(mods))+'\n')
new = [p for p in (H/'new').rglob('*') if p.is_file()] if (H/'new').exists() else []
for p in new: q = out/p.relative_to(H/'new'); q.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(p, q)
if (out/'README.md').exists():     # the table of authors
    c = {}
    for m in mods: r_, a = who(m); a = {'Claude and GPT Sol, by the README of that repository': 'Claude and GPT Sol (`logic-lineages`)', 'AI systems at the direction of the repository owner, by its README': 'AI systems, by the README of `alexander-open-problems-results`',
        'no record of the author': 'no record (`logic-lineages-papers`)'}.get(a, a.split(' (')[0]); a = 'no record of' if a.startswith('no record of') else a; c.setdefault(a, []).append(m)
    t = [f'| {"no record (`logic-unity`)" if a.startswith("no record of") and len(set(c)) > 12 else "no record" if a.startswith("no record of") else a} | {len(x)}{": `"+"`, `".join(y.split(".")[-1] for y in x)+"`" if len(x) < 3 else ""} |' for a, x in sorted(c.items(), key=lambda z: (z[0].startswith('no record'), -len(z[1]), z[0]))]
    if any(p.suffix == '.lean' for p in new): t.append(f'| Claude Opus 5.6, new files | {sum(p.suffix == ".lean" for p in new)} |')
    q = out/'README.md'; q.write_text(q.read_text().replace('@TABLE@', '\n'.join(t)).replace('@FILES@', str(len(mods)+sum(p.suffix == '.lean' for p in new))).replace('@LINES@', f'{round(sum(sum(1 for _ in open(p)) for p in out.rglob("*.lean") if ".lake" not in p.parts), -3):,}'))
(H/'cut.log').write_text('\n'.join([f'by text: {u[0]}:{u[1]}: {t} = {n}' for u, t, n in bytext]+log)+'\n')
print(len(mods), 'files', tot, 'lines of declarations,', sum(sum(1 for _ in open(out/(m.replace('.', '/')+'.lean'))) for m in mods), 'lines in all; units', len(kept), dict(why), '; notes', len(log))
