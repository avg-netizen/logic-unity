#!/usr/bin/env python3
"""Namespace-aware source-level cone estimate (NOT Lean-checked).

L2-cones variant of ../L-iv6port/nscone.py: the same resolver, with the top
modules and the roots taken from the command line, and with the Unity
modules already ported to Lineages reported separately.

  nscone2.py --tops=M1,M2 --roots=r1,r2 [--module] [--generic=all] [-v]

Indexes declarations of the Unity import closure of the top modules and of
the Lineages package, resolves identifiers of each reached declaration
against the current namespace and `open` list, and follows Unity
declarations. Identifiers reached only through dot-notation on a local term
(`x.foo`) are "generic": they are reported with their Unity candidates and
followed only when no Lineages declaration with that last component exists,
unless --generic=all.

Mode `decl` (default) follows declarations (estimate of the constant cone).
Mode `module` follows every declaration of every reached module (estimate
of what a verbatim module copy needs in order to compile).
"""
import re, sys, pathlib

UNITY = pathlib.Path('/home/other/storage/projects/palace2/projects/logic-unity/lean')
LIN = pathlib.Path('/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean')
def arg(k):
    return [a.split('=', 1)[1] for a in sys.argv if a.startswith('--' + k + '=')][0].split(',')
TOPS = arg('tops')
ROOTS = ['LogicUnity.CrossRepo.' + r for r in arg('roots')]
ALREADY = {'LogicUnity.CrossRepo.CapClosure', 'LogicUnity.CrossRepo.CapCeiling',
           'LogicUnity.CrossRepo.CrossingPlacement'}
mode = 'module' if '--module' in sys.argv else 'decl'
generic_all = '--generic=all' in sys.argv
verbose = '-v' in sys.argv

def upath(m): return UNITY / (m.replace('.', '/') + '.lean')

imports = {}
stack = list(TOPS)
while stack:
    m = stack.pop()
    if m in imports: continue
    imports[m] = re.findall(r'^import\s+(\S+)', upath(m).read_text(), re.M)
    stack += [i for i in imports[m] if i.startswith('LogicUnity')]
closure = {}
def clo(m):
    if m not in closure:
        s = {m}
        for i in imports[m]:
            if i.startswith('LogicUnity'): s |= clo(i)
        closure[m] = s
    return closure[m]
for m in imports: clo(m)

MOD = r'(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*'
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*' + MOD +
                  r'(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom)\b\s*([^\s:({\[⦃]+)?')
ID = r"[A-Za-z_α-ωΑ-Ω₀-₉][A-Za-z0-9_'!?α-ωΑ-Ω₀-₉]*"
IDENT = re.compile(r"(?<![A-Za-z0-9_'.])" + ID + r"(?:\." + ID + r")*")
DOTID = re.compile(r"[)\]⟩}]\.(" + ID + r")")

class D:
    __slots__ = ('mod', 'full', 'kind', 'ns', 'opens', 'text', 'unity', 'priv')

decls = []
byfull = {}
bylast = {}

def strip_comments(t):
    t = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), t, flags=re.S)
    t = re.sub(r'--.*', '', t)
    return t

def parse(mod, p, unity):
    txt = strip_comments(p.read_text(errors='replace'))
    ns = []      # stack of (kind, name-parts)
    opens = []
    cur = None
    anon = 0
    for ln in txt.split('\n'):
        s = ln.strip()
        mt = re.match(r'^namespace\s+(\S+)', s)
        if mt and ln[:1] not in ' \t':
            ns.append(('ns', mt.group(1).split('.'))); cur = None; continue
        mt = re.match(r'^(?:noncomputable\s+)?section\b\s*(\S*)', s)
        if mt and ln[:1] not in ' \t':
            ns.append(('sec', [])); cur = None; continue
        mt = re.match(r'^end\b\s*(\S*)\s*$', s)
        if mt and ln[:1] not in ' \t':
            if ns: ns.pop()
            cur = None; continue
        mt = re.match(r'^open\s+(.*)$', s)
        if mt and ln[:1] not in ' \t':
            body = mt.group(1)
            body = re.sub(r'\bin\b.*$', '', body)
            body = re.sub(r'\b(scoped|hiding|renaming)\b', ' ', body)
            body = re.sub(r'\(.*?\)', ' ', body)
            for o in body.split():
                if re.match(r'^[A-Za-z_]', o): opens.append(o)
            if cur is None: continue
        mt = DECL.match(ln) if ln[:1] not in ' \t' or re.match(r'^\s*(?:@\[|private|protected|noncomputable|theorem|lemma|def|abbrev|instance|structure|inductive|class)', ln) and (len(ln) - len(ln.lstrip()) <= 2) else None
        if mt:
            name = mt.group(2) or ''
            if mt.group(1) == 'instance' and (not name or not re.match(r'^[A-Za-z_]', name)):
                anon += 1; name = f'_inst_{anon}'
            if not re.match(r'^[A-Za-z_α-ω]', name):
                anon += 1; name = f'_anon_{anon}'
            nsparts = [x for k, parts in ns for x in parts]
            if name.startswith('_root_.'):
                full = name[len('_root_.'):]
            else:
                full = '.'.join(nsparts + [name])
            d = D(); d.mod = mod; d.full = full; d.kind = mt.group(1)
            d.ns = nsparts; d.opens = list(opens); d.text = [ln]; d.unity = unity
            d.priv = bool(re.match(r'^\s*(?:@\[[^\]]*\]\s*)*private\b', ln))
            decls.append(d); cur = d
        elif cur is not None:
            if re.match(r'^(#|set_option|attribute|universe|variable|macro|syntax|notation|omit|include)\b', s) and ln[:1] not in ' \t':
                cur = None
            else:
                cur.text.append(ln)

for m in imports: parse(m, upath(m), True)
for root in ('Proofs', 'OriginalProblems'):
    base = LIN / root
    if base.exists():
        for p in base.rglob('*.lean'):
            rel = p.relative_to(LIN).with_suffix('')
            mod = '.'.join(rel.parts)
            # ported copies of Unity modules redeclare Unity names; skip them
            if mod.startswith(('Proofs.Dec12.IV6', 'Proofs.Dec12.II6')): continue
            parse(mod, p, False)
for extra in ('OriginalProblems.lean', 'Proofs.lean'):
    p = LIN / extra
    if p.exists(): parse(extra[:-5], p, False)

for i, d in enumerate(decls):
    d.text = '\n'.join(d.text)
    byfull.setdefault(d.full, []).append(i)
    bylast.setdefault(d.full.split('.')[-1], []).append(i)

def resolve(tok, d):
    """Return list of decl indices the token may denote (whole-name)."""
    parts = tok.split('.')
    out = []
    for k in range(len(parts), 0, -1):
        head = '.'.join(parts[:k])
        cands = []
        for j in range(len(d.ns), -1, -1):
            cands.append('.'.join(d.ns[:j] + [head]))
        for o in d.opens:
            cands.append(o + '.' + head)
            for j in range(len(d.ns), 0, -1):
                cands.append('.'.join(d.ns[:j] + [o, head]))
        hit = []
        for c in cands:
            if c in byfull:
                hit += [j for j in byfull[c] if (not decls[j].priv or decls[j].mod == d.mod)
                        and (not decls[j].unity or not d.unity or decls[j].mod in closure[d.mod])]
            if hit: break
        if hit:
            out = hit
            break
    return out

reached = set()
generic_report = {}
unresolved_generic = {}

def refs(i):
    d = decls[i]
    res = set()
    toks = set(IDENT.findall(d.text))
    for tok in toks:
        r = resolve(tok, d)
        for j in r:
            if j != i: res.add(j)
        parts = tok.split('.')
        if len(parts) > 1:
            for c in parts[1:]:
                gen(c, d, res, tok)
    for c in set(DOTID.findall(d.text)):
        gen(c, d, res, ')' + '.' + c)
    return res

def gen(c, d, res, tok):
    cands = [j for j in bylast.get(c, ()) if len(decls[j].full.split('.')) >= 2]
    ucands = [j for j in cands if decls[j].unity and decls[j].mod in closure.get(d.mod, set(imports))]
    lcands = [j for j in cands if not decls[j].unity]
    if not ucands: return
    key = c
    generic_report.setdefault(key, set()).update(decls[j].full + ' @' + decls[j].mod for j in ucands)
    if '--generic=none' in sys.argv:
        # report every generic candidate, follow none (for checking false
        # positives such as a structure field `cp.down` matching `Tag.down`)
        unresolved_generic.setdefault(key, set()).add(d.full)
    elif generic_all or not lcands:
        res.update(ucands)
    else:
        unresolved_generic.setdefault(key, set()).add(d.full)

work = []
for r in ROOTS:
    assert r in byfull, r
    work += byfull[r]
mods_reached = set()
edges = {}
ledges = {}
while work:
    i = work.pop()
    if i in reached: continue
    reached.add(i)
    d = decls[i]
    if not d.unity: continue
    if mode == 'module' and d.mod not in mods_reached:
        mods_reached.add(d.mod)
        work += [j for j, e in enumerate(decls) if e.mod == d.mod]
    for j in refs(i):
        if decls[j].unity and decls[j].mod != d.mod:
            edges.setdefault(d.mod, set()).add(decls[j].mod)
        if not decls[j].unity:
            ledges.setdefault(d.mod, set()).add(decls[j].mod)
        if j not in reached: work.append(j)

umods, lmods = {}, {}
for i in reached:
    d = decls[i]
    (umods if d.unity else lmods).setdefault(d.mod, []).append(d.full)
new = sorted(m for m in umods if m not in ALREADY)
print(f'mode={mode} generic_all={generic_all} import_closure={len(imports)}')
print('UNITY_MODULES', len(umods), 'NEW_BEYOND_PORTED', len(new),
      'NEW_LINES', sum(len(upath(m).read_text().split('\n')) for m in new))
for m in sorted(umods):
    n = len(upath(m).read_text().split('\n'))
    print(' U' if m not in ALREADY else ' A', m, len(umods[m]), f'{n}L',
          '<-', ','.join(sorted(x.split('.')[-1] for x in edges.get(m, ()))))
    if verbose:
        for x in sorted(umods[m]): print('      ', x)
if '--deps' in sys.argv:
    # Lineages modules each reached Unity module refers to directly, and
    # the import lines of the Unity source (to write the ported imports)
    for m in sorted(umods):
        print(' D', m)
        print('     src imports:', ' '.join(imports[m]))
        print('     lineages   :', ' '.join(sorted(ledges.get(m, ()))))
print('LINEAGES_MODULES', len(lmods))
if '--lin' in sys.argv:
    for m in sorted(lmods): print(' P', m, len(lmods[m]))
print('GENERIC dot-names with Unity candidates but also Lineages candidates (not followed):')
for k in sorted(unresolved_generic):
    print('  .', k, '->', sorted(generic_report[k])[:6], 'used in', sorted(unresolved_generic[k])[:3])
