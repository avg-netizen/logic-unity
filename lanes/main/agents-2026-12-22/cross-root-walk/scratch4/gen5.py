# Generator for RoadCrossRootWalkCompile.lean: copies of the declarations of Codex's Mixed compiler
# that depend on `lessTrial` or `pick`, with `lessTrial -> lessC`, `less_yes -> lessC_yes`,
# `less_no -> lessC_no`, `pick -> pickR`, and the copied names suffixed with R.
# The output is checked by Lean; this script only saves typing.  Sources are read, never written.
import re, sys
SRC = '/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
plan = [
 ('Amounts', ['Recorded.letter', 'Written.more']),
 ('AllMixed', ['smallTrial', 'mutual:writeExpr', 'write_spec_aux', 'write_spec']),
 ('IncSum', ['Written.small', 'writeSmall', 'writeSmall_spec']),
 ('IncAll', ['all_named', 'tryA', 'tryA_sound']),
]
START = re.compile(r'^(private )?(noncomputable )?(def|theorem|structure|inductive|abbrev|mutual|instance)\b')
STOP = re.compile(r'^(end |/-|#print|open |variable |namespace |section|@\[)')
def blocks(lines):
    out = []; cur = None; depth = 0
    for ln in lines:
        if cur is not None and depth > 0:
            cur.append(ln)
            if ln.startswith('end') and ln.strip() == 'end': depth = 0; out.append(cur); cur = None
            continue
        if START.match(ln):
            if cur: out.append(cur)
            cur = [ln]
            if ln.startswith('mutual'): depth = 1
        elif STOP.match(ln):
            if cur: out.append(cur)
            cur = None
        elif cur is not None:
            cur.append(ln)
    if cur: out.append(cur)
    return out
def name_of(b):
    if b[0].startswith('mutual'):
        m = re.search(r'def (\S+)', b[1]); return 'mutual:' + m.group(1)
    m = re.match(r'^(?:private )?(?:noncomputable )?(?:def|theorem|structure|inductive|abbrev|instance) (\S+)', b[0])
    return m.group(1)
word = lambda w: r'(?<![\.\w])' + re.escape(w) + r'(?![\w])'
subs = [
 (r'\(p\.letter k\)', '(letterQ p k)'), (r'\bRecorded\.letter\b', 'letterQ'), (r'\bWritten\.more\b', 'moreQ'),
 (r'\bWritten\.small\b', 'smallWQ'),
 (word('pick_total'), 'pickQ_total'), (word('pick_sound'), 'pickQ_sound'), (word('pick_mono'), 'pickQ_mono'),
 (word('pick'), 'pickQ'),
 (word('record_hits'), 'record_hitsR'), (word('record'), 'recordR'),
 (word('Address'), 'CutAddr'), (word('accepts'), 'acceptsC'), (word('denotes'), 'denotesC'),
]
for w in ['smallTrial', 'writeExpr', 'writeSum', 'write_spec_aux', 'write_spec', 'writeSmall_spec', 'writeSmall',
          'nameHead_hits', 'nameHead', 'all_named', 'tryA_sound', 'tryA']:
    subs.append((word(w), w + 'Q'))
out = []
for mod, names in plan:
    lines = open(SRC + 'RoadCrossRoot' + mod + '.lean').read().split('\n')
    hdr = [l for l in lines if l.startswith('open ') or l.startswith('variable ')]
    hdr = [l.replace('open Trial', 'open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial') for l in hdr]
    bs = {name_of(b): b for b in blocks(lines)}
    out.append('section From' + mod); out.append('')
    out += hdr; out.append('')
    for n in names:
        if n not in bs: print('MISSING', mod, n, file=sys.stderr); continue
        txt = '\n'.join(bs[n]).rstrip()
        for pat, rep in subs: txt = re.sub(pat, rep, txt)
        out.append(txt); out.append('')
    out.append('end From' + mod); out.append('')
open('generated_q.lean', 'w').write('\n'.join(out))
print('declarations copied:', sum(len(n) for _, n in plan))
