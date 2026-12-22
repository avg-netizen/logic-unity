# Generator for RoadCrossRootWalkCompile.lean: copies of the declarations of Codex's Mixed compiler
# that depend on `lessTrial` or `pick`, with `lessTrial -> lessC`, `less_yes -> lessC_yes`,
# `less_no -> lessC_no`, `pick -> pickR`, and the copied names suffixed with R.
# The output is checked by Lean; this script only saves typing.  Sources are read, never written.
import re, sys
SRC = '/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
plan = [

 ('IncAll', ['all_named', 'tryA', 'bodyA', 'tryA_sound']),
]
plan_old = [
 ('Remainder', ['debit', 'Amount.debit_stop', 'Amount.debit_step']),
 ('Loop', ['spendStep', 'spend', 'spend_bound']),
 ('Feedback', ['spend_total', 'spend_fixed']),
 ('Pass', ['passStep', 'pass', 'pass_bound']),
 ('Thresholds', ['axis_pass', 'scan_pass']),
 ('WindowSpend', ['afterScan', 'free_spend', 'exact_spend']),
 ('Reader', ['runScan', 'run_scan']),
 ('Origin', ['runMove', 'run_move']),
 ('Select', ['earlier', 'earlier_exact', 'chooseBase', 'choose_spec']),
 ('Amounts', ['Recorded.letter', 'Written.more']),
 ('Record', ['record', 'record_hits']),
 ('AllMixed', ['smallTrial', 'mutual:writeExpr', 'write_spec_aux', 'write_spec']),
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
 (word('all_named'), 'all_namedR'), (word('tryA_sound'), 'tryA_soundR'), (word('tryA'), 'tryAR'), (word('bodyA'), 'bodyAR'),
 (r'\bWritten\.small\b', 'smallWR'), (word('writeSmall_spec'), 'writeSmall_specR'), (word('writeSmall'), 'writeSmallR'),
 (word('nameHead_hits'), 'nameHead_hitsR'), (word('nameHead'), 'nameHeadR'), (word('snoc_named'), 'snoc_namedR'),
 (word('tryS_sound'), 'tryS_soundR'), (word('tryS'), 'trySR'), (word('bodyS'), 'bodySR'),
 (word('Address'), 'CutAddr'), (word('accepts'), 'acceptsC'), (word('denotes'), 'denotesC'),
 (word('lessTrial'), 'lessC'), (word('less_yes'), 'lessC_yes'), (word('less_no'), 'lessC_no'),
 (r'\bAmount\.debit_stop\b', 'debit_stopR'), (r'\bAmount\.debit_step\b', 'debit_stepR'),
 (r'\b(\w+)\.debit_stop\b', r'debit_stopR \1'), (r'\b(\w+)\.debit_step\b', r'debit_stepR \1'),
 (r'\(p\.letter k\)', '(letterR p k)'), (r'\bRecorded\.letter\b', 'letterR'), (r'\bWritten\.more\b', 'moreR'),
 (word('pick_total'), 'pickR_total'), (word('pick_sound'), 'pickR_sound'), (word('pick_mono'), 'pickR_mono'),
 (word('pick'), 'pickR'),
]
for w in ['debit', 'spendStep', 'spend', 'spend_bound', 'spend_total', 'spend_fixed', 'passStep', 'pass', 'pass_bound',
          'axis_pass', 'scan_pass', 'afterScan', 'free_spend', 'exact_spend', 'runScan', 'run_scan', 'runMove',
          'run_move', 'earlier', 'earlier_exact', 'chooseBase', 'choose_spec', 'record', 'record_hits',
          'smallTrial', 'writeExpr', 'writeSum', 'write_spec_aux', 'write_spec']:
    subs.append((word(w), w + 'R'))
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
open('generated_all.lean', 'w').write('\n'.join(out))
print('declarations copied:', sum(len(n) for _, n in plan))
