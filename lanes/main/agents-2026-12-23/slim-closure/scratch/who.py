"""Who wrote the modules: producer line of the note that names the module, else the co-author line of the commit that added the file. who.py <out dir> <file with module names>"""
import subprocess, collections, re, pathlib, sys
R = pathlib.Path(__file__).resolve().parents[5]
info = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(sys.argv[1]+'/mods.tsv')}
out = subprocess.run(['git','-C',str(R),'log','--diff-filter=A','--name-only','--format=@@%ad|%s|%(trailers:key=Co-Authored-By,valueonly,separator=;)','--date=short','--','lean'], capture_output=True, text=True).stdout
first = {}
for l in out.splitlines():
    if l.startswith('@@'): c = l[2:].rsplit('|', 1); c = [c[0].split('|', 1)[0], c[0].split('|', 1)[1], c[1]]
    elif l.endswith('.lean'): first[l] = c
notes = collections.defaultdict(set)
for p in (R/'tracks').glob('*/notes/A-R*.md'):
    t = p.read_text(errors='ignore'); m = re.search(r'\*\*Producer:?\*\*:?\s*([^\n(]+)', t); q = re.search(r'\*\*Module:?\*\*:?([^\n]*)', t)
    if m and q:
        for x in re.findall(r'(\w+)(?:\.lean)?`', q[1]): notes[x].add(m[1].strip().rstrip('.'))
cnt, un = collections.Counter(), []
for m in open(sys.argv[2]).read().split():
    n, rep, k, f = info[m]; s = m.split('.')[-1]
    if rep != 'unity': cnt[(rep, '')] += 1; continue
    c = first.get(f[len(str(R))+1:], ['?', '?', ''])
    if notes[s]: w = 'note: '+' / '.join(sorted(notes[s]))
    elif c[2]: w = 'commit: '+re.sub(r'\s*<.*?>', '', c[2])
    else: w = 'no record'; un.append((s, c[0], c[1][:70]))
    pre = next((p for p in ('Road','Rn','Wilken','Dot','Gemini','Walls','Lineages') if s.startswith(p)), 'other')
    cnt[(w, pre)] += 1
for k, v in sorted(cnt.items(), key=lambda x: (x[0][0], -x[1])): print(v, *k)
print(len(un), 'without a record, e.g.'); [print('  ', *u) for u in un[::max(1, len(un)//18)]]
