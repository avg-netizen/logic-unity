"""Puts tape-tool/scratch/tests.log into the table of tape-tool/README.md; the last column is kept, '-' for new cases."""
import re
T='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/tape-tool/'
s=open(T+'README.md').read(); log=open(T+'scratch/tests.log').read().split('\n')
old=dict(re.findall(r'^\| (\S+) \| pass \|.*\| (\S+) \|$',s,re.M))
rows=[]
for l in log[1:]:
    m=re.match(r'^(\S+)\s+(pass|FAIL)\s+([\d.]+)\s*(.*)$',l)
    if not m: continue
    n,r,w,q=m.groups(); lim='limit was reached' in q; q=q.replace('(a limit was reached)','').strip()
    q=' '.join(x for x in (q,'(limit reached)' if lim else '') if x) or '-'
    rows.append(f'| {n} | {r} | {w} | {q} | {old.get(n,"-")} |')
tot=re.search(r'^(\d+) cases, (\d+) failed, (\d+) s$','\n'.join(log),re.M)
a=s.index('| base | pass'); b=s.index('\n\n',a)
s=s[:a]+'\n'.join(rows)+s[b:]
s=re.sub(r'\d+ cases, \d+ failed, \d+ s\.',tot.group(0)+'.',s); s=re.sub(r'(## Test run of 23 December 2026, )\d+ cases',r'\g<1>'+tot.group(1)+' cases',s)
open(T+'README.md','w').write(s); print(tot.group(0),len(rows))
