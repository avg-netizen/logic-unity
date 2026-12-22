"""Replay the local proofs without a network connection or a project checkout.
Run in a Mathlib environment using 'lake env python3 -B /path/to/verify.py'.
Use --arith-only to skip Lean, or --density for the optional C++ audit.
"""
import argparse
from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
MODULES="Frontier Barrier Reroute Chain Uniform Depth Tables Combined Reduce Rank Stage".split()
EXAMPLES=[0,1,50505,151513,237027025208049083895]


def run(cmd,wd,env=None):
    r=subprocess.run(cmd,cwd=wd,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,text=True)
    if r.returncode:
        print(r.stdout)
        r.check_returncode()
    return r.stdout


def check_lean(tmp):
    from reduce import reduce_index
    env=os.environ.copy()
    env['LEAN_PATH']=str(tmp)+os.pathsep+os.pathsep.join(
        str(Path(s).resolve()) for s in env.get('LEAN_PATH','').split(os.pathsep) if s)
    # Resolve the toolchain from the invoking Mathlib directory even when
    # using a fresh temporary directory for all proof files.
    lean=shutil.which('lean')
    if not lean:
        raise SystemExit("Lean is required for the proof replay")
    version=run([lean,'--version'],Path.cwd()).strip()
    print(version)
    for m in MODULES:
        src=HERE/(m+'.lean')
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src.read_text())
        shutil.copy2(src,tmp)
    (tmp/'Audit.lean').write_text(
        'import Chain\nimport Barrier\nimport Stage\nopen Row314\n'+
        '\n'.join('#print axioms '+s for s in
        ['keep','normalize','Link.sound','hard','outside68','combined','at_rank',
         'reduction','Refinement.active_iff','Refinement.displaced','Promotion.remaining_iff','Promotion.frontier'])+'\n'+
        '\n'.join(f'#eval Row314.reduce {n}' for n in EXAMPLES)+'\n')
    for m in MODULES+['Audit']:
        cmd=[lean,'--root='+str(tmp),'-o',str(tmp/(m+'.olean')),str(tmp/(m+'.lean'))]
        ans=run(cmd,Path.cwd(),env)
        assert not any(x in ans for x in ['sorryAx','warning:','error:','failed'])
        for report in re.findall(r'depends on axioms: \[([^\]]*)\]',ans):
            assert set(report.split(', '))<={'propext','Classical.choice','Quot.sound'}
        if m=='Audit':
            actual=[s for s in ans.splitlines() if s.startswith('[')]
            assert actual==[str(reduce_index(n)) for n in EXAMPLES]
        print('Checked',m)
        if ans.strip():
            print(ans.strip())


def density(tmp):
    from reduce import ROWS, quick
    for f in ['quick.cpp','links.tsv']:
        shutil.copy2(HERE/f,tmp)
    run(['c++','-O2','-std=c++17','quick.cpp','-o','quick'],tmp)
    result=run([str(tmp/'quick')],tmp)
    print(result.strip())
    assert '3703742 / 16777216' in result and 'isolated indices 0' in result
    vals=[tuple(map(int,r.split())) for r in (tmp/'quick_intersections.tmp').read_text().splitlines()]
    assert len(ROWS)==len(vals) and sum(i for i,j in vals)==1
    assert vals[0]==(1,32)
    D=2**68
    r=237027025208049083895
    assert not quick(r)
    from math import gcd
    for a,b,*_ in ROWS:
        assert (r-a)%gcd(D,b)
    p=Fraction(3703742,2**24)
    q=sum(Fraction(1,b)*(1-Fraction(i,j)) for (a,b,*_),(i,j) in zip(ROWS,vals))
    total=p+q+Fraction(1,D)
    assert Fraction(22076924,10**8)<total<Fraction(22076925,10**8)
    print('Direct, table, and depth-68 union density',total)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--arith-only',action='store_true')
    parser.add_argument('--lean-only',action='store_true')
    parser.add_argument('--density',action='store_true')
    args=parser.parse_args()
    assert not (args.arith_only and args.lean_only)
    print('Python',sys.version.split()[0])
    with tempfile.TemporaryDirectory(prefix="row314-") as work:
        tmp=Path(work)
        if not args.arith_only:
            check_lean(tmp)
        if not args.lean_only:
            for name in ['optimum','line','centre','replay']:
                print('Replaying',name)
                print(run([sys.executable,'-B',str(HERE/(name+'.py'))],tmp).strip())
        if args.density:
            density(tmp)
    print('All selected checks passed')
