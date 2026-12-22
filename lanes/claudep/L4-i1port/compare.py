#!/usr/bin/env python3
"""Compare the source-level estimate (../L2-cones/nscone2.py, NOT Lean-checked)
with the exact constant cone in cone_unity_output.txt (Lean-checked)."""
import pathlib
import subprocess

HERE = pathlib.Path(__file__).parent
PA, TC, RC = 'RawPointerAccessible.', 'RawTransientClosure.', 'RawRelativeClosure.'
ALL7 = [PA + 'pointer_words_accessible', PA + 'general_i1_iff_noRecurringM',
        TC + 'general_i1_iff_transientClosure', TC + 'failure_has_transient_frontier',
        RC + 'relative_ranked', RC + 'ranked_of_under', RC + 'frontier_under']


def est(roots, *extra):
    cmd = ['python3', str(HERE.parent / 'L2-cones' / 'nscone2.py'),
           '--tops=LogicUnity.CrossRepo.RawRelativeClosure', '--roots=' + ','.join(roots)]
    r = subprocess.run(cmd + list(extra), capture_output=True, text=True)
    lines = r.stdout.split('\n')
    mods = set(l.split()[1] for l in lines if l.startswith(' U '))
    head = [l for l in lines if l.startswith('UNITY_MODULES')][0]
    return mods, head, r.stdout


def short(ms):
    return sorted(m[len('LogicUnity.'):] for m in ms)


src, head, full = est(ALL7, '--generic=none')
(HERE / 'nscone_all7_output.txt').write_text(full)
print('ALL7 generic=none:', head)
print('ALL7 default     :', est(ALL7)[1])
out = (HERE / 'cone_unity_output.txt').read_text().split('\n')
exact = set(l.split()[2] for l in out if l.startswith('ALL7 U '))
print('exact', len(exact))
print('source-only (false positives):', short(src - exact))
print('exact-only (missed by source estimate):', short(exact - src))
s1, h1, _ = est(ALL7[:1], '--generic=none')
print('PWA', h1, short(s1))
six = [r for r in ALL7 if not r.endswith('noRecurringM')]
s6, h6, _ = est(six, '--generic=none')
print('SIX', h6)
