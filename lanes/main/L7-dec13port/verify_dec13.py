#!/usr/bin/env python3
"""Check the port in `lean/Proofs/Dec12/I1/` against Unity's sources,
independently of the generator's bookkeeping. This is
`../../claudep/L6-boport/verify_bo.py` extended to the December 13 port
(more named theorems; imports may also name Lineages' own modules).

1. For each ported file: the header names the Unity source and its SHA-256
   and lists the "Source lines" kept. The SHA-256 of the source as it is on
   disk now is compared with the header. The listed lines are read from the
   source and compared with the port's body (blank lines ignored on both
   sides). `open` lines are compared as lists of namespaces: the port's list
   must be a sub-list of the source's, or the line absent.
2. For each named theorem: the declaration (doc comment through the last
   indented line) is cut out of the Unity source and out of the port and the
   two strings are compared.
3. The ported files are scanned, outside comments, for `sorry`,
   `native_decide`, `admit`, `implemented_by`, `extern`, and for `axiom` or
   `unsafe` declarations.
4. The import lines of every ported file are checked to name Mathlib, a
   file of the port, or an existing module of Lineages (`Proofs.*`,
   `OriginalProblems*`) only.
"""
import hashlib
import os
import re
import sys

UNITY = '/home/other/storage/projects/palace2/projects/logic-unity'
PORT = '/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/Proofs/Dec12/I1'

NAMED = [
    ('ParamBO', 'bo_ranked'),
    ('RawCaseFaithful', 'copyable_of_kind'),
    ('RawCaseFaithful', 'del_only_transient'),
    ('RawCaseFaithful', 'case_eq_kind'),
    ('RawPointerAccessible', 'pointer_words_accessible'),
    ('RawPointerAccessible', 'general_i1_iff_noRecurringM'),
    ('RawTransientClosure', 'general_i1_iff_transientClosure'),
    ('RawTransientClosure', 'failure_has_transient_frontier'),
    ('RawRelativeClosure', 'relative_ranked'),
    ('RawRelativeClosure', 'ranked_of_under'),
    ('RawRelativeClosure', 'frontier_under'),
    ('DepthHierarchy', 'good_depth'),
    ('TransfiniteContexts', 'longMinimum_one_depths'),
    ('TransfiniteContexts', 'self_power_iff'),
    ('DeepItemsRank', 'rank_append'),
    ('DeepItemsPair', 'four_moves'),
    ('DeepCalibration', 'lit_E'),
    ('DeepSecondValue', 'twoCopies_exact'),
    ('DeepSecondValue', 'depth_svo_lt_gain_two'),
    ('DeepPairs', 'tape_rank'),
    ('DeepPairs', 'v_least'),
    ('DeepPairs', 'long_literal'),
    ('DeepPairsExact', 'part_rank'),
    ('DeepPairsExact', 'long_lt_gain_two'),
    ('BOGainMultiplication', 'bo_has_compact_rank'),
    ('BOCalibrationEndpoint', 'literal_below_compact_limit'),
    ('RawI1NativeCoverage', 'native_closure_ranked'),
    ('RawSeatedRoots', 'seated_ranked'),
]
SHOW = ('part_rank', 'long_lt_gain_two', 'longMinimum_one_depths')


def cut(lines, name):
    """Lines of `theorem name`, with the doc comment directly above it."""
    idx = [i for i, l in enumerate(lines) if re.match(rf'theorem {re.escape(name)}\b', l)]
    assert len(idx) == 1, (name, idx)
    a = idx[0]
    j = a - 1
    if j >= 0 and lines[j].rstrip().endswith('-/'):
        while not lines[j].startswith('/--'):
            j -= 1
        a = j
    b = idx[0] + 1
    while b < len(lines) and (lines[b].startswith((' ', '\t'))):
        b += 1
    return lines[a:b]


def main():
    bad = 0
    files = sorted(f for f in os.listdir(PORT) if f.endswith('.lean'))
    names = {f[:-5] for f in files}
    total_lines = 0
    open_edits = 0
    gens = {}
    rels = {}
    for f in files:
        text = open(os.path.join(PORT, f), encoding='utf-8').read()
        m = re.search(r'/- Ported from logic-unity `([^`]+)`(.*?)-/\n', text, re.S)
        assert m, f
        rel, hdr = m.group(1), m.group(2)
        rels[f[:-5]] = rel
        g = re.search(r'Generated\s+by\s+logic-unity\s+`([^`]+)`', hdr)
        gens[g.group(1)] = gens.get(g.group(1), 0) + 1
        body = text[m.end():].split('\n')
        raw = open(os.path.join(UNITY, rel), 'rb').read()
        sha = re.search(r'SHA-256\s+([0-9a-f]{64})', hdr).group(1)
        if hashlib.sha256(raw).hexdigest() != sha:
            bad += 1
            print(f'SHA {f}: the Unity source changed since the file was generated')
        src = raw.decode('utf-8').split('\n')
        rm = re.search(r'Source\s+lines\s+(.*?)\s+are\s+kept', hdr, re.S)
        want = []
        for part in rm.group(1).replace('\n', ' ').split(','):
            part = part.strip()
            a, _, b = part.partition('-')
            for k in range(int(a), int(b or a) + 1):
                want.append(src[k - 1])
        want = [l for l in want if l.strip()]
        got = [l for l in body if l.strip()]
        # an `open` line whose namespaces were all removed is absent from the port
        i = j = 0
        diffs = []
        while i < len(want) or j < len(got):
            w = want[i] if i < len(want) else None
            g = got[j] if j < len(got) else None
            if w == g:
                i += 1
                j += 1
                continue
            if w is not None and w.startswith('open '):
                # names, without the brackets of `open NS (a b c)`
                wi = re.findall(r'[^\s()]+', w)[1:]
                gi = re.findall(r'[^\s()]+', g)[1:] if g is not None else []
                if g is not None and g.startswith('open ') and \
                        ('(' in w) == ('(' in g) and \
                        all(x in wi for x in gi) and \
                        [x for x in wi if x in gi] == gi:
                    if '(' in w and wi[0] != gi[0]:
                        diffs.append((w, g))
                        break
                    open_edits += 1 if wi != gi else 0
                    i += 1
                    j += 1
                    continue
                i += 1          # whole open line dropped
                open_edits += 1
                continue
            diffs.append((w, g))
            break
        total_lines += len(got)
        if diffs:
            bad += 1
            print(f'DIFF {f}: source {diffs[0][0]!r} / port {diffs[0][1]!r}')
        # comments are removed before the word scan (the English word "admit" occurs
        # in two doc comments); block comments in these files are not nested
        code = re.sub(r'/-.*?-/', ' ', text[m.end():], flags=re.S)
        code = re.sub(r'--.*', ' ', code)
        for word in ('sorry', 'native_decide', 'admit', 'implemented_by', 'extern'):
            if re.search(rf'\b{word}\b', code):
                bad += 1
                print(f'FOUND {word} in {f}')
        for l in body:
            if re.match(r'\s*(private |protected |noncomputable )*(axiom|unsafe)\b', l):
                bad += 1
                print(f'FOUND {l.strip()[:60]!r} in {f}')
        for imp in re.findall(r'^import (\S+)', text[:m.start()], re.M):
            if imp.startswith('Proofs.Dec12.I1.'):
                if imp.split('.')[-1] not in names:
                    bad += 1
                    print(f'IMPORT {f}: {imp} is not a file of the port')
            elif imp.startswith('Proofs.') or imp.startswith('OriginalProblems'):
                if not os.path.exists(os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(PORT))),
                                                   imp.replace('.', '/') + '.lean')):
                    bad += 1
                    print(f'IMPORT {f}: {imp} is not a module of Lineages')
            elif not imp.startswith('Mathlib'):
                bad += 1
                print(f'IMPORT {f}: {imp} is neither Mathlib, Lineages nor the port')
    print(f'{len(files)} ported files, {total_lines} non-blank body lines compared with the Unity '
          f'sources: {"all identical (open lines: sub-lists); source SHA-256 as in every header" if not bad else f"{bad} problems"}')
    print(f'    {open_edits} `open` lines differ from the source (shortened or dropped)')
    for g, k in sorted(gens.items()):
        print(f'    {k} files generated by {g}')
    for mod, name in NAMED:
        s = cut(open(os.path.join(UNITY, rels[mod]), encoding='utf-8').read().split('\n'), name)
        p = cut(open(os.path.join(PORT, mod + '.lean'), encoding='utf-8').read().split('\n'), name)
        same = s == p
        bad += 0 if same else 1
        print(f'{"IDENTICAL" if same else "DIFFERENT"} {mod}.{name} ({len(s)} lines)')
        if name in SHOW:
            print('    ' + '\n    '.join(p))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
