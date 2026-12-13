#!/usr/bin/env python3
"""Check the generated port against Unity's sources, independently of the
generator's own bookkeeping.

1. For each ported file: read the header's "Source lines ..." list, take those
   lines from the Unity source, and compare with the port's body (blank lines
   ignored on both sides).  `open` lines are compared as sets of namespaces:
   the port's list must be a sub-list of the source's.
2. For each of the seven theorems: cut the declaration (doc comment through
   the last line before the next blank line at column 0) out of the Unity
   source and out of the port and compare the two strings.
3. Scan the ported files for `sorry`, `native_decide`, `axiom`, `admit`,
   `unsafe`, `implemented_by`, `extern`.
"""
import os
import re
import sys

UNITY = '/home/other/storage/projects/palace2/projects/logic-unity'
PORT = '/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/Proofs/Dec12/I1'

SEVEN = [
    ('RawPointerAccessible', 'pointer_words_accessible'),
    ('RawPointerAccessible', 'general_i1_iff_noRecurringM'),
    ('RawTransientClosure', 'general_i1_iff_transientClosure'),
    ('RawTransientClosure', 'failure_has_transient_frontier'),
    ('RawRelativeClosure', 'relative_ranked'),
    ('RawRelativeClosure', 'ranked_of_under'),
    ('RawRelativeClosure', 'frontier_under'),
]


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
    total_lines = 0
    for f in files:
        text = open(os.path.join(PORT, f), encoding='utf-8').read()
        m = re.search(r'/- Ported from logic-unity `([^`]+)`(.*?)-/\n', text, re.S)
        assert m, f
        rel, hdr = m.group(1), m.group(2)
        body = text[m.end():].split('\n')
        src = open(os.path.join(UNITY, rel), encoding='utf-8').read().split('\n')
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
                wi = w.split()[1:]
                if g is not None and g.startswith('open ') and \
                        all(x in wi for x in g.split()[1:]) and \
                        [x for x in wi if x in g.split()[1:]] == g.split()[1:]:
                    i += 1
                    j += 1
                    continue
                i += 1          # whole open line dropped
                continue
            diffs.append((w, g))
            break
        total_lines += len(got)
        if diffs:
            bad += 1
            print(f'DIFF {f}: source {diffs[0][0]!r} / port {diffs[0][1]!r}')
        for word in ('sorry', 'native_decide', 'admit', 'implemented_by', 'extern'):
            if re.search(rf'\b{word}\b', text[m.end():]):
                bad += 1
                print(f'FOUND {word} in {f}')
        for l in body:
            if re.match(r'\s*(private |protected |noncomputable )*(axiom|unsafe)\b', l):
                bad += 1
                print(f'FOUND {l.strip()[:60]!r} in {f}')
    print(f'{len(files)} ported files, {total_lines} non-blank body lines compared with the Unity '
          f'sources: {"all identical (open lines: sub-lists)" if not bad else f"{bad} problems"}')
    for mod, name in SEVEN:
        s = cut(open(os.path.join(UNITY, 'lean/LogicUnity/CrossRepo', mod + '.lean'),
                     encoding='utf-8').read().split('\n'), name)
        p = cut(open(os.path.join(PORT, mod + '.lean'), encoding='utf-8').read().split('\n'), name)
        same = s == p
        bad += 0 if same else 1
        print(f'{"IDENTICAL" if same else "DIFFERENT"} {mod}.{name} ({len(s)} lines)')
        if name in ('pointer_words_accessible', 'frontier_under'):
            print('    ' + '\n    '.join(p))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
