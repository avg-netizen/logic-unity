"""Independent re-check of the Gemini memo of 2026-12-13
(_Inbox/gemini/logic-unity/2026-12-13-i1-literature-and-smallclosure-check.md).

Uses Qi's operations from blp.py for every raw step (the memo re-implemented
the Lean copy formulas instead) and the floor lane's Python model of the
grammar (lanes/astra/I1-floor/check.py: `choices`) for Book membership.
Neither is the memo's script.  Bounded computation.

    python3 i1_gemini_check_2026_12_13.py [MAXLEN]
"""
import sys, collections
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'lanes/astra/I1-floor'))
from blp import ZERO, case, M, copied, length, delete
from check import choices, extensions, append

def state(p):
    """Live links, levels, aims after reading p (the lane's rule)."""
    links, levels, aims = set(), {(0, 1, 2)}, set()
    for k, r in enumerate(p[0][2:], 3):
        if len(r) == 4:
            if r[:2] not in links: continue
            levels.add(r[:3])
        elif len(r) == 6:
            j = r[3]
            levels = {t for t in levels if t[2] < j}
            links = {t for t in links if t[1] < j}
            aims = {i for i in aims if i <= j}
            links.add((j, k))
        aims.add(k)
    return links, levels, aims

def kind_of(p, s):
    links, _, _ = state(p)
    if len(s) == 4: return 'entry' if s[:2] in links else 'pair'
    return {5: 'root', 6: 'node'}[len(s)]

def is_book(p):
    for h in range(2, length(p)):
        q = (p[0][:h], p[1][:h])
        if (p[0][h], p[1][h]) not in set(choices(q, None)): return False
    return True

def in_G(p):
    for h in range(2, length(p)):
        q = (p[0][:h], p[1][:h])
        if (p[0][h], p[1][h]) not in set(extensions(q, None)): return False
    return True

def depths(p):
    d = {(0, 1, 2): 0}
    rows = p[0]
    for r in rows[2:]:
        if len(r) == 4:
            x, y, k = r[:3]
            if 1 <= y <= len(rows) and len(rows[y - 1]) == 6 and rows[y - 1][3:5] == (x, y):
                d[(x, y, k)] = d.get(rows[y - 1][:3], -1) + 1
    return d

def max_live_depth(p):
    _, levels, _ = state(p); d = depths(p)
    return max(d.get(t, -1) for t in levels)

def main():
    maxlen = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    books = {2: [ZERO]}
    for L in range(2, maxlen):
        books[L + 1] = [append(p, s, l) for p in books[L] for s, l in choices(p, None)]
    print('Book counts by length:', {L: len(v) for L, v in books.items()}, 'total', sum(len(v) for v in books.values()))
    st = collections.defaultdict(collections.Counter); wit = {}
    for L in books:
        for p in books[L]:
            d0 = max_live_depth(p)
            for s, l in choices(p, None):
                kd = kind_of(p, s); x = append(p, s, l); c = case(x)
                st[kd]['case ' + c] += 1
                if c != 'M': continue
                q = M(x)
                if kd != 'pair':
                    st[kd]['child is a Book' if is_book(q) else 'child NOT a Book'] += 1
                    d1 = max_live_depth(q)
                else:
                    st[kd]['child in G (frame and cap)' if in_G(q) and len(q[0][-1]) == 7 else 'child NOT frame+cap'] += 1
                    c2 = case(q); st[kd]['cap pattern case ' + c2] += 1
                    if c2 != 'M':
                        wit.setdefault('cap not M', (x, q, c2)); continue
                    q2 = M(q)
                    st[kd]['cap child is a Book' if is_book(q2) else 'cap child NOT a Book'] += 1
                    d1 = max_live_depth(q2)
                st[kd]['depth ' + ('dec' if d1 < d0 else 'eq' if d1 == d0 else 'inc')] += 1
    for kd in ('entry', 'root', 'node', 'pair'):
        print(kd, dict(sorted(st[kd].items())))
    for k, (x, q, c2) in wit.items():
        print(k, ':', ' '.join('%s/%d' % (list(s), l) for s, l in zip(*x)))
        print('   child:', ' '.join('%s/%d' % (list(s), l) for s, l in zip(q[0][-3:], q[1][-3:])), '| case', c2,
              '| copied is None:', copied(q) is None, '| next raw step = delete:', delete(q) == (q[0][:-1], q[1][:-1]))

if __name__ == '__main__':
    main()
