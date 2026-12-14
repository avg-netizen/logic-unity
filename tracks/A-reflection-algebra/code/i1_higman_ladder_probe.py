"""Ladder diagnosis for the Higman/Kruskal termination test (I1-HIGMAN-TERMINATION-draft).

For every single raw call P -> Q met in bounded raw trees (depth <= 8, length <= 40) from
the census starts (k <= 3) and the long tapes, count which candidates of
i1_higman_termination.py embed P in Q.  For M calls also record whether the copied
interval [a, b] of the last row t = (s, l) (a = s[-l-2], b = s[-l-1]-1) contains a row with
t's exact shape (length, step, base entries): a "ladder".

    python3 i1_higman_ladder_probe.py [CAND,CAND,...]
"""
import collections
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blp as B  # noqa: E402
import i1_higman_termination as H  # noqa: E402

names = (sys.argv[1].split(",") if len(sys.argv) > 1 else
         ["X.mark", "X5.mark", "K.crit.mark", "K.hi.mark", "K.up2.mark",
          "T.copy.eq", "XT.mark"])
cnt, ladder, ex = collections.Counter(), collections.Counter(), {}
tot = 0
for name, p in H.starts(3):
    stack, seen = [(p, 0)], set()
    while stack:
        q, d = stack.pop()
        if q in seen or d > 8 or B.length(q) > 40:
            continue
        seen.add(q)
        for op, r in H.calls(q):
            stack.append((r, d + 1))
            lad = None
            if op == "M":
                tot += 1
                t, l = q[0][-1], q[1][-1]
                a, b = t[-l - 2], t[-l - 1] - 1
                lab = H.lab_eq(t, l, 0)
                lad = any(H.lab_eq(q[0][i - 1], q[1][i - 1], i) == lab
                          for i in range(max(a, 3), b + 1))
            for c in names:
                if H.CANDS[c](q, r):
                    cnt[(c, op)] += 1
                    if lad is not None:
                        ladder[(c, lad)] += 1
                    ex.setdefault((c, op), (name, q, r))
print("M calls tested", tot)
for k, v in sorted(cnt.items()):
    print("hits", k, v)
for k, v in sorted(ladder.items()):
    print("M hits with ladder =", k, v)
for k, (n, q, r) in ex.items():
    print(k, n.split(":")[0])
    print("  P", B.show((q[0][2:], q[1][2:])))
    print("  Q", B.show((r[0][2:], r[1][2:])))
