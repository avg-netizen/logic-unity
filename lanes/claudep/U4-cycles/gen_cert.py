"""Find one derivation S ->+ E that applies all eleven rules, and print it as Lean.

Usage: python3 gen_cert.py '<fffttt>' '<fffffttt>' cert71 s71 e263

Method: value-pruned forward BFS from S (as pump4_search.confirm), restriction to the
strings from which E is reachable, then BFS over (string, set of rules used so far).
The path is replayed with applyAt semantics before it is written.
"""
import os
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import succ_pos, replay, RULE_NAMES, DYNAMIC  # noqa: E402
from rewriting import value  # noqa: E402

SYM = {"<": ".lmark", ">": ".rmark", "f": ".f", "t": ".t", "0": ".d0", "1": ".d1", "2": ".d2"}


def lean_word(w):
    return "[" + ", ".join(SYM[ch] for ch in w) + "]"


def main():
    s, e, name, sname, ename = sys.argv[1:6]
    vs, ve = value(s), value(e)
    allowed = {vs}
    x = vs
    while x != ve:
        x = x >> 1 if not x & 1 else (3 * x + 1) >> 1
        allowed.add(x)
    val = {s: vs}
    frontier = [s]
    while frontier:
        nxt = []
        for w in frontier:
            for i, _k, v in succ_pos(w):
                if v in val:
                    continue
                if i in DYNAMIC:
                    if val[w] == ve:
                        continue
                    vv = val[w] >> 1 if not val[w] & 1 else (3 * val[w] + 1) >> 1
                else:
                    vv = val[w]
                if vv in allowed:
                    val[v] = vv
                    nxt.append(v)
        frontier = nxt
    assert e in val, "no derivation"
    pred = {}
    for w in val:
        for i, k, v in succ_pos(w):
            if v in val:
                pred.setdefault(v, []).append(w)
    good = {e}
    stack = [e]
    while stack:
        v = stack.pop()
        for w in pred.get(v, ()):
            if w not in good:
                good.add(w)
                stack.append(w)
    full = (1 << 11) - 1
    start = (s, 0)
    parent = {start: None}
    dq = deque([start])
    goal = None
    while dq and goal is None:
        w, mask = dq.popleft()
        for i, k, v in succ_pos(w):
            if v not in good:
                continue
            st = (v, mask | (1 << i))
            if st in parent:
                continue
            parent[st] = ((w, mask), i, k)
            if st == (e, full):
                goal = st
                break
            dq.append(st)
    assert goal is not None, "no single path through all rules"
    path = []
    st = goal
    while parent[st] is not None:
        prev, i, k = parent[st]
        path.append((i, k))
        st = prev
    path.reverse()
    assert replay(path, s) == e
    assert {i for i, _ in path} == set(range(11))
    pos = {}
    for i, k in path:
        pos.setdefault(i, k)
    out = []
    out.append(f"/-- `{s.replace('<', '◁').replace('>', '▷')}` (value {vs}). -/")
    out.append(f"def {sname} : List Sym := {lean_word(s)}")
    out.append(f"/-- `{e.replace('<', '◁').replace('>', '▷')}` (value {ve}). -/")
    out.append(f"def {ename} : List Sym := {lean_word(e)}")
    out.append("")
    out.append(f"/-- A derivation `{sname} →⁺ {ename}` of {len(path)} steps that applies all eleven rules")
    out.append("(found by `lanes/claudep/U4-cycles/gen_cert.py`). -/")
    out.append(f"def {name} : List (Rule × ℕ) :=")
    out.append("  [")
    items = [f"(.{RULE_NAMES[i]}, {k})" for i, k in path]
    for j in range(0, len(items), 8):
        out.append("   " + ", ".join(items[j:j + 8]) + ("," if j + 8 < len(items) else ""))
    out.append("  ]")
    out.append("")
    out.append(f"def {name}Pos : Rule → ℕ")
    for i in range(11):
        out.append(f"  | .{RULE_NAMES[i]} => {pos[i]}")
    out.append("")
    out.append("set_option maxRecDepth 100000 in")
    out.append(f"theorem {name}_runs : runDerivation {name} {sname} = some {ename} := by decide")
    out.append("set_option maxRecDepth 100000 in")
    out.append(f"theorem {name}_mem (r : Rule) : (r, {name}Pos r) ∈ {name} := by cases r <;> decide")
    text = "\n".join(out) + "\n"
    with open(os.path.join(HERE, name + "_lean.txt"), "w") as fh:
        fh.write(text)
    print(f"{s} -> {e}: values {vs} -> {ve}; strings on a derivation {len(good)}; "
          f"all-rules path of {len(path)} steps; wrote {name}_lean.txt ({len(text)} bytes)")


if __name__ == "__main__":
    main()
