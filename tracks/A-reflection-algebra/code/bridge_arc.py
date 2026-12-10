"""A-R36.  The translation of single-arc additive patterns of resemblance into rows.

Reflection side: a single-arc pattern is 0 < a < e_1 < ... < e_r <= top, the e_j additively
indecomposable, top a sum of them and of a, one arc a <=_1 top.  Its shape is the list of
exponents of top (a -> 0, e_j -> j), non-increasing; tau = sum of omega^e.

Application side: `rows(es, limit_row)` -- the base, N(0), N(3), C(3,4), then for every
exponent e one transfer row T(3,4,5) with e leaf children, then (optionally) a leaf limit
row N(5).  The translation of a shape:

    finite shape (k zeros, k >= 2)     es = k - 2 zeros, with the limit row    level k - 1
    last exponent 0, not finite        es = shape,       with the limit row    level tau
    last exponent > 0                  es = shape,       no limit row          level tau

Lean (lean/LogicUnity/TrackA/BridgeArc.lean) proves from the literal rows that the rank is
phi(level, 0) for every list of exponents.  This module checks, on examples, that the rows
described here are the rows of the Lean terms (`pattern_of` of level4_terms), that the
executed valuation agrees, and that the oracle's ordinals of the single-arc patterns
(results/poral_single_arc.json) are theta(Omega * level) for the same level.
"""
import json
import os

import blp as B
import level4 as L4
import level4_terms as LT4
import veb2 as v

NIL = ("nil",)


def rows(es, limit_row):
    seq = [("N", 0), ("N", 3), ("C", 3, 4)]
    for e in es:
        seq.append(("T", 3, 4, 5))
        marker = len(seq) + 2
        seq += [("N", marker)] * e
    if limit_row:
        seq.append(("N", 5))
    return tuple(seq)


def leaves(n):
    t = NIL
    for _ in range(n):
        t = ("child", t, NIL)
    return t


def term(es, limit_row):
    m = NIL
    for e in es:
        m = ("tr", m, leaves(e))
    lam = ("child", m, NIL) if limit_row else m
    return LT4.place(("unit", NIL, lam))


def translate(shape):
    """shape: non-increasing exponents of the top node.  Returns (es, limit_row, level)
    with level a list of exponents (the ordinal -1 + tau)."""
    shape = list(shape)
    assert shape == sorted(shape, reverse=True) and len(shape) >= 1 and shape != [0]
    if all(e == 0 for e in shape):
        return shape[2:], True, shape[1:]
    return shape, shape[-1] == 0, shape


def level_notation(level):
    """The ordinal sum of omega^e as a veb2 notation."""
    x = v.nat(0)
    for e in level:
        x = v.add(x, v.omega_pow(v.nat(e)))
    return x


def display(level):
    """theta(Omega * level) in the oracle's display."""
    parts, i = [], 0
    while i < len(level):
        j = i
        while j < len(level) and level[j] == level[i]:
            j += 1
        base = "Ω₁" if level[i] == 0 else f"ϑ₁({level[i]})"
        parts.append(base if j - i == 1 else f"{base}·{j - i}")
        i = j
    return "ϑ(" + " + ".join(parts) + ")"


# ---- the two-arc family above the Gamma_0 gadget (A-R36 section 5) -----------------------
def gadget_rows(m, es, limit_row=True):
    """m bare pending markers (T(3,4,5) with its pending copy K(3,4,5,i)), then ordinary
    markers with the exponents es, then a limit row."""
    seq = [("N", 0), ("N", 3), ("C", 3, 4)]
    for _ in range(m):
        seq.append(("T", 3, 4, 5))
        seq.append(("K", 3, 4, 5, len(seq) + 2))
    for e in es:
        seq.append(("T", 3, 4, 5))
        marker = len(seq) + 2
        seq += [("N", marker)] * e
    if limit_row:
        seq.append(("N", 5))
    return tuple(seq)


def gadget_term(m, es, limit_row=True):
    import level5_terms as LT5
    t = NIL
    for _ in range(m):
        t = ("trc", t, NIL)
    for e in es:
        t = ("tr", t, leaves(e))
    lam = ("child", t, NIL) if limit_row else t
    return ("child", NIL, ("child", NIL, ("unit", NIL, lam)))


def gadget_translate(m, j):
    """top = b*m + a*j above the gadget c = b + a (m >= 1; j >= 1 if m = 1).
    Returns (pending markers, ordinary bare markers); the level is 1 + ordinary."""
    assert m >= 1 and (m > 1 or j >= 1)
    return m, (j - 1 if m == 1 else j)


def gadget_display(m, extra):
    """theta(Omega^2 * m + Omega * extra) in the oracle's display."""
    parts = ["ϑ₁(Ω₁)" if m == 1 else f"ϑ₁(Ω₁)·{m}"]
    if extra:
        parts.append("Ω₁" if extra == 1 else f"Ω₁·{extra}")
    return "ϑ(" + " + ".join(parts) + ")"


def gadget_facts():
    import level5_terms as LT5
    here = os.path.dirname(os.path.abspath(__file__))
    d = json.load(open(os.path.join(here, "..", "results", "poral_gadget.json")))
    table, bad = [], []
    for r in d["rows"]:
        m, extra = gadget_translate(r["m"], r["j"])
        rows_ = gadget_rows(m, [0] * extra)
        ok = (r.get("verified") and r["value"] == gadget_display(m, extra)
              and LT5.pattern_of(gadget_term(m, [0] * extra)) == rows_
              and B.is_blp(L4.to_blp(rows_)))
        table.append({"top": f"b*{r['m']} + a*{r['j']}", "oracle": r.get("value"), "nodes": r.get("nodes"),
                      "pending markers": m, "ordinary markers": extra, "rows": len(rows_) + 2,
                      "rank (Lean)": f"veblenWith (scale {m}) {1 + extra} 0"})
        if not ok:
            bad.append([r["m"], r["j"]])
    return {"patterns": len(table), "mismatches": bad, "table": table}


def facts(max_len=4, max_exp=3):
    """Shapes with at most max_len exponents <= max_exp."""
    import itertools
    shapes = [list(s) for n in range(1, max_len + 1)
              for s in itertools.combinations_with_replacement(range(max_exp, -1, -1), n)
              if list(s) != [0]]
    out = {"shapes": len(shapes), "rows are the rows of the Lean term": 0, "rows are a pattern": 0,
           "executed valuation is phi(level, 0)": 0, "failures": []}
    for sh in shapes:
        es, lim, level = translate(sh)
        r = rows(es, lim)
        ok1 = LT4.pattern_of(term(es, lim)) == r
        ok2 = B.is_blp(L4.to_blp(r))
        val = L4.V4(r)
        ok3 = val != "?" and v.cmp(val, v.phi(level_notation(level), v.nat(0))) == 0
        out["rows are the rows of the Lean term"] += ok1
        out["rows are a pattern"] += ok2
        out["executed valuation is phi(level, 0)"] += ok3
        if not (ok1 and ok2 and ok3):
            out["failures"].append([sh, ok1, ok2, ok3])
    return out


def oracle_facts():
    here = os.path.dirname(os.path.abspath(__file__))
    d = json.load(open(os.path.join(here, "..", "results", "poral_single_arc.json")))
    table, bad = [], []
    for s in d["shapes realized (exponents of the top; least pattern)"]:
        sh = [int(x) for x in s["shape"].split(",")]
        es, lim, level = translate(sh)
        r = rows(es, lim)
        same = display(level) == s["value"]
        val = L4.V4(r)
        table.append({"shape": sh, "nodes": s["nodes"], "reflection pattern": s["pattern"],
                      "oracle": s["value"], "rows": len(r) + 2, "markers": es, "limit row": lim,
                      "rank": v.show(val) if val != "?" else "?"})
        if not same or val == "?" or v.cmp(val, v.phi(level_notation(level), v.nat(0))) != 0:
            bad.append(sh)
    return {"oracle patterns compared": d["equal to the prediction"], "oracle differences": d["different"],
            "shapes": len(table), "mismatches": bad, "table": table}


if __name__ == "__main__":
    res = {"what": "single-arc patterns of resemblance against rows (A-R36)",
           "application side": facts(), "both sides": oracle_facts(),
           "gadget family": gadget_facts()}
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "..", "results", "bridge_arc.json"), "w") as fh:
        json.dump(res, fh, indent=1, ensure_ascii=False)
    print(json.dumps({k: (w if k == "application side" or not isinstance(w, dict) else {a: b for a, b in w.items() if a != "table"})
                      for k, w in res.items()}, indent=1, ensure_ascii=False))
    for row in res["both sides"]["table"][:16]:
        print(row)
