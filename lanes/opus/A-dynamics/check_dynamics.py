"""OpusA2 / A-dynamics: execute Qi's E and M on the literal rows of the translated
single-arc patterns and the gadget family, against the term-level predictions proved in
lean/LogicUnity/Lanes/OpusA2/ArcDynamics.lean.  Read-only use of the track's code."""
import itertools, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tracks/A-reflection-algebra/code"))
import blp as B
import level4 as L4
import bridge_arc as BA

def P(seq):
    return L4.to_blp(seq)

def unit_rep(es, n):
    """n copies of the unit C(3,4) with markers es, as rows (repUnit n nil (markersOf es))."""
    # rows from the Lean encoding: pat5 (place (repUnit n nil M)); generate via level5_terms
    import level5_terms as LT5
    m = BA.NIL
    for e in es:
        m = ("tr", m, BA.leaves(e))
    t = BA.NIL
    for _ in range(n):
        t = ("unit", t, m)
    return P(LT5.pattern_of(("child", BA.NIL, ("child", BA.NIL, t))))

def gunit_rep(n, es, k):
    import level5_terms as LT5
    t = BA.NIL
    for _ in range(n):
        t = ("trc", t, BA.NIL)
    for e in es:
        t = ("tr", t, BA.leaves(e))
    u = BA.NIL
    for _ in range(k):
        u = ("unit", u, t)
    return LT5.pattern_of(("child", BA.NIL, ("child", BA.NIL, u)))

res = {"arc E (es++[e+1] -> es++[e]^(2^m))": [0, []],
       "arcSucc E (-> 2^m units)": [0, []],
       "arc M (es++[0] no limit row -> es with limit row)": [0, []],
       "gadget E (n, es++[e+1])": [0, []],
       "gadget M (n, es++[0] -> n, es with limit row)": [0, []],
       "gadgetSucc E": [0, []]}
def rec(k, ok, inst):
    res[k][0] += 1
    if not ok: res[k][1].append(inst)

for L in range(0, 4):
    for es in itertools.product(range(0, 3), repeat=L):
        es = list(es)
        for e in range(0, 3):
            for m in range(0, 3):
                p = P(BA.rows(es + [e + 1], False))
                q = P(BA.rows(es + [e] * 2 ** m, False))
                rec("arc E (es++[e+1] -> es++[e]^(2^m))", B.case(p) == "limit" and B.E(p, m) == q, (es, e, m))
                for n in range(0, 3):
                    p = P(BA.gadget_rows(n, es + [e + 1], False))
                    q = P(BA.gadget_rows(n, es + [e] * 2 ** m, False))
                    rec("gadget E (n, es++[e+1])", B.case(p) == "limit" and B.E(p, m) == q, (n, es, e, m))
        for m in range(0, 3):
            p = P(BA.rows(es, True))
            rec("arcSucc E (-> 2^m units)", B.case(p) == "limit" and B.E(p, m) == unit_rep(es, 2 ** m), (es, m))
            for n in range(0, 3):
                p = P(BA.gadget_rows(n, es, True))
                q = P(gunit_rep(n, es, 2 ** m))
                rec("gadgetSucc E", B.case(p) == "limit" and B.E(p, m) == q, (n, es, m))
        p = P(BA.rows(es + [0], False))
        rec("arc M (es++[0] no limit row -> es with limit row)",
            B.case(p) == "M" and B.M(p) == P(BA.rows(es, True)), es)
        for n in range(0, 3):
            p = P(BA.gadget_rows(n, es + [0], False))
            rec("gadget M (n, es++[0] -> n, es with limit row)", B.case(p) == "M" and B.M(p) == P(BA.gadget_rows(n, es, True)), (n, es))
print(json.dumps({k: {"instances": v[0], "failures": v[1][:10]} for k, v in res.items()}, indent=1))
print("case of arc es++[0] no limit row:", B.case(P(BA.rows([1, 0], False))), " with:", B.case(P(BA.rows([1, 0], True))))

# pending marker unfolding: M of n+1 pending markers (no limit row, no ordinary markers)
# is n pending markers then one ordinary marker with one leaf child.
cnt, bad = 0, []
for n in range(0, 5):
    p = P(BA.gadget_rows(n + 1, [], False))
    ok = B.case(p) == "M" and B.M(p) == P(BA.gadget_rows(n, [1], False))
    cnt += 1
    if not ok: bad.append(n)
print("gadget pending M (n+1, [] -> n, [1]):", cnt, "instances, failures", bad)
# the e = 0 composite: M(E(m)(Phi(es ++ [1]))) = Phi(es ++ [0]^(2^m - 1)) when that shape is not finite
cnt, bad = 0, []
for L in range(1, 4):
    for es in [[]] + [list(t) for t in itertools.product(range(3, 0, -1), repeat=L)]:
        es = list(es)
        if es != sorted(es, reverse=True) or (es and min(es) < 1) or (L > 1 and es == []):
            continue
        for m in range(0, 3):
            shp = es + [1]
            e_, lim, _ = BA.translate(shp)
            p = P(BA.rows(e_, lim))
            q = B.E(p, m)
            r = B.M(q)
            tgt = es + [0] * (2 ** m - 1)
            if not es:
                tgt = [0] * (2 ** m + 1)   # finite shapes: a*k has level k-1
            e2, lim2, _ = BA.translate(tgt)
            cnt += 1
            if r != P(BA.rows(e2, lim2)):
                bad.append((es, m))
print("e=0 composite M.E(m).Phi(es++[1]) = Phi(es++[0]^(2^m-1)):", cnt, "instances, failures", bad)
