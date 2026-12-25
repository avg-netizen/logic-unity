"""Independent stress test of A-R994's unexercised rule:
req-leaf whose captured frame has a request-form owner (X = req c').

Also tests:
1. Nonempty sibling list `i` inside a unit under a copy head / req (`n >= 2` nonzero base).
2. Nested units under copy heads / reqs, exposing `req c i nil` where frame c's owner
   is a copy head (request-form) or another req (request-form).
3. Both M-moves and E(·,1), E(·,2) limit rules against `blp.py`.
"""
import sys
from pathlib import Path

CODE_DIR = Path("/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code")
sys.path.insert(0, str(CODE_DIR))

import blp as B
import i1_deep_requests as DR

NIL = DR.NIL
node = DR.node
unit = DR.unit
mark = DR.mark
copyh = DR.copyh
req = lambda c, i=NIL, k=NIL: ('req', c, i, k)

def check_term_moves(name, I, max_steps=60):
    rows = DR.xtape(I)
    p = DR.mk(rows)
    assert B.is_blp(p), f"{name}: initial xtape is NOT a valid BLP! {B.show(p)}"
    cur = I
    moves_ok = 0
    limits_ok = 0
    req_owner_hits = 0
    for step_idx in range(max_steps):
        p = DR.mk(DR.xtape(cur))
        assert B.is_blp(p), f"{name} step {step_idx}: invalid BLP"
        c = B.case(p)
        DR.CALLS[0] = 1
        before_rules = dict(DR.RULES)
        try:
            nxt = DR.step(cur, 'items', ('node',), [])
            k_calls = DR.CALLS[0]
            # Check what rule fired
            new_rules = {k: v - before_rules.get(k, 0) for k, v in DR.RULES.items() if v > before_rules.get(k, 0)}
            for rk in new_rules:
                if rk.startswith('req-leaf(items)/req'):
                    req_owner_hits += new_rules[rk]
            q = p
            for _ in range(k_calls):
                if B.case(q) != 'M':
                    print(f"MISMATCH [{name}] step {step_idx}: predicted M^{k_calls} ({new_rules}), actual case={B.case(q)}")
                    print("  p =", B.show(p))
                    return False, moves_ok, limits_ok, req_owner_hits
                q = B.M(q)
            pred_rows = DR.xtape(nxt)
            if DR.unmk(q) != pred_rows:
                print(f"MISMATCH [{name}] step {step_idx}: rows differ after M^{k_calls} ({new_rules})")
                print("  actual  :", B.show(q))
                print("  pred    :", B.show(DR.mk(pred_rows)))
                return False, moves_ok, limits_ok, req_owner_hits
            moves_ok += 1
            cur = nxt
        except DR.Limit:
            if c == 'successor':
                # Top-level leaf node: stop cleanly
                return True, moves_ok, limits_ok, req_owner_hits
            if c != 'limit':
                print(f"MISMATCH [{name}] step {step_idx}: predicted Limit, actual case={c}")
                return False, moves_ok, limits_ok, req_owner_hits
            for m in (1, 2):
                pred_e = DR.lim(cur, m)
                pred_rows = DR.xtape(pred_e)
                act_e = B.E(p, m)
                if DR.unmk(act_e) != pred_rows:
                    print(f"MISMATCH [{name}] step {step_idx}: E(p,{m}) differs!")
                    print("  actual  :", B.show(act_e))
                    print("  pred    :", B.show(DR.mk(pred_rows)))
                    return False, moves_ok, limits_ok, req_owner_hits
                limits_ok += 1
            # Follow m=1 branch
            cur = DR.lim(cur, 1)
    return True, moves_ok, limits_ok, req_owner_hits

# Construct test terms that directly expose req(c, i, nil) where frame c has owner = copyh or req!
# Frame 0: outer unit under (3,4) [owner = node]
# Inside frame 0's forest: mark(nil, copyh(nil, K))
# Inside copyh's children K (zone='items', form=('req', 0)):
#   Frame 1: unit(sib1, mark(nil, copyh(nil, req(1, sib2, nil))))
# Here frame 1 has owner = copyh (request-form, cap=0)!
# When req(1, sib2, nil) is exposed, it asks for frame 1's captured list `sib1`
# with owner form `frames[1][0] = ('req', 0)`!

tests = [
    ("T1_req_owner_copy_empty_sib",
     unit(NIL, mark(NIL, copyh(NIL,
         unit(NIL, mark(NIL, copyh(NIL, req(1, NIL, NIL))))
     )))),
    ("T2_req_owner_copy_nonempty_sib",
     unit(node(NIL, NIL), mark(NIL, copyh(NIL,
         unit(node(NIL, NIL), mark(NIL, copyh(NIL, req(1, node(NIL, NIL), NIL))))
     )))),
    ("T3_req_owner_copy_sib_has_req0",
     unit(node(NIL, NIL), mark(NIL, copyh(NIL,
         unit(req(0, NIL, NIL), mark(NIL, copyh(NIL, req(1, NIL, NIL))))
     )))),
    ("T4_req_owner_req_nested_frame2",
     unit(NIL, mark(NIL, copyh(NIL,
         unit(NIL, mark(NIL, copyh(NIL,
             req(1, NIL, unit(node(NIL, NIL), mark(NIL, copyh(NIL, req(2, NIL, NIL)))))
         )))
     )))),
    ("T5_req_owner_copy_with_limit_under_req1",
     unit(NIL, mark(NIL, copyh(NIL,
         unit(node(NIL, NIL), mark(NIL, copyh(NIL, req(1, NIL, node(NIL, NIL)))))
     )))),
    ("T6_req_owner_two_units_sib",
     unit(NIL, mark(NIL, copyh(NIL,
         unit(unit(NIL, mark(NIL, NIL)), mark(NIL, copyh(NIL, req(1, NIL, NIL))))
     )))),
]

all_ok = True
for name, T in tests:
    ok, mv, lm, rh = check_term_moves(name, T, max_steps=40)
    print(f"{name}: ok={ok}, moves={mv}, limits={lm}, req-owner-hits={rh}")
    all_ok = all_ok and ok

print("\nRule counts for req-leaf/req:")
for k, v in sorted(DR.RULES.items()):
    if 'req-leaf(items)/req' in k:
        print(f"  {k}: {v}")
print("ALL_OK:", all_ok)
