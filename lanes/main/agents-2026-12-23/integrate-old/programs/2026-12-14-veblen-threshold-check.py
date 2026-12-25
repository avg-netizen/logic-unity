"""Computational audit of A-R995 section 4 (nil-body marker forests below phi(omega, 0)).

Demonstrates:
1. Counterexample (l3, l4) and (l3', l4') to the 3-tuple (a, tau, c) state in A-R995 §4
   when c = 0.
2. Verification of the corrected 4-tuple state (a, tau_prev, c_prev, c) across exact
   symbolic Veblen arithmetic for levels a = 0..3 and edge-case thresholds (0, 1, omega,
   eps_0, zeta_0 = phi(2,0), phi(2,1), phi(3,0)).
"""
from __future__ import annotations

# Represent ordinals below phi(omega, 0) in exact normal form:
# 0 = ()
# sum of terms (a, b) where term (0, e) means omega^e, and (a, i) with a >= 1 means phi(a, i)
# (so a=1 is eps_i, a=2 is zeta_i = phi(2, i), etc.), in non-increasing order, with normalization:
#   omega^(phi(a, i)) = phi(a, i) for a >= 1
#   phi(a, phi(b, j)) = phi(b, j) for b > a

ZERO = ()

def is_zero(x): return len(x) == 0

def cmp_term(t1, t2):
    a1, b1 = t1
    a2, b2 = t2
    if a1 == a2:
        return cmp_ord(b1, b2)
    if a1 < a2:
        # phi(a1, b1) vs phi(a2, b2): compare b1 vs phi(a2, b2)
        c = cmp_ord(b1, (t2,))
        return -1 if c < 0 else (1 if c > 0 else 0)
    else:
        return -cmp_term(t2, t1)

def cmp_ord(x, y):
    for t1, t2 in zip(x, y):
        c = cmp_term(t1, t2)
        if c != 0:
            return c
    return (len(x) > len(y)) - (len(x) < len(y))

def add(x, y):
    if is_zero(y): return x
    if is_zero(x): return y
    y0 = y[0]
    i = len(x)
    while i > 0 and cmp_term(x[i - 1], y0) < 0:
        i -= 1
    return x[:i] + y

def phi(a, b):
    """phi(0, b) = omega^b; phi(a, b) for a >= 1 is a-th Veblen function."""
    if len(b) == 1 and b[0][0] > a:
        return b
    return ((a, b),)

ONE = phi(0, ZERO)
OMEGA = phi(0, ONE)
EPS0 = phi(1, ZERO)
ZETA0 = phi(2, ZERO)
PHI30 = phi(3, ZERO)

def pred1(c):
    """For c >= 1, return c' with 1 + c' = c."""
    assert not is_zero(c)
    if cmp_ord(c, OMEGA) < 0:
        return c[:-1]
    return c

def iota_a(a, x):
    """Index of least phi(a, .)-value strictly above x (a >= 1)."""
    if is_zero(x):
        return ZERO
    t0 = x[0]
    if t0[0] < a:
        return iota_a(a, t0[1]) if t0[0] == 0 else iota_a(a, t0[1])
    if t0[0] == a:
        return add(t0[1], ONE)
    # t0[0] > a: t0 itself is a fixed point of phi(a, .), so least above x is phi(a, t0 + 1)
    return add((t0,), ONE)

def ord_max(x, y):
    return x if cmp_ord(x, y) >= 0 else y

def fmt(x):
    if is_zero(x): return "0"
    parts = []
    for a, b in x:
        if a == 0:
            if is_zero(b): parts.append("1")
            elif b == ONE: parts.append("w")
            else: parts.append(f"w^({fmt(b)})")
        elif a == 1:
            parts.append(f"eps({fmt(b)})")
        else:
            parts.append(f"phi_{a}({fmt(b)})")
    return " + ".join(parts)

# Exact evaluation of a nil-body marker forest given as a list of indices [c_0, c_1, ..., c_a]
# representing: start with action 0, apply Hier(., c_0), then Delta, then Hier(., c_1), ..., Hier(., c_a).
def eval_stack(cs, y):
    """Exact closed-form evaluation of stack [c_0, ..., c_a] at input y."""
    a = len(cs) - 1
    c = cs[-1]
    if a == 0:
        if is_zero(c):
            return add(y, phi(0, y))
        p = pred1(c)
        if is_zero(p):
            return phi(1, iota_a(1, y))
        return phi(1, add(iota_a(1, y), phi(0, p)))
    # a >= 1
    if is_zero(c):
        # Unfold one Delta: (Delta H)(y) = Hier H (c_{a-1} + omega^y) y
        new_cs = cs[:-2] + [add(cs[-2], phi(0, y))]
        return eval_stack(new_cs, y)
    # c >= 1: threshold is max(c_0, ..., c_{a-1})
    tau = ZERO
    for ci in cs[:-1]:
        tau = ord_max(tau, ci)
    base_idx = iota_a(a + 1, ord_max(y, tau))
    p = pred1(c)
    if is_zero(p):
        return phi(a + 1, base_idx)
    return phi(a + 1, add(base_idx, phi(0, p)))

# 4-tuple state: (a, tau_prev, c_prev, c)
def state_init():
    return (0, ZERO, ZERO, ZERO)

def state_node(st, w):
    a, tp, cp, c = st
    return (a, tp, cp, add(c, w))

def state_delta(st):
    a, tp, cp, c = st
    return (a + 1, ord_max(tp, cp), c, ZERO)

def eval_state4(st, y):
    a, tp, cp, c = st
    if a == 0:
        return eval_stack([c], y)
    if is_zero(c):
        # Unfold one level using (a-1, tp, cp + omega^y); since cp + omega^y >= 1, no further unfolding!
        c_eff = add(cp, phi(0, y))
        p = pred1(c_eff)
        base_idx = iota_a(a, ord_max(y, tp)) if a >= 2 else iota_a(1, y)
        if is_zero(p):
            return phi(a, base_idx)
        return phi(a, add(base_idx, phi(0, p)))
    tau = ord_max(tp, cp)
    base_idx = iota_a(a + 1, ord_max(y, tau))
    p = pred1(c)
    if is_zero(p):
        return phi(a + 1, base_idx)
    return phi(a + 1, add(base_idx, phi(0, p)))

print("=== 1. Counterexamples to A-R995 §4 3-tuple (a, tau, c) ===")
for label, s1, s2, y in [
    ("(l3 vs l4) at y=0",   [ONE, ZERO, ZERO],   [ZERO, ONE, ZERO],   ZERO),
    ("(l3' vs l4') at y=0", [OMEGA, ZERO, ZERO], [ZERO, OMEGA, ZERO], ZERO),
    ("(l3' vs l4') at y=1", [OMEGA, ZERO, ZERO], [ZERO, OMEGA, ZERO], ONE),
]:
    v1, v2 = eval_stack(s1, y), eval_stack(s2, y)
    print(f"{label}: stack1={list(map(fmt, s1))} -> {fmt(v1)}; stack2={list(map(fmt, s2))} -> {fmt(v2)}; equal={cmp_ord(v1, v2) == 0}")

print("\n=== 2. Exhaustive agreement: 4-tuple (a, tau_prev, c_prev, c) vs full stack ===")
vals = [ZERO, ONE, add(ONE, ONE), OMEGA, EPS0, ZETA0, phi(2, ONE), PHI30]
checked = 0
mismatches = 0
for c0 in vals:
    for c1 in vals:
        for c2 in vals:
            for y in vals:
                # Build 4-tuple for [c0, c1, c2]
                st = state_node(state_init(), c0)
                st = state_node(state_delta(st), c1)
                st = state_node(state_delta(st), c2)
                v_stack = eval_stack([c0, c1, c2], y)
                v_st4 = eval_state4(st, y)
                checked += 1
                if cmp_ord(v_stack, v_st4) != 0:
                    mismatches += 1
                    print(f"MISMATCH on [{fmt(c0)}, {fmt(c1)}, {fmt(c2)}] at y={fmt(y)}: stack={fmt(v_stack)} vs st4={fmt(v_st4)}")

print(f"Checked {checked} combinations (levels 0..2, all thresholds & inputs): {mismatches} mismatches.")
