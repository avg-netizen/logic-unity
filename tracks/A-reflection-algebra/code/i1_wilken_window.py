"""Finite term windows for the first long partner.

Wilken (2006), Definition 4.7 and Lemma 4.5(f), are the semantics of
the normal terms and comparator. The generic extension is A-R268–269.
This module computes order, addition and actual location changes. It
does not compute arbitrary row-one tests on the added terms.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import cache, cmp_to_key
from typing import Literal


@dataclass(frozen=True, slots=True)
class Term:
    # A CNF is a list of omega exponents in nonincreasing order.
    # The fixed points Omega and theta(t) are atoms in that syntax.
    tag: Literal["cnf", "omega1", "theta"]
    children: tuple[Term, ...] = ()


ZERO = Term("cnf")
OMEGA1 = Term("omega1")
ONE = Term("cnf", (ZERO,))


def theta(arg: Term) -> Term:
    return Term("theta", (arg,))


def omega_pow(arg: Term) -> Term:
    return arg if arg.tag != "cnf" else Term("cnf", (arg,))


def exponents(code: Term) -> tuple[Term, ...]:
    return code.children if code.tag == "cnf" else (code,)


@cache
def support(code: Term) -> Term:
    """Largest countable epsilon support, with 0 for empty support."""
    if code.tag == "theta":
        return code
    if code.tag == "omega1":
        return ZERO
    return max(map(support, code.children), key=order_key, default=ZERO)


@cache
def compare(a: Term, b: Term) -> int:
    """Compare normalized terms by Wilken's strict comparison theorem."""
    if a == b:
        return 0
    if a.tag != "cnf" and b.tag != "cnf":
        if a.tag == "omega1":
            return 1
        if b.tag == "omega1":
            return -1
        x, y = a.children[0], b.children[0]
        if compare(x, y) < 0:
            return -1 if compare(support(x), b) < 0 else 1
        return -1 if compare(a, support(y)) <= 0 else 1
    # A mixed atom/CNF comparison removes at least one CNF outer node.
    p, q = exponents(a), exponents(b)
    for x, y in zip(p, q):
        order = compare(x, y)
        if order:
            return order
    return (len(p) > len(q)) - (len(p) < len(q))


order_key = cmp_to_key(compare)


def add(a: Term, b: Term) -> Term:
    """Ordinal addition, retaining equal-height summands on the left."""
    q = exponents(b)
    if not q:
        return a
    p = exponents(a)
    start = tuple(x for x in p if compare(x, q[0]) >= 0)
    out = start + q
    if len(out) == 1 and out[0].tag != "cnf":
        return out[0]
    return Term("cnf", out)


# Omega^Omega is not Omega. Since Omega = omega^Omega, its Omega-th
# power is omega^(Omega * Omega) with Omega * Omega = omega^(Omega+Omega).
BIG_VEBLEN_ARG = omega_pow(omega_pow(add(OMEGA1, OMEGA1)))
A = theta(BIG_VEBLEN_ARG)
DOUBLE = add(A, A)
PARTNER = omega_pow(omega_pow(DOUBLE))  # a^a for epsilon a.
CAP = add(PARTNER, DOUBLE)
AFTER_CAP = add(CAP, ONE)
SEED = (ZERO, A, DOUBLE, PARTNER, CAP, AFTER_CAP)


def staircase_step(a: Term) -> Term:
    """theta(Omega^a) on the countable epsilon codes of the staircase."""
    if a.tag != "theta":
        raise ValueError("step expects a countable epsilon code")
    # Omega^a = omega^(Omega*a) = omega^(omega^(Omega+a)).
    return theta(omega_pow(omega_pow(add(OMEGA1, a))))


@cache
def staircase(n: int) -> Term:
    """A specific source-backed cofinal sequence below the Big Veblen cut."""
    if n < 0:
        raise ValueError("negative staircase index")
    if not n:
        return theta(ZERO)
    return staircase_step(staircase(n - 1))


def staircase_diagram(n: int) -> tuple[Term, ...]:
    """The earlier parameter, next base, offset, partner, cap and successor.

    Actual additive first-row semantics are supplied by A-R275, not
    evaluated here. The tuple intentionally does not claim a full row
    matrix for the earlier parameter or other incidental points.
    """
    r, a = staircase(n), staircase(n + 1)
    d = add(a, r)
    b = omega_pow(omega_pow(d))
    c = add(b, d)
    return r, a, d, b, c, add(c, ONE)


@cache
def staircase_chart(stages: int) -> tuple[Term, ...]:
    """A complete signed finite staircase chart, not all terms below its top."""
    if stages < 0:
        raise ValueError("negative stage count")
    e = staircase(0)
    d = add(e, e)
    chart = [ZERO, ONE, e, d, add(d, ONE)]
    for n in range(stages):
        _, a, offset, partner, cap, next_point = staircase_diagram(n)
        chart.extend((a, offset, partner, cap, next_point))
    return tuple(chart)


@cache
def _staircase_caps(stages: int) -> dict[Term, Term]:
    chart = staircase_chart(stages)
    caps = {chart[2]: chart[3]}
    for n in range(stages):
        _, a, _, b, c, _ = staircase_diagram(n)
        caps[a] = c
        caps[b] = c
    return caps


def staircase_row_one(stages: int, x: Term, y: Term) -> bool:
    """Complete first-row test on the finite composed witness only."""
    chart = staircase_chart(stages)
    if x not in chart or y not in chart:
        raise ValueError("row-one inputs must belong to this staircase chart")
    if x == y:
        return True
    cap = _staircase_caps(stages).get(x)
    return cap is not None and compare(x, y) < 0 and compare(y, cap) <= 0


@cache
def expressions(size: int) -> frozenset[Term]:
    """All distinct normal values of expressions of the given size.

    The finite alphabet is 0, Omega, omega^_, theta(_), and binary +.
    Size counts input expression nodes, before normalization.
    """
    if size < 1:
        return frozenset()
    if size == 1:
        return frozenset((ZERO, OMEGA1))
    smaller = expressions(size - 1)
    out = {constructor(e) for constructor in (omega_pow, theta) for e in smaller}
    for left_size in range(1, size - 1):
        right_size = size - left_size - 1
        out.update(add(a, b) for a in expressions(left_size) for b in expressions(right_size))
    return frozenset(out)


@cache
def window(width: int) -> tuple[Term, ...]:
    """Seed plus all countable terms seen within the syntax budget."""
    if width < 0:
        raise ValueError("negative width")
    if not width:
        return SEED
    fresh = (term for term in expressions(width) if compare(term, OMEGA1) < 0)
    return tuple(sorted(set(window(width - 1)).union(fresh), key=order_key))


def relocate(width: int, slot: int, extra: int) -> int:
    if extra < 0 or not 0 <= slot < len(window(width)):
        raise ValueError("invalid relocation")
    return window(width + extra).index(window(width)[slot])


def complete(width: int, slot: int, extra: int) -> tuple[int, int] | None:
    """Expansion then completion, returning the pred cut of a tick.

    None represents the raw zero state. On a pair (w,j), the completion
    is tick(w,j); removing its successor gives cut(w,j).
    """
    at = relocate(width, slot, extra)
    return (width + extra, at - 1) if at else None


def seed_row_one(x: Term, y: Term) -> bool:
    """Exact seed subdiagram only; no default answer off this seed."""
    if x not in SEED or y not in SEED:
        raise ValueError("row-one inputs must belong to the certified seed")
    return x == y or (x in (A, PARTNER) and compare(x, y) < 0 and compare(y, CAP) <= 0)


def long_one_seed_index() -> int:
    """Run the finite long-0 test: find the least passing positive row."""
    for i, a in enumerate(SEED):
        if a == ZERO:
            continue
        d = add(a, a)
        if d not in SEED:
            continue
        for b in SEED[i + 1 :]:
            c = add(b, d)
            if c in SEED and seed_row_one(a, c) and seed_row_one(b, c):
                return i
    raise AssertionError("seed failed its exact long-0 test")


def summary(width: int) -> str:
    slot = long_one_seed_index()
    here = relocate(0, slot, width)
    below = complete(0, slot, width)
    return (
        f"width={width} sites={len(window(width))} long-0-slot={here} "
        f"previous={below} signed-seed=6"
    )


def main() -> None:
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("width", type=int, help="finite expression size budget")
    params = arg.parse_args()
    print(summary(params.width))


if __name__ == "__main__":
    main()
