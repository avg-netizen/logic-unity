"""A uniform executable presentation of the additive Carlson order-one core.

Notation, order, and arithmetic: G. Wilken, "Ordinal arithmetic based on
Skolem hulling" (APAL 145, 2007, 130–161), §§3–4, 6–7.
Reach: G. Wilken, "Σ₁-elementarity and Skolem hull operators" (APAL 145,
2007, 162–175), Definition 4.1 and Theorem 5.3. The fixed-point test uses
"Fundamental sequences based on localization", arXiv:2410.15953, Prop. 2.6.

The public code type is normal additive form in stepwise T^1 (not the
simultaneously collapsing system). An index of -1 is reserved internally
for an opaque principal parameter in the translated system T^a.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cache, cmp_to_key
from itertools import count
from typing import Iterable, Iterator


@dataclass(frozen=True, slots=True)
class Principal:
    level: int
    argument: tuple[Principal, ...] = ()


Code = tuple[Principal, ...]
ZERO: Code = ()
ONE: Code = (Principal(0),)


def _cmp_scalar(a: int, b: int) -> int:
    return (a > b) - (a < b)


@cache
def compare(a: Code, b: Code) -> int:
    """Compare normal sums lexicographically (zero is the empty sum)."""
    if a == b:
        return 0
    for x, y in zip(a, b):
        r = compare_atom(x, y)
        if r:
            return r
    return _cmp_scalar(len(a), len(b))


@cache
def _support(level: int, t: Code) -> Principal | None:
    # For maxima, an occurrence of θ_level dominates the level's
    # occurrences in its argument. At smaller levels we cannot enter.
    candidates = []
    for x in t:
        if x.level == level:
            candidates.append(x)
        elif x.level > level:
            y = _support(level, x.argument)
            if y is not None:
                candidates.append(y)
    return max(candidates, key=cmp_to_key(compare_atom), default=None)


@cache
def compare_atom(a: Principal, b: Principal) -> int:
    """Wilken 2007a, Lemma 3.30; calls use smaller argument/subterm pairs."""
    if a == b:
        return 0
    if a.level != b.level:
        return _cmp_scalar(a.level, b.level)
    if a.level == -1:
        return compare(a.argument, b.argument)
    # Disjoint index bands; within one band use both support inequalities.
    arg = compare(a.argument, b.argument)
    if arg == 0:
        raise ArithmeticError("noncanonical argument in a collapsing term")
    sa = _support(a.level, a.argument)
    sb = _support(b.level, b.argument)
    less = (arg < 0 and (sa is None or compare_atom(sa, b) < 0)) or (
        sb is not None and compare_atom(a, sb) <= 0
    )
    return -1 if less else 1


@cache
def add(a: Code, b: Code) -> Code:
    """Ordinal addition in normal additive form."""
    if not b:
        return a
    k = len(a)
    while k and compare_atom(a[k - 1], b[0]) < 0:
        k -= 1
    return a[:k] + b


def _theta(level: int, argument: Code = ZERO) -> Code:
    if level < 0 or argument and argument[0].level >= level + 2:
        raise ValueError("theta argument must lie below its next-but-one universe")
    return (Principal(level, argument),)


@cache
def valid(t: Code) -> bool:
    """The public normal-form grammar, rejecting parameters and unsorted sums."""
    return (
        isinstance(t, tuple)
        and all(
            isinstance(x, Principal)
            and type(x.level) is int
            and x.level >= 0
            and valid(x.argument)
            and (not x.argument or x.argument[0].level < x.level + 2)
            for x in t
        )
        and all(compare_atom(x, y) >= 0 for x, y in zip(t, t[1:]))
    )


def theta(level: int, argument: Code = ZERO) -> Code:
    if not valid(argument):
        raise ValueError("noncanonical theta argument")
    return _theta(level, argument)


def _split(level: int, t: Code) -> tuple[Code, Code]:
    """Split into the multiple of Ω_(level+1) and the small remainder."""
    k = 0
    while k < len(t) and t[k].level > level:
        k += 1
    return t[:k], t[k:]


@cache
def is_epsilon(x: Principal) -> bool:
    # This accepts only absolute (parameter-free) terms.
    return (x.level > 0 and not x.argument) or bool(_split(x.level, x.argument)[0])


def _exponent(x: Principal) -> Code:
    """Exponent in ω^ξ, for an absolute principal (Wilken 2007a, 4.10)."""
    if is_epsilon(x):
        return (x,)
    eta = x.argument
    # The recursion in §4 here is the relativization with Ω_level as base.
    base = _theta(x.level)
    if (
        compare(eta, base) > 0
        and is_epsilon(eta[0])
        and all(y == ONE[0] for y in eta[1:])
    ):
        return add(eta, ONE)
    return add(base if x.level else ZERO, eta)


def _left_residual(prefix: Code, target: Code) -> Code:
    """Least q with prefix+q=target, when prefix≤target."""
    if compare(prefix, target) > 0:
        raise ValueError("ordinal residual needs prefix ≤ target")
    i = 0
    while i < min(len(prefix), len(target)) and prefix[i] == target[i]:
        i += 1
    return target[i:]


def omega_power(exp: Code) -> Code:
    """Construct the actual ω-power, including finite tails above epsilon."""
    if not valid(exp):
        raise ValueError("noncanonical exponent")
    if not exp:
        return ONE
    if len(exp) == 1 and is_epsilon(exp[0]):
        return exp
    level = exp[0].level
    e = exp[0]
    base = _theta(level)
    if (
        is_epsilon(e)
        and compare((e,), base) > 0
        and len(exp) > 1
        and all(t == ONE[0] for t in exp[1:])
    ):
        return _theta(level, exp[:-1])
    if level:
        return _theta(level, _left_residual(base, exp))
    return _theta(0, exp)


def _parameter(a: Principal) -> Principal:
    return Principal(-1, (a,))


@cache
def _embed(t: Code, a: Principal) -> Code:
    """Keep old small principal terms as parameters without changing levels."""
    out = []
    for x in t:
        if compare_atom(x, a) < 0:
            out.append(_parameter(x))
        else:
            if x.level <= 0:
                raise ArithmeticError("restricted embedding crossed its base")
            out.append(Principal(x.level, _embed(x.argument, a)))
    return tuple(out)


@cache
def _iota(t: Code, a: Principal) -> Code:
    """Definition 7.1: lower each non-parameter collapsing level by one."""
    out = []
    for x in t:
        if compare_atom(x, a) < 0:
            out.append(_parameter(x))
        else:
            if x.level <= 0:
                raise ArithmeticError("iota is outside its restricted domain")
            out.append(Principal(x.level - 1, _iota(x.argument, a)))
    return tuple(out)


@cache
def _translate_back(t: Code, a: Principal) -> Code:
    """Definition 6.2: return from T^a to T^1 below the next same-level point."""
    delta, _ = _split(0, a.argument)
    threshold = _theta(0, _embed(delta, a))[0]
    out: Code = ZERO
    for x in t:
        if x.level == -1:
            piece = x.argument
        elif x.level > 0:
            piece = _theta(x.level, _translate_back(x.argument, a))
        elif not x.argument:
            piece = (a,)
        else:
            place = compare_atom(x, threshold)
            if place > 0:
                raise ArithmeticError("relative reach translation crossed its threshold")
            if place == 0:
                piece = _theta(0, add(a.argument, ONE))
            else:
                gamma, rho = _split(0, x.argument)
                if not gamma:
                    tail = _left_residual((_parameter(ONE[0]),), rho)
                    piece = _theta(0, add((a,), _translate_back(tail, a)))
                else:
                    prefix = _translate_back(gamma, a)
                    if _support(0, gamma) is None:
                        prefix = add(prefix, (a,))
                    piece = _theta(0, add(prefix, _translate_back(rho, a)))
        out = add(out, piece)
    return out


def _zeta(delta: Code, eta: Code) -> Code:
    """Definition 4.11, with the source's fixed-point test at limit arguments."""
    if not eta:
        return ZERO
    if eta[-1] == ONE[0]:
        higher = compare(_theta(0, add(delta, eta[:-1])), eta) > 0
    else:
        fixed = False
        if len(eta) == 1:
            gamma, _ = _split(0, eta[0].argument)
            support = _support(0, delta)
            fixed = compare(gamma, delta) > 0 and (
                support is None or compare_atom(eta[0], support) > 0
            )
        higher = not fixed
    return _exponent(eta[-1]) if higher else ZERO


@cache
def connection_span(a: Principal) -> Code:
    """λ¹(a), the connectivity span; distinct from the final reach."""
    if a.level != 0 or a == ONE[0]:
        return ZERO
    delta, eta = _split(0, a.argument)
    zeta = _zeta(delta, eta)
    if not delta:
        return zeta
    return add(_translate_back(_iota(delta, a), a), zeta)


def _level0_subterms(t: Code) -> Iterator[Principal]:
    for x in t:
        if x.level == 0:
            yield x
        yield from _level0_subterms(x.argument)


def _height_on_delta(a: Principal) -> int:
    def height(t: Code) -> int:
        return max((max(x.level, height(x.argument)) for x in t if x.level > 0), default=0)
    return height(_split(0, a.argument)[0])


def _localization(base: Principal, target: Principal) -> Iterator[Principal]:
    terms = set(_level0_subterms((target,)))
    arg_key = cmp_to_key(compare)
    while base != target:
        base = max((x for x in terms if compare_atom(base, x) < 0), key=lambda x: arg_key(x.argument))
        yield base


@cache
def _principal_reach(a: Principal) -> Code:
    span = connection_span(a)
    if not span or compare_atom(span[0], a) <= 0:
        return add((a,), span)
    delta = span[0]
    for candidate in _localization(a, delta):
        if _height_on_delta(candidate) >= _height_on_delta(a):
            raise ArithmeticError("Wilken's reach height did not decrease")
        if candidate == delta:
            return add(_principal_reach(candidate), span[1:])
        if compare(connection_span(candidate), (delta,)) >= 0:
            return add(_principal_reach(candidate), span)
    raise ArithmeticError("empty nontrivial localization")


def reach(t: Code) -> Code:
    """Compute the maximal ≤₁ target for a code below the first unbounded source."""
    if not valid(t) or t and t[0].level != 0:
        raise ValueError("Carlson reach expects a canonical countable core code")
    if len(t) != 1 or t == ONE:
        return t
    return _principal_reach(t[0])


def row_one(a: Code, b: Code) -> bool:
    cap = reach(a)
    if not valid(b) or b and b[0].level != 0:
        raise ValueError("Carlson comparison expects core codes")
    return compare(a, b) <= 0 and compare(b, cap) <= 0


def signed_window(codes: Iterable[Code]) -> dict:
    """Exact finite bits for order, graph of addition, zero and first row."""
    cs = tuple(codes)
    caps = tuple(reach(x) for x in cs)
    sums = [[add(x, y) for y in cs] for x in cs]
    return {
        "codes": [render(x) for x in cs],
        "order": [[compare(x, y) < 0 for y in cs] for x in cs],
        "zero": [not x for x in cs],
        "addition": [[[s == z for z in cs] for s in row] for row in sums],
        "first_row": [[compare(x, y) <= 0 and compare(y, p) <= 0 for y in cs]
                      for x, p in zip(cs, caps)],
        "caps": [render(t) for t in caps],
    }


def render(t: Code) -> str:
    return "+".join(f"t{x.level}({render(x.argument)})" for x in t) or "0"


def mu_approx(index: int) -> Code:
    """Wilken's cofinal tower below T^1 ∩ Ω₁ (not a code for μ itself)."""
    if type(index) is not int or index < 0:
        raise ValueError("nonnegative tower index required")
    term = ZERO
    for k in range(index, -1, -1):
        term = _theta(k, term)
    return term


OMEGA_1 = _theta(1)
BIG_VEBLEN = _theta(0, omega_power(omega_power(add(OMEGA_1, OMEGA_1))))
HOWARD = mu_approx(2)


@cache
def _codes_of_weight(weight: int) -> tuple[Code, ...]:
    # Cost of a principal equals 1 + its index + its argument's cost.
    # There are finitely many codes at each exact cost.
    if not weight:
        return (ZERO,)
    out = []
    for level in range(weight):
        for ac in range(weight - level):
            tail_cost = weight - (level + 1 + ac)
            for argument in _codes_of_weight(ac):
                if argument and argument[0].level >= level + 2:
                    continue
                x = Principal(level, argument)
                for tail in _codes_of_weight(tail_cost):
                    if not tail or compare_atom(x, tail[0]) >= 0:
                        out.append((x,) + tail)
    return tuple(out)


def core_codes() -> Iterator[Code]:
    """Fair enumeration of all T^1 codes denoting ordinals below Ω₁."""
    for n in count():
        yield from (x for x in _codes_of_weight(n) if not x or x[0].level == 0)


def parse(s: str) -> Code:
    """Read 0, sums, and tN(argument); normalize the additions as written."""
    import re

    tokens = re.findall(r"t[0-9]+|0|[+()]|\S", s)
    at = 0

    def term() -> Code:
        nonlocal at
        if at == len(tokens):
            raise ValueError("missing term")
        t = tokens[at]
        at += 1
        if t == "0":
            return ZERO
        if not re.fullmatch(r"t[0-9]+", t):
            raise ValueError(f"unexpected token {t!r}")
        if at == len(tokens) or tokens[at] != "(":
            raise ValueError("missing opening parenthesis")
        at += 1
        arg = total()
        if at == len(tokens) or tokens[at] != ")":
            raise ValueError("missing closing parenthesis")
        at += 1
        return _theta(int(t[1:]), arg)

    def total() -> Code:
        nonlocal at
        out = term()
        while at < len(tokens) and tokens[at] == "+":
            at += 1
            out = add(out, term())
        return out

    result = total()
    if at != len(tokens):
        raise ValueError("extra input after ordinal code")
    return result


@cache
def seed() -> tuple[Code, ...]:
    long_partner = omega_power(omega_power(add(BIG_VEBLEN, BIG_VEBLEN)))
    h_partner = _theta(0, add(OMEGA_1, HOWARD))
    return tuple(sorted(
        {ZERO, ONE, BIG_VEBLEN, long_partner, reach(BIG_VEBLEN),
         add(reach(BIG_VEBLEN), ONE), HOWARD, h_partner, reach(HOWARD),
         add(reach(HOWARD), ONE)},
        key=cmp_to_key(compare),
    ))


@cache
def window(stage: int) -> tuple[Code, ...]:
    """A coherent stage, including the first stage many fair core codes."""
    from itertools import islice

    if type(stage) is not int or stage < 0:
        raise ValueError("nonnegative stage required")
    return tuple(sorted(set(seed()).union(islice(core_codes(), stage)), key=cmp_to_key(compare)))


def relocate(stage: int, site: int, later: int) -> int:
    """Move a site into a later signed window without changing its term."""
    ws = window(stage)
    if not 0 <= site < len(ws) or later < stage:
        raise ValueError("invalid forward relocation")
    return window(later).index(ws[site])


def main() -> None:
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=int, help="export the full signed core window")
    parser.add_argument("terms", nargs="*", help="codes such as t0(t1(0))")
    args = parser.parse_args()
    if args.stage is not None and args.terms:
        parser.error("choose either a stage or a list of terms")
    try:
        terms = window(args.stage) if args.stage is not None else (
            tuple(parse(x) for x in args.terms) if args.terms else seed()
        )
        print(json.dumps(signed_window(terms), separators=(",", ":")))
    except (ArithmeticError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
