"""Verify the monomial Farkas archive on every orbit visit, optionally expanding the Walsh inputs."""
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent


def expand_walsh(k):
    source = HERE.parent / "C-degree5" if k <= 12 else HERE
    data = json.loads((source / f"separator_k{k}.json").read_text())
    assert data["k"] == k and data["degree"] <= 6
    assert data["basis"] == "Walsh (-1)^popcount(mask & word)"
    size = 1 << k
    values = [0] * size
    seen = set()
    for mask, coeff in data["coefficients"]:
        assert type(mask) is int and type(coeff) is int and 0 < mask < size
        assert mask.bit_count() <= data["degree"] and mask not in seen
        seen.add(mask)
        u = mask
        while True:
            values[u] += coeff * (-2)**u.bit_count()
            if u == 0:
                break
            u = (u-1) & mask
    values[0] = 0
    return values


def verify(k, vector, cross_check_walsh):
    size = 1 << k
    values = [0] * size
    assert vector["k"] == k
    for mask, coeff in vector["coefficients"]:
        assert type(mask) is int and 0 < mask < size and mask.bit_count() <= 6
        assert type(coeff) is int and coeff != 0 and values[mask] == 0
        values[mask] = coeff
    if cross_check_walsh:
        assert values == expand_walsh(k)
    for j in range(k):
        bit = 1 << j
        for i in range(size):
            if i & bit:
                values[i] += values[i ^ bit]
    first = later = longest = 0
    minimum = None
    for a in range(size, 2 * size):
        n = a
        visits = 0
        for steps in range(1, 10001):
            n = (3*n+1)//2 if n % 2 else n//2
            if n == 1:
                break
            if size <= n < 2*size:
                gap = values[a-size] - values[n-size]
                assert gap > 0, (k, a, n, gap)
                visits += 1
                minimum = gap if minimum is None else min(gap, minimum)
        else:
            raise ArithmeticError(("orbit bound exhausted", a))
        later += visits
        first += int(visits > 0)
        longest = max(longest, steps)
    print(k, first, later, minimum, longest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cross-check-walsh", action="store_true")
    args = parser.parse_args()
    archive = json.loads((HERE/"farkas_k1_k15.json").read_text())
    assert archive["basis"] == "bit monomials, bit 0 least significant"
    assert archive["degree_bound"] == 6 and archive["all_rule_coefficient"] == -1
    assert len(archive["lengths"]) == 15
    print("k first all min_drop max_T_steps_to_1")
    for length, vector in enumerate(archive["lengths"], 1):
        verify(length, vector, args.cross_check_walsh)
    if args.cross_check_walsh:
        print("All fifteen monomial vectors equal the independently expanded Walsh vectors, up to a constant.")
