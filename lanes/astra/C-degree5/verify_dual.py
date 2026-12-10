"""Verify the published Farkas vectors with Python integers, independently of NumPy."""
import json
import argparse
from pathlib import Path


def verify(path, k):
    obj = json.loads(path.read_text())
    assert obj["k"] == k and obj["degree"] == 5
    assert obj["basis"] == "Walsh (-1)^popcount(mask & word)"
    coeffs = dict(obj["coefficients"])
    assert len(coeffs) == len(obj["coefficients"])
    assert all(type(c) is int and 0 < m < 2**k and m.bit_count() <= 5 for m, c in coeffs.items())
    # Expand each character as product (1 - 2*x_i) into the repository's bit-monomial basis.
    monomials = [0] * 2**k
    for m, c in coeffs.items():
        s = m
        while True:
            monomials[s] += c * (-2)**s.bit_count()
            if s == 0:
                break
            s = (s - 1) & m
    # The empty mask has zero difference on every edge and is omitted from the LP.
    monomials[0] = 0
    values = monomials.copy()
    for j in range(k):
        for x in range(2**k):
            if x & (1 << j):
                values[x] += values[x ^ (1 << j)]
    gaps, count, longest = [], 0, 0
    for a in range(2**k, 2**(k+1)):
        b = a
        visits = 0
        for _ in range(10000):
            b = (3*b+1)//2 if b % 2 else b//2
            if b == 1:
                break
            if b.bit_length() == k+1:
                visits += 1
                gap = values[a - 2**k] - values[b - 2**k]
                assert gap > 0, (a, b, gap)
                if visits == 1:
                    gaps.append(gap)
        else:
            raise ValueError(a)
        count += visits
        longest = max(longest, visits)
    print(f"k={k} first={len(gaps)} all={count} min_first_drop={min(gaps)} max_visits={longest}")
    return {"k": k, "all_rule_row": -1,
            "monomial_coefficients_by_mask": [[m,c] for m,c in enumerate(monomials) if c]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-monomials", action="store_true")
    args = parser.parse_args()
    central = []
    for k in range(1, 13):
        vector = verify(Path(__file__).with_name(f"separator_k{k}.json"), k)
        if k >= 11:
            central.append(vector)
    archive = Path(__file__).with_name("farkas_monomial_k11_k12.json")
    if args.emit_monomials:
        archive.write_text(json.dumps(central, separators=(",", ":")) + "\n")
    assert json.loads(archive.read_text()) == central
