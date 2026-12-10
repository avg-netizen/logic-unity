"""Bundle all fifteen Farkas vectors in the original bit-monomial basis."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def export(k):
    folder = HERE.parent / "C-degree5" if k<=12 else HERE
    source = json.loads((folder/f"separator_k{k}.json").read_text())
    a = [0]*(1<<k)
    for m,c in source["coefficients"]:
        a[m] = c
    # Walsh coefficients to values on bit strings.
    for j in range(k):
        bit=1<<j
        for x in range(1<<k):
            if not x&bit:
                lo,hi=a[x],a[x+bit]
                a[x],a[x+bit]=lo+hi,lo-hi
    # Möbius inversion on the subset lattice gives monomial coefficients.
    for j in range(k):
        bit=1<<j
        for x in range(1<<k):
            if x&bit:
                a[x]-=a[x^bit]
    pairs=[[m,c] for m,c in enumerate(a) if m and c]
    assert all(m.bit_count()<=6 for m,c in pairs)
    return {"k":k,"coefficients":pairs}


if __name__=="__main__":
    vectors={"degree_bound":6,"basis":"bit monomials, bit 0 least significant",
             "all_rule_coefficient":-1,"lengths":[export(k) for k in range(1,16)]}
    with (HERE/"farkas_k1_k15.json").open("x") as out:
        json.dump(vectors,out,separators=(",",":"))
        out.write("\n")
