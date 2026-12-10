"""Certify full rational row rank by binary Gaussian elimination on the support."""
import json
from pathlib import Path

def main():
    path = Path(__file__).with_name("positive_k13_small.json")
    obj = json.loads(path.read_text())
    cert = obj["certificate"]
    k, d = obj["length"], obj["degree"]
    masks = [m for m in range(1, 1 << k) if m.bit_count() <= d]
    # Modulo two, a column entry is one precisely when exactly one end fits.
    # Pack the column-indexed bits into a Python integer, then eliminate by XOR.
    pivots = {}
    for m in masks:
        bits = bytes(48 + ((a & m == m) != (b & m == m)) for a,b,_ in cert)
        row = int(bits, 2)
        while row:
            leading = row.bit_length()
            if leading not in pivots:
                pivots[leading] = row
                break
            row ^= pivots[leading]
    assert len(pivots) == len(masks) == 2379
    print(f"rank modulo 2 = {len(pivots)} on {len(cert)} columns")


if __name__ == "__main__":
    main()
