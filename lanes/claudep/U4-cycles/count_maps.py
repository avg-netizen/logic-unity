"""Sizes of the value-level family: distinct prefix values and suffix maps per side length."""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import affine, words, blocks  # noqa: E402

d = json.load(open(os.path.join(HERE, "search_probe.json")))
print({k: v for k, v in d.items() if k not in ("climbing_hits_sample", "core")})
for L in range(1, 8):
    ws = words(L)
    maps = {affine(w) for w in ws}
    print(L, len(ws), "maps", len(maps), "prefix values", len({a + b for a, b in maps}))
for bl in (1, 2, 3, 4):
    print("block len", bl, len(blocks(bl)), "maps", len({affine(u) for u in blocks(bl)}))
