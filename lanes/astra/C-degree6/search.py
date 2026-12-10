"""Nominate degree-six separators or positive supports using a Walsh hinge loss."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "C-degree5"))
from search_dual import graph, walsh


def run(k, iterations):
    n = 1 << k
    src, dst = graph(k)
    masks = np.array([m for m in range(1, n) if m.bit_count() <= 6])
    def evaluate(x, weights=False):
        coef = np.zeros(n)
        coef[masks] = x
        values = walsh(coef)
        w = np.maximum(1 - (values[src] - values[dst]), 0)
        if weights:
            return w
        grad = np.bincount(dst, w, n) - np.bincount(src, w, n)
        return 0.5 * np.dot(w, w), walsh(grad)[masks]
    fit = minimize(evaluate, np.zeros(len(masks)), jac=True, method="L-BFGS-B",
                   options={"maxiter": iterations, "maxcor": 16, "ftol": 1e-15, "gtol": 1e-12})
    w = evaluate(fit.x, True)
    coef = np.zeros(n, dtype=np.int64)
    coef[masks] = np.rint(fit.x * 2**20).astype(np.int64)
    assert sum(abs(int(x)) for x in coef) < 2**61
    values = walsh(coef)
    gaps = values[src] - values[dst]
    print(k, "edges", len(src), "masks", len(masks), "iterations", fit.nit,
          "loss", fit.fun, "min_gap", gaps.min(), "active", (w>0.0001).sum(),
          "gradient", max(abs(fit.jac)), flush=True)
    if gaps.min() > 0:
        with (HERE / f"separator_k{k}.json").open("x") as f:
            json.dump({"k": k, "degree": 6, "basis": "Walsh (-1)^popcount(mask & word)",
                       "coefficients": [[int(m), int(coef[m])] for m in masks if coef[m]]}, f,
                       separators=(",", ":"))
    else:
        with (HERE / f"nomination_k{k}_{iterations}.npz").open("xb") as f:
            np.savez_compressed(f, src=src, dst=dst, weights=w, masks=masks, dual=fit.x)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("k", type=int)
    p.add_argument("--iterations", type=int, default=5000)
    args = p.parse_args()
    run(args.k, args.iterations)
