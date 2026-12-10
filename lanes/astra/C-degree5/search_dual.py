"""Fit a Walsh separator by squared hinge loss and certify the rounded result."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import minimize


def graph(k):
    base = 1 << k
    edges = []
    for a in range(base, 2 * base):
        b = a
        for _ in range(10000):
            b = (3 * b + 1) // 2 if b & 1 else b // 2
            if base <= b < 2 * base:
                edges.append((a - base, b - base))
                break
            if b == 1:
                break
        else:
            raise ValueError(a)
    return np.asarray(edges).T


def walsh(x):
    y = x.copy()
    stride = 1
    while stride < len(y):
        blocks = y.reshape(-1, 2 * stride)
        left = blocks[:, :stride].copy()
        right = blocks[:, stride:]
        blocks[:, :stride] = left + right
        right[:] = left - right
        stride *= 2
    return y


def run(k, iterations):
    n = 1 << k
    src, dst = graph(k)
    masks = np.array([m for m in range(n) if 0 < m.bit_count() <= 5])
    def objective(x):
        coef = np.zeros(n)
        coef[masks] = x
        values = walsh(coef)
        residual = np.minimum(values[src] - values[dst] - 1, 0)
        gradient = (np.bincount(src, residual, n) - np.bincount(dst, residual, n))
        return 0.5 * np.dot(residual, residual), walsh(gradient)[masks]

    result = minimize(objective, np.zeros(len(masks)), jac=True, method="L-BFGS-B",
                      options={"maxiter": iterations, "maxcor": 16, "ftol": 1e-15, "gtol": 1e-12})
    coef = np.zeros(n, dtype=np.int64)
    scale = 1 << 20
    coef[masks] = np.rint(result.x * scale).astype(np.int64)
    assert sum(abs(int(z)) for z in coef) < 1 << 62
    values = walsh(coef)
    gaps = values[src] - values[dst]
    print(k, len(src), len(masks), result.nit, result.fun, int(gaps.min()), int((gaps <= 0).sum()), flush=True)
    if gaps.min() > 0:
        path = Path(__file__).with_name(f"separator_k{k}.json")
        path.write_text(json.dumps({"k": k, "degree": 5, "basis": "Walsh (-1)^popcount(mask & word)",
                                    "coefficients": [[int(m), int(coef[m])] for m in masks if coef[m]]},
                                   separators=(",", ":")) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("length", type=int)
    parser.add_argument("--iterations", type=int, default=12000)
    args = parser.parse_args()
    run(args.length, args.iterations)
