"""Project onto the cone of positive edge flows, then repair a rounded flow exactly."""
import argparse
import json
from math import gcd, lcm
from pathlib import Path
from time import monotonic

import numpy as np
from flint import fmpz_mat
from scipy.linalg import qr
from scipy.optimize import minimize

from search_dual import walsh


def first_edges(vertices):
    index = {int(a): i for i, a in enumerate(vertices)}
    edges, steps = [], []
    for i, a in enumerate(index):
        b = a
        for distance in range(1, 10001):
            b = (3 * b + 1) // 2 if b & 1 else b // 2
            if b in index:
                edges.append((i, index[b]))
                steps.append(distance)
                break
            if b == 1:
                break
        else:
            raise ValueError(a)
    return np.array(edges, dtype=int).reshape(-1, 2).T, np.array(steps)


def face(free, constant):
    vertices = np.array([constant])
    for j in free:
        assert constant & (1 << j) == 0
        vertices = np.concatenate([vertices, vertices + (1 << j)])
    return vertices


def project(k, edges, iterations, degree=5):
    n = 1 << k
    src, dst = edges
    masks = np.array([m for m in range(n) if 0 < m.bit_count() <= degree])
    def loss(x, output=False):
        coef = np.zeros(n)
        coef[masks] = x
        p = walsh(coef)
        w = np.maximum(1 - (p[src] - p[dst]), 0)
        if output:
            return w
        g = np.bincount(dst, w, n) - np.bincount(src, w, n)
        return .5 * np.dot(w, w), walsh(g)[masks]
    result = minimize(loss, np.zeros(len(masks)), jac=True, method="L-BFGS-B",
                      options={"maxiter": iterations, "maxcor": 16, "ftol": 1e-15, "gtol": 1e-12})
    return masks, loss(result.x, True), result


def recover(masks, edges, weights, vertices, outfile):
    # A well-conditioned basis allows an accurate integer rounding repair.
    selection = np.flatnonzero(weights > 0.0001)
    src, dst = edges[:, selection]
    monomial = lambda ends: (ends[None, :] & masks[:, None]) == masks[:, None]
    A = monomial(src).astype(np.int8) - monomial(dst).astype(np.int8)
    w = weights[selection]
    start = monotonic()
    q, r, piv = qr(A.T, mode="economic", pivoting=True)
    rank = (abs(r.diagonal()) > 1e-8).sum()
    print("row rank", rank, "seconds", monotonic()-start, flush=True)
    rows = np.sort(piv[:rank])
    del q, r
    q, r, piv = qr(A[rows] * w, mode="economic", pivoting=True)
    cols = np.sort(piv[:rank])
    del q, r
    B = A[rows][:, cols]
    rounded = np.rint(w * 10**8).astype(np.int64)
    residual = -(A[rows] @ rounded)
    print("exact solve", B.shape, flush=True)
    solution = fmpz_mat(B.tolist()).solve(fmpz_mat([[int(x)] for x in residual]))
    denom = lcm(*(int(z.q) for z in solution.entries()))
    exact = [int(x)*denom for x in rounded]
    for i, z in zip(cols, solution.entries()):
        exact[i] += int(z.p)*(denom//int(z.q))
    print("exact solved", "positive", min(exact)>0, "seconds", monotonic()-start, flush=True)
    assert min(exact)>0
    g = gcd(*exact)
    exact = [w // g for w in exact]
    endpoints = [[int(vertices[a]), int(vertices[b]), x] for a,b,x in zip(src,dst,exact)]
    for m in masks:
        assert sum(x * (int(a & m == m) - int(b & m == m)) for a,b,x in zip(src,dst,exact)) == 0
    outfile.write_text(json.dumps({"length": int(vertices[0]).bit_length()-1, "degree": 5,
                                   "certificate": endpoints}, separators=(",", ":"))+"\n")
    print("saved", outfile, len(exact), len(str(max(exact))), flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("k", type=int)
    p.add_argument("--fixed", type=lambda x:int(x,0), default=0)
    p.add_argument("--ones", type=lambda x:int(x,0), default=0)
    p.add_argument("--iterations", type=int, default=8000)
    p.add_argument("--save", type=Path)
    p.add_argument("--max-steps", type=int)
    args = p.parse_args()
    assert (args.ones & args.fixed) == args.ones
    free = [j for j in range(args.k) if not ((args.fixed >> j) & 1)]
    v = face(free, (1<<args.k) | args.ones)
    edges, steps = first_edges(v)
    if args.max_steps:
        edges = edges[:, steps <= args.max_steps]
    masks, w, res = project(len(free), edges, args.iterations)
    print("k", args.k, "fixed", args.fixed, "ones", args.ones, "E", edges.shape[1],
          "obj", res.fun, "iterations", res.nit, "active", (w>0.0001).sum(),
          "grad", np.max(abs(res.jac)), flush=True)
    if args.save and res.fun>0.1:
        recover(masks, edges, w, v, args.save)


if __name__ == "__main__":
    main()
