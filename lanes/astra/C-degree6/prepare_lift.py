"""Refine a positive support and prepare the monomial system for binary lifting."""
from pathlib import Path
import numpy as np
from scipy.sparse.linalg import LinearOperator, lsmr
from search import HERE, walsh

k = 16
n = 1 << k
f = np.load(HERE / "nomination_k16_5000.npz")
masks = f["masks"].astype(np.int32)
indices = np.flatnonzero(f["weights"] > 0.002)
indices = indices[np.argsort(-f["weights"][indices], kind="stable")]
src, dst, w = (f[key][indices] for key in ("src", "dst", "weights"))
def matvec(x):
    endpoint = np.bincount(src, x, n) - np.bincount(dst, x, n)
    return walsh(endpoint)[masks]
def rmatvec(y):
    coef = np.zeros(n)
    coef[masks] = y
    val = walsh(coef)
    return val[src] - val[dst]
A = LinearOperator((len(masks), len(src)), matvec=matvec, rmatvec=rmatvec, dtype=float)
for i in range(2):
    err = matvec(w)
    z = lsmr(A, err, atol=2e-14, btol=2e-14, maxiter=4000)
    w -= z[0]
    print("refine", z[1:5], "minimum", min(w), "max residual", max(abs(matvec(w))), flush=True)
assert min(w)>0
rounded = np.rint(w * 2**44).astype(np.int64)
with (HERE / "system.bin").open("xb") as out:
    np.array([k,len(masks),len(src)],dtype="<i4").tofile(out)
    for x in (masks, src, dst):
        x.astype("<i4").tofile(out)
    rounded.astype("<i8").tofile(out)
