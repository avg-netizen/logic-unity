# Optimal symbolic depth at minimum growth

This refines [the three-helper construction](Uniform.md). Allow dyadic denominators in the affine functions, with integrality still required for every input in the cylinder. At the optimal growth factor $3359232$, the least **symbolic precision**, in the sense defined below, is 68. If the slopes must be integers, the least such precision is 70. The construction at 68 covers four times as many indices as the one at 70.

### What precision means

The original two arms have slopes $1$ and $3$. For a helper of slope $2^e3^{-a}$ its two arms have the same binary exponent $e$. Use $e=0$ on the original arms. If two arms of respective exponents $e,e'$ meet after clocks $i,j$ by an affine identity, then
$$i-e=j-e'.$$
Call this common integer the required precision of the meeting. We take the maximum of these integers and zero over the chain. This is the number of low binary digits sufficient to keep the specified parity traces constant along the entire cylinder. An affine map with a negative binary exponent may consume digits before iteration even starts. This definition allows arbitrary lengths of chains. It is a restriction on the certificates, without a claim that these many digits are needed by all algorithms with varying clocks.

### Construction

Put $x=506+19683n$ and suppose $2^{68}\mid x+1$. Use the following actual starts in order, traversing the middle comparison backwards.

$$
a=3359232(x+1)-38860,\qquad
b=3^{25}\frac{x+1}{2^{19}}-19177,\qquad
c=196608(x+1)-201868.
$$

All three are positive and congruent to $506\bmod19683$. The largest slope is $3359232$. The clocks and offsets give
$$
\begin{aligned}
T^{11}x&=T^{20}a, &
T^{77}(3a-2)&=T^{49}(3b-2),\\
T^{49}b&=T^{84}c, &
T^{29}(3c-2)&=T^{13}(3x-2).
\end{aligned}
$$
The binary exponents along the chain are $0,9,-19,16,0$, so the four precision requirements are $11,68,68,13$. The [Lean proof](Depth.lean) works with the integer parameterization $n=237027025208049083895+2^{68}t$. It verifies the affine formulas, the meetings, the signed comparison identity and the elimination of this entire cylinder. Each of the new indices lies outside the cylinder. The check in [Combined.lean](Combined.lean) shows they also avoid all 352 progressions. Their residues modulo $32768$ are $32766$, $32767$ and $5054$.

### Lower bound by the second contact

The exhaustive first list from [Uniform.md](Uniform.md) forces the first helper at this price to be $a$. On its exit arm, the centre $-116582$ has slope $2^9 3^9$ and invariant $J=-9$ in the basin of $-5$. That differs from the target $J=-3$. Consider the first transition out of this helper into a different one. Reusing the identical helper cannot circumvent the test. Its two ends are in disjoint centre cycles, and a redundant traversal back to the initial node can only lead to the identical first helper again. Meeting paths with a common central arm compose at the maximum of their precisions by continuing both to that precision.

Let the new helper have centre $N$ and slope $2^e3^u$ where $u\ge0$. Use $s=0$ if the entered arm is its lower one and $s=1$ if it is the upper one. For $p=2e+3u$, it must satisfy

$$
B(3^sN-2s)=p-9+3s,\qquad
2^p(9/8)^u\le3359232^2,\qquad
N+507\cdot 2^e3^u\equiv506\pmod{19683}.
$$

The nonnegativity of $B$ implies $p\ge0$. If the precision is at most 70, then $e\ge-70$, so $3u\le p+140$. These bounds and the $K=1000$ basin bound in [Uniform.md](Uniform.md) give finite intervals with no empirical cutoff.

For each candidate the earliest aligned meeting is evaluated starting at common precision $\max(-9,-e)$, with clocks equal to that precision plus the respective exponents. Both traces run forward in lockstep until equality. The replay asserts termination on every candidate. There are 60 candidates other than the first helper. Exactly one has precision below 70. Its tuple $(\text{precision},N,e,u,s)$ is $(68,-19177,-19,25,1)$. It is the middle comparison above. No precision below 68 occurs, and restricting to $e\ge0$ leaves minimum 70. This completes the lower bound by exact computation in `depths` in [optimum.py](optimum.py). The lower bound is separate from the Lean-verified identities.

For a rank that only needs the three new comparisons on this cylinder, a concrete index price is $86527+3359232n$ inside it and $n$ elsewhere. All three calls are strictly cheaper at this price. Carrying arbitrary existing induction hypotheses across a change of rank requires its own proof. [Reroute.lean](Reroute.lean) supplies such a proof for the single-helper identity at depth 136.
