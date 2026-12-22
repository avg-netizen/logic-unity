# One middle completion, bounded search

21 December 2026 · Codex main thread · [computation, inconclusive]

**Only instance.** `RealizeQiCompletion.middle`, zero-based row 3, request list [2]. The intended input is the reverse-lexicographic minimum over admitted charts. One bounded run at the largest exponent 27 ended at 15:50 CST, within the one-hour allowance that began at 15:43. The cutoff includes finding the input. No other tape was searched here. No candidate input with top less than 27 was found, so no insertion was tested. This gives neither a counterexample nor evidence that the prescribed insertion is minimal. Search closed. The bounds below are computational and have no Lean certificate.

## Reduction

Write a candidate as $[c,x,y,z,t,p]$ in increasing order. The first two rows require one word with critical index $c$ and consecutive orbit $c,x,y,z$. Its initial segment supplies the first row. The third row needs a word of critical index $c$ sending $c,x,y$ respectively to $y,z,t$. The final row needs a word of critical index $c$ sending $c,x,z$ to $z,t,p$. The old first and last arrows of that row imply $2z\le c+p$ by [RealizeTapeGaps](../../../lean/LogicUnity/CrossRepo/RealizeTapeGaps.lean). Thus the prefix filter $2z-c<N$ is necessary at exponent $N$.

At exponent 27 the [log](middle-27.log) lists all 30 distinct base prefixes passing this filter. For each of them **every** third-row witness meeting its first two image requirements saturates on $y$. No common $t<27$ was possible. Finite projection and [RealizeFiniteOrbits.witness_at](../../../lean/LogicUnity/CrossRepo/RealizeFiniteOrbits.lean) allow a common larger table for all bounded rows. The identity residue cannot supply an active critical head.

Had the input been reached, the comparison key would have been $(p,t,z,y,x,c,u)$ with $u$ the **positive** final-row residue at exponent $p+1$. The solver enumerates the shifts $u-1$ in increasing order. For $r=u(y)$ the candidates would be $t<i<r$ in order, stopping at the first success. At a fixed projection, a witness for the last odd row suffices by [A-R2388](../../../tracks/A-reflection-algebra/notes/A-R2388.md).

## Audit of the search

[Source](middle.cpp) uses one thread. The command below reproduces the single prescribed input search, with a maximum exponent hard-coded as 27.

```sh
g++ -Wall -Wextra -O3 -std=c++17 middle.cpp -o /tmp/lu-middle
/tmp/lu-middle 27
```

For table size $M=2^N$, store the row for $a=M-d$ in reversed values $M-(a*(j+1))$ with columns numbered from zero. The first period descends strictly from $d-1$ to zero. The recursive step reads the row indexed by the previous reversed value at column $-d$ modulo its period. The row for a pure power $d$ runs straight down to zero.

If $d=b+r$ with $b$ its leading bit and $r>0$, projection modulo $b$ gives the row for $r$, repeated when necessary. Only the initial run above or equal to $b$ needs to be measured. Its length is at most the old period. Equality doubles the period since the first projected zero still has its high bit. An earlier switch leaves the period unchanged. Thus each row needs a period exponent and a switch position. The valuation at column $2^i-1$ is the first bit height whose period exceeds $2^i$, with saturation at $N$ if none does. The pure power case fixes all indices below its exponent.

The program checks each cell of the first period, all periods and all index actions against direct positive-table recursion at exponent 17, hence through its projections. The 27 run took about 82 seconds and used a 512 MiB main array. The preliminary direct Python search through exponent 17 and the compressed search through 23 also found no input. The log records only the largest run.
