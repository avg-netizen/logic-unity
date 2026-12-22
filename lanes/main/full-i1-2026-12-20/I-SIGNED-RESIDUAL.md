# Exact signed closure of I after the December 21 round

**Decision pending.** This round did not prove $S=K$ or construct a counterexample. The line is parked pending a new argument. Both residuals below include converses. The [combined Lean theorem](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingClosureCases.lean) is `signed_gap_exact`. The [interior audit](Check1528.lean) and [last-cut audit](Check1542.lean) cover the new statements.

## Common setting

Quantify over every linearly well-ordered $\Omega$ with `reg : Reg Ω`, so every countable subset is bounded. Use [the native greatest image system](../../../lean/LogicUnity/CrossRepo/SubtleOmegaSystem.lean) with its full reflection and completion clauses. Write $I(X,l)$ for its fact predicate on a finite list $X$ at stride $l\in\mathbb N$. Write $Xy$ for the list with $y$ appended and $fX$ for entrywise application. All order comparisons use the given well-order. A signed $b$-copy of a finite $F\subset\Omega$ is strictly increasing on $F$, fixes each member below $b$, and satisfies
$$
 I(X,l)\ \longleftrightarrow\ I(fX,l)
$$
for every list over $F$ and every stride. A positive copy requires the forward implication. Write $C(b,d)$ if for every finite $F$ a signed $b$-copy sends $F$ strictly below $d$. For the least point $0$ put $S=\min\{d:C(0,d)\}$ and $K=\min\{d:C(d,d)\}$. We know $S\le K$.

**Question.** Does $C(S,S)$ always hold? A direct falsifier consists of one such ambient order and a finite $F$ for which every signed $S$-copy has some image $\ge S$. A cut $q$ means that any fact of length at least $l+2$ with an entry below $q$ has every entry except the last below $q$. By [the stage dichotomy](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingSignedLimit.lean) the following cases exhaust $S$.

## Cuts strictly cofinal below S

For $q<S$ a cut, use as test heights all cuts $y\in(q,S)$ at which there is a positive unit loss over $q$. This means that some finite subset of $[0,y]$ has no positive $q$-copy strictly below $y$.

Quantify over every $q$ with these tests cofinal in $S$, every $l\ge2$, every strictly increasing $X=L R$ of two blocks of length $l$ below $q$, and every $x$ strictly between the last entry of $L$ and first of $R$. Assume $I(Xy,l)$ at every test. Put $E_b=L[x]R[b]$. A candidate $b$ at height $y$ must be strictly above $R$ and below $y$, and satisfy both $I(E_b,l+1)$ and $I(E_b y,l+1)$. This includes the extra pointer test at stride two.

**Prove** there is a candidate $b$ at $q$ that no candidate at $q$ outlasts. Outlasting $b$ means having a completed row true at one test where $I(E_b y,l+1)$ is false. [The comparison theorem](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingLifetime.lean) makes this equivalent to closure in this case. The statement involves no signs at $S$.

**Falsifier.** Give one such request where every candidate is outlasted. [The finite support](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingMatrixGap.lean) is the entries of $X$ together with $q$ and $S$. The parent fails at $S$ and holds at every height in $[q,S)$. An $S$-copy would have to preserve that negative sign.

A stronger necessary configuration is also sufficient. The same $X,l,x$ can be used with arbitrarily late $q$ and with strictly increasing test heights $Y_j$ cofinal in $S$, indexed by $\mathbb N$. Their least candidates $B_i$ strictly increase cofinally to $b<q$. The lower answer $I(E_b,l+1)$ holds, yet $I(E_b q,l+1)$ fails. For every $i,j$,
$$
 I(E_{B_i}Y_j,l+1)\quad\longleftrightarrow\quad j\le i.
$$
Every candidate at $q$ fails on some column, including any above $b$. An increasing matrix alone leaves this last possibility open. See [A-R2386](../../../tracks/A-reflection-algebra/notes/A-R2386.md).

## 21 December evening · A smaller comparison class at cofinal cuts

The [new combined criterion](../../../lean/LogicUnity/CrossRepo/ImageCoreExchangeCriterion.lean) is `signed_gap_tested`. The last-cut alternative is unchanged. The following comparison is equivalent to $S=K$ when cuts are cofinal. It uses no signs at $S$.

Use the same ambient order, cut $q$, request $X=L R$, head $p$ and gap point $x$ as in the cofinal case above. For each such request **choose** a finite set $P\subset[0,q)$, integers $N,D\ge0$, a cutoff $t<S$ and a candidate $a$ at $q$. One may enlarge $P$ beyond the parameters below $p$.

For right and left lists $V,U$ of equal length and a roof $y$, the bounded reflection test asks for the following. For every finite $G\subset[0,y)$ with $G\cap[0,p)\subseteq P$ and at most $N$ points below $q$ outside $P\cup V$, there must be a positive $p$-copy of $G$ into $[0,y)$ given by a map taking $V$ entrywise to $U$. The map may depend on $G$. The pins apply even to vertices outside $G$. There is no bound on the number of points at or above $q$.

Start with $U=L[x]$, $V=R[b]$. To survive $D$ rounds at $q\le y<S$, require strict order of $UV[y]$ and the bounded reflection test at every visited position, including the initial and final ones. With rounds left, for every point strictly between the last of $U$ and the first of $V$, append it to $U$ and find a point larger than all of $V$ but below $q$ to append to $V$. Continue with one fewer round. Choices can depend on the preceding requests.

**Required comparison.** No candidate $b$ at $q$ satisfying all three conditions below outlasts $a$.

1. At some test height above $t$, $b$ is the least candidate.
2. It survives the chosen $D$ rounds at **every** $y\in[q,S)$ and passes the initial bounded reflection test at $S$.
3. Its completed row is false on a final interval $[z,S)$ with $z<S$.

**Falsifier.** One request for which, for every such $P,N,D,t$ and every candidate $a$ at $q$, there is a $b$ satisfying 1–3 and a test height where its completed row holds and that of $a$ fails. This also gives the failed signed support $X\cup\{q,S\}$ described above.

**Why these tests suffice for the comparison.** In a gap matrix, for each fixed $P,N,D$ every sufficiently late $B_i$ satisfies 2, and fails at every roof from $Y_{i+1}$ onward. Given $a$, take a test where it loses and then a sufficiently late least reply. Conversely a best reply bounds even the full set of competitors. See [A-R2396](../../../tracks/A-reflection-algebra/notes/A-R2396.md) and [A-R2397](../../../tracks/A-reflection-algebra/notes/A-R2397.md). The chosen index can depend on the budget. The assertion gives only the initial reflection tests at $S$, and leaves full completion there unresolved.

The [exchange audit](Check2046.lean) and [bounded test audit](Check2055.lean) check all twenty modules.

## Greatest strict cut a below S

Quantify over every $b$ with $a\le b<S$ and $C(b,S)$, and every finite $F\subseteq[a,\infty)$ containing $b$. No bound is imposed on the original labels in $F$. We already have $C(a,S)$.

**Prove** that there exist $b<c<S$ and a signed $b$-copy $f$ of $F$ into $[0,S)$ sending all $z\in F$ with $z\ge c$ to at least $c$, such that the following test succeeds. Put $h(z)=z$ below $c$ and $h(z)=f(z)$ elsewhere. For each strictly increasing $X$ over $F$ and each $l$ with $l+2\le |X|$, check only those rows meeting both $[b,c)$ and $[c,\infty)$. On them require $I(X,l)\leftrightarrow I(hX,l)$. The boundary $c$ may depend on $F$. By [the full step theorem](../../../lean/LogicUnity/CrossRepo/ImageCoreCrossingFullStep.lean) the test for all $F$ is exactly $C(b+1,S)$, and its success at all eligible $b$ is exactly $S=K$. This includes limit parameters by the least failing prefix argument.

**Falsifier.** Exhibit one eligible $b,F$ such that for every $c,f$ meeting the order, copy and bound requirements, some tested sign changes. Then $F$ itself is a finite failed support. Finding one unsuccessful choice of $c,f$ is insufficient.

Additionally any genuine failure forces the following configuration. For one fixed boundary $c$ and one tested $X,l$, for every $t<S$ and every finite length $n$ there are signed $b$-copies $f_i$ of $F$ into $[a,S)$ preserving the upper side of $c$ and placing each original label $\ge S$ above $t$. For all $i<j<n$, the splice using $f_i$ below $c$ and $f_j$ above it is strictly increasing on $F$ and reverses the sign of $X,l$. Either $c=b+1$ and the $f_i(b)$ strictly increase, or $a<b$ is a limit and $f_j(z)<f_i(b)$ for every $z\in F$ below $c$.

For failure already at $b=a$, there are also arbitrarily long arrays with one fixed adjacent pair $y,y+1$ pinned by $a$, meaning $I([a,y,y+1],1)$. With $r_i=f_i(a)$ increasing, all diagonal triples $[r_i,f_i(y),f_i(y+1)]$ hold at stride one and every earlier root fails on every later pair. Either $y=a+1$ and no $r_i$ is pinned by $a$, or $a$ pins each $r_i$, each earlier $r_i$ pins each later one, and all image pairs stretch. Here pinning $v$ by $u$ means that $I([u,v,w],1)$ holds for some $w$. The arrays are necessary conditions. The universal failure of the finite repair test is the negative certificate.

## What would change the decision

An exclusion of the cofinal matrix, including the condition on competing replies, settles the first branch. A bound excluding these ordered sign reversals for every eligible $b$ settles the second. Either explicit falsifier settles the universal question negatively. Resolving just the initial triple at $a$ leaves the later parameters. The rank comparison and witness transport problems can proceed independently.
