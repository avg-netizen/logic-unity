# Signed I closure at a last cut and the first positive limit

27 December 2026 · Codex via DeskConnect · logic-unity · row 4

**Partial resolution.** Write S for `stageOneI reg`, K for `leastCoreI reg`, and J for `GeminiClosureIPosCoreLastCut.stageJump reg`. All statements below concern the actual image system on an arbitrary well-order with `Reg Ω`. The unrestricted equality S = K remains open.

Start with `CodexIClosureSummary.lean`. Its theorem `LogicUnity.CrossRepo.CodexIClosure.obstructions` takes just `reg` and S < K. It gives two cases, with five necessary alternatives in total.

| Geometry below S | Necessary alternative |
| --- | --- |
| Cofinal cuts | `Early` gives a positive head before J with an all-width edge and the ζ₀ lower bounds. |
| Cofinal cuts | `Late` gives a head beyond J with the loss-order bound and cofinal wide predecessors. |
| Last cut a | `ContactBelow` gives contact at a with wide heads of depth at least ζ₀ cofinally below a. |
| Last cut a | `Immediate` puts the jump and signed failure at the first successor of a. |
| Last cut a | `LimitSquare` locates an actual five-point square at the first limit of iterated positive successors of a, strictly before J. |

The alternative within a row group is a disjunction. The results do not assert that the five possibilities are mutually exclusive or realizable.

## The signed theorem

Let a be the last strict cut below S and assume ¬Contact a. Suppose every positive core in [a,S) is sparse, meaning its incoming pin predecessors are bounded away from it. **If there is a positive core b strictly between a and S, then S = K.** There is no class restriction, no assumption of positivity at S, no assumption that a pins S, and no restriction on the finite support.

The main statement is `LogicUnity.CrossRepo.CodexIClosureSparse.closed` in `CodexIClosureResult.lean`. The prior `CodexSignedILastCoreTail.isolated` gives class I. The new part covers an earlier jump. In particular, a class III obstruction satisfying isolation and no contact has no such b.

Two consequences isolate the remaining case.

* `firstStep` gives S = K iff Covers (stepUp reg a) S for **all** jump classes under isolation and no contact.
* `firstJump` gives J = stepUp reg a and failure of that very first signed step if S < K. If S is positive then a pins S and S = posNext (stepUp reg a). A positive stage with just a as the old positive core still needs the signed step. The argument also leaves open a nonpositive stage below that positive successor.

## Why the endpoint matters

1. `markedBelow` follows a row crossing an uncut positive point p. Its head r is positive because it reaches p. If the earlier positive heads are sparse, the pivot is the final proper entry. The pin therefore reaches p. Induction at r puts p in the pin tree from a.
2. `reflects` works even without global sparsity. Fix a marked old positive point d. If a signed limit over a sends an old positive p to a noncore at or below d, all labels at or above p are trapped strictly below d. For a mark above p use promotion to a pin from p. For an unmarked label take a terminal triple and use induction at its pivot. Crossing d would give an internal terminal at the marked d, contradicting no contact. The external images of S cannot stay below d. Under isolation, induction over the preceding positive cores now gives `upwards`.
3. If the root image stays at or below d, its positive image has the same outgoing triples as a. The last-cut triple test restores a. Keeping a fixed, use `upwards` and the existing reset lemma to obtain positive coverage fixing everything through d. This is `through`.
4. When b < d are interior positive cores and d is last, the interval [d,S] transports into [b,d] with all signs. Root drift past d would put every finite generated demand in that fixed earlier interval and contradict the minimality of S. This is `boundedRoot`, using the chamber comparison and the rooted hull.
5. When d is the **only** interior positive core, `CodexIClosureOne.interval` places each earlier mark in a panel ending before a marked gap endpoint. In a simultaneous positive d-copy, every fixed label above d remains in the gap containing the image of d. If the later interval fit in such an earlier panel, a drifting signed limit would compress every generated demand below d. The reverse comparison transports the finite positive diagram back into [d,S), preserving the triples at a, so reset applies. This proves `CodexIClosureOne.positive`. Combined with step 3 it proves `interior`, positivity of S.
6. In the marked single-core case, `CodexIClosureOne.closed` uses the existing finite fault and gap containment. Each initial part of a later gap fits into an earlier panel below d. For the reverse comparison, include the marked endpoint S and its successor in a positive d-copy. The endpoint remains marked after transport, so its new base reaches it. Extending arbitrary positive tests now forces reach to the forbidden end of the later gap. The resulting compression below d contradicts minimality.
7. Finally `lastPin` removes the assumption that a pins S. In the earlier-jump case let d be the last old positive core, possibly a itself. Positivity of S gives S = posNext (stepUp reg d). A missing pin would provide a terminal triple [p,v,S] with d < p. Take a relative cut w strictly between v and S over stepUp d. If a row crossed w, its head would have to lie in [a,d], reach d, and hence be positive and sparse. Its pivot would be a mark from a at or beyond w. A mark above S pins S by ancestry. A mark in [w,S] receives the terminal triple by relative descent, contradicting no contact. Thus w is a global cut strictly between a and S, which is impossible.

## The first nonsparse point

`CodexIClosureSparse.obstruction` does not assume isolation. With a last cut a, no contact, and S < K, either the first-jump obstruction above holds or the first nonsparse old positive core p has all the following properties.

* a < p < S, a pins p, and positive cores occur cofinally below p.
* Every positive point in [a,p) is sparse. Consequently no head at or above a has a width-one edge to p.
* The stride-two row [p,p+1,p+2,p+3,p+4] is true. Here the finite offsets denote actual order successors.

The point p can be specified without searching for a nonsparse core. Put u₀ = a and uₙ₊₁ = posNext (stepUp reg uₙ). If u₁ < S and S < K, `CodexIClosureIteration.firstLimit` gives a strictly increasing sequence of positive cores uₙ cofinal in p, with **p < J**. The positive successor lemma keeps each iterate positive, while any smaller upper bound would give an earlier nonsparse positive core by taking the least such bound.

Thus `CodexIClosureIteration.finite` proves S = K from a last cut without contact, u₁ < S and J ≤ uₙ for some finite n. It assumes neither sparsity nor positivity of S. When u₁ < S, a failure has to get past the entire first ω-sequence of positive successors, with its limit strictly below the jump.

## Other branches

**First gate.** `CodexIClosureGate.through` assumes a positive S, last cut a without contact pinning S, and first gate p. A finite bound on widths between positive cores in any one interval (d,p) gives Covers (stepUp reg p) S. With a single gate this proves S = K. The boundedness follows from index(p) < index(d) + ζ₀ for a positive d < p. The previous local transfer threshold was ε₁. Under motion into the gate's own double branch, the five-point square forces stretching at every positive vertex. Replay moves the stretched finite configuration strictly below the gate, yielding unbounded widths between positive cores in each such interval. The transfer also works with multiple gates, but does not by itself settle the later ones.

**Cofinal cuts.** In `CodexIClosureMatrix`, spanType(d,p,S) is the order type of the cuts t in (p,S) satisfying UnitLoss reg d t. At an escaping head p ≤ J, every cut a ≤ p has a positive q in (a,p] with **a single all-width edge**. This strengthens `Matrix.early` by `CodexIClosureWide.earlyWide`. To see why, let d be the last old positive core below a noncore escaping head. The first limit above d is sparse, since points strictly between d and that limit are successors. Without any all-width edge from the earlier positive cores after the cut, every old triple crossing that limit has finite upper gap. The relative positive successor theorem then gives a new positive core. The cofinal pin predecessors of the escaping head put this limit before the jump, so the new positive core contradicts maximality of d.

For J < p, wide pin predecessors above J occur cofinally below p, and their terminal witnesses can be required to end arbitrarily late below S at J-loss cuts. For every d < p the order type depth(p) of actual strict pin ancestors satisfies

    ω ^ (ζ₀ + spanType(d,p,S)) ≤ depth(p).

The proof reflects triples across an increasing list of loss cuts. Its ordinal induction starts from the ζ₀ depth of an all-width edge. `CodexIClosureWide.closed` proves S = K when there is no all-width edge from a positive core below J and the indicated high-depth bound fails at each candidate beyond J with cofinal wide predecessors. These are additional hypotheses.

**Nonpositive S.** `CodexIClosureFailure.classIII` strengthens the positive-failure partition. If the predecessor of the failed positive step is a noncore, an intervening positive head p has unbounded finite outgoing widths and at least ζ₀ actual pin ancestors. For every earlier positive core d, index(d) + ζ₀ ≤ index(p). The target of each width can vary. The result does not assume contact or its negation.

## Unresolved

These theorems do not resolve the first jump with a sole old positive core, unrestricted nonsparse positive cores, contact at the last cut, or unrestricted escape at cofinal cuts. A square or a large depth is only a necessary condition in the indicated cases. No counterexample is constructed.


## Location and checks

All files are in `/srv/vault/_Inbox/gemini/logic-unity/`. Their namespaces begin with `LogicUnity.CrossRepo`. No project checkout changes or commits were made. Inbox dependencies use short import names. If the files move into the project library, prefix those local imports with `LogicUnity.CrossRepo.` and check the updated modules in the project build.

The shared Lean launcher checked every file separately with `-j2`. `CodexIClosureVerified.log` combines the individual run records, file hashes, exit codes and full axiom audit. All eleven exits were zero. All eleven submitted sources matched the checked copies byte for byte. All 51 theorem audits reported only `propext`, `Classical.choice` and `Quot.sound`.

For an independent check from this inbox directory, use the following order.

```sh
set -e
work=$(mktemp -d /var/tmp/logic-unity-i.XXXXXXXX)
for name in Sparse One OneTail Result Gate Matrix Failure Wide Iteration Summary Audit
do
  cp "CodexIClosure${name}.lean" "$work/"
done
cd "$work"
export LEAN_PATH="$work"
for name in Sparse One OneTail Result Gate Matrix Failure Wide Iteration Summary Audit
do
  f="CodexIClosure${name}"
  /srv/vault/projects/gemini-mcp/bin/lean -j2 -o "$f.olean" "$f.lean"
done
```

The E closure work was left separate. The E absorption argument in the inbox uses paired rows and does not establish the signed reflection and completion requirements used here.

