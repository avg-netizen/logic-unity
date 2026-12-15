# I-1: literal unit iterations and their target limit

2026-12-14. Completed continuation after the interacting/limit-row checkpoint at `828b7d9`.

## Result

The limit-row sibling codes admit a more faithful first constructor interpretation: their finite index can encode **successive one-leaf units retaining their initial forest**, whose exact Candidate A ranks are \(\varepsilon_n\). This source class contains every literal E approximant of the next limit-row source, whose rank is \(\varepsilon_\omega\).

The correction changes the source assignment. The previous one-unit source with k+1 limit-row leaves has rank \(\varepsilon_{\omega^k}\) for k≥1, while a run of n+1 one-leaf units has rank \(\varepsilon_n\). Those are different constructors and different ordinal progressions. The old sibling family theorem remains a valid internal comparison theorem, but its assignment must not be silently retained alongside the corrected unit-iteration assignment.

The target limit is now pinned semantically. Let B(n) be the original unmarked value of `siblingCode n` and let

\[
\sigma=\sup_{n<\omega}B(n).
\]

Every B(n) lies strictly below σ. Conversely, σ lies strictly below every full-chain value C(k,m) with k≥2. The bound holds through an interior coordinate in every full-chain cover. Thus a full-chain code cannot provide an E-continuous limit for these finite unit-iteration values.

No finite original code attaining σ is constructed or ruled out here. The completed result identifies the source iterations, gives an executable literal-source encoder and comparator, and proves the new exact target boundary.

## Files

- `lean/LogicUnity/CrossRepo/RnLimitIterationSource.lean`
- `lean/LogicUnity/CrossRepo/RnLimitIterationCode.lean`
- `lean/LogicUnity/CrossRepo/RnLimitIterationAlgorithm.lean`
- `lean/LogicUnity/CrossRepo/RnLimitIterationAudit.lean`

The published `RnLimitRowCode`, `RnLimitRowCompatibility`, and `RnCrossBlock*` mathematical files are unchanged.

## 1. Retaining the initial forest changes the source rank

Define

`enclose u := .child .nil (.child .nil u)`

and

`repeated k n := enclose (U.repUnit (n+1) .nil (leaves (k+1)))`.

The construction has n+1 actual unit constructors. Each new unit receives the preceding run as its initial forest. The exact valuation is

\[
t(\operatorname{repeated}(k,n))
=
\omega^{\omega^{J(k+1)^{[n+1]}(0)}}.
\]

The first member at each depth is literally the old one-unit source:

`repeated k 0 = RnLimitRowCode.source k`.

This family has complete lexicographic rank comparison in the finite pair (k,n). For each fixed depth, more repetitions strictly raise rank; every finite run at depth k lies below the first source at depth k+1.

The existing `UnitRange.J_one_eps` law computes the first depth exactly:

\[
J_1(\varepsilon_\zeta)=\varepsilon_{\zeta+1},
\qquad
J_1^{[n+1]}(0)=\varepsilon_n,
\qquad
t(\operatorname{repeated}(0,n))=\varepsilon_n.
\]

The rank theorem refers to the actual UnitForest term through `HasRankU`. All these repeated sources satisfy `NoEmptyUnit`.

For positive higher depths, the existing J recursion gives the additional exact formula

\[
t(\operatorname{source}(k+1))
=
\varepsilon_{\omega^{k+1}}.
\]

In particular, the next limit source `source 1` has rank \(\varepsilon_\omega\), while its first doubling approximant has rank \(\varepsilon_1\).

A forest of n+1 independently ordinary-wrapped unit roots has rank \(\varepsilon_0(n+1)\). It is not the repeated-unit source here. The reader below checks the constructors that distinguish those two cases.

The cross-family separation is also uniform. For every ordinal ζ and natural k,n,

\[
\varepsilon_\zeta^k+n<\varepsilon_{\zeta+1}.
\]

Thus every finite ordinary-rooted source rank \(\varepsilon_0^k+n\) lies below every positive-index repeated-unit rank \(\varepsilon_j\), j≥1. The theorem `finite_root_lt_repeated` supplies this source-side bound for the repaired shared-root target assignment.

## 2. Literal E compatibility on the next limit's approximants

The general E equation retains the earlier units explicitly:

`U.E m (repeated k n) =
  enclose (U.repUnit (2^m)
    (U.repUnit n .nil (leaves (k+1))) (leaves k))`.

For a successor limit-row size, every approximant is therefore represented in the repeated-unit family:

`U.E m (source (k+1)) = repeated k (2^m-1)`.

At the first depth,

\[
t(E_m(\operatorname{source}1))
=
\varepsilon_{2^m-1},
\]

and

\[
\sup_m t(E_{m+1}(\operatorname{source}1))
=
\varepsilon_\omega.
\]

The approximants compare strictly in m. These statements retain the exact power-of-two index and the literal source equation; they do not replace E with an arbitrary cofinal sequence.

## 3. Original-code interpretation and executable source recognition

The selected finite iteration encoder is

`encode n := siblingCode n`.

For each n the code is valid in the original `pattern 2` format and has the original `valueIs` property. The source and original unmarked values have equivalent LT, LE and EQ comparisons:

\[
t(\operatorname{repeated}(0,n))
\mathrel{\square}
t(\operatorname{repeated}(0,m))
\quad\Longleftrightarrow\quad
B(n)\mathrel{\square}B(m),
\]

for \(\square\in\{<,\le,=\}\).

The constructor law is concrete: appending one actual one-leaf unit inside the retained wrappers increments the target sibling index and adds one source-attached row-one leaf to the original diagram. It does not append another independent proper row-two pair.

`readBody` recursively recognizes a run of one-leaf units, and `read` recognizes the two wrappers and the final nonempty unit. Its exact specification is

`read u = some n ↔ u = repeated 0 n`.

`encodeSource` maps an accepted actual U term into an original natural-number code; successful encoding implies original pattern validity. `compareSource` is executable and has LT/EQ/GT contracts against both exact source ranks and the corresponding original canonical values.

In particular,

`encodeSource (U.E m (source 1)) = some (siblingCode (2^m-1))`.

The target values remain semantic canonical values; they are not asserted to equal \(\varepsilon_n\) numerically. The baseline B(0) retains A-R1032's target \(\varepsilon_0(\omega+1)\).

This reader is not call-closed. It rejects `source 1` itself and rejects every `E m (repeated 0 n)`, whose last lowered unit has an empty limit row. The theorem `read_repeated_E_none` records that boundary explicitly. Normalizing those transient states and extending to the required ordinary forests is a separate constructor task.

## 4. A uniform span construction bounds the entire target supremum

The reusable lemma `cov_of_pair_reaching_limit` works in any presented signature admitting rows one and two, including its additive-language setting. Suppose

\[
r<c<b<d,\quad
rR_1d,\quad
cR_1d,\quad
cR_2b,
\]

and d is a successor-limit ordinal. Then, for every finite n,

\[
(r,c,b,b+1,\ldots,b+n)
\]

is a positive cover of the n-sibling diagram. Strict increase gives the order, first-row interval closure gives the crossing relations, and the proper row-two edge retains its endpoints.

In every full-chain cover with at least two units, the first unit supplies r,c,b and the final unit target supplies d. That target is a limit ordinal because it is the target of a proper row-two edge. The full active first row gives both required reaches to d.

Consequently every sibling minimum source is at most the fixed first-unit source c:

\[
\mu_n(1)\le c\qquad(n<\omega).
\]

The earlier intrinsic-cap theorem gives

\[
B(l)+m<\mu_{l+1}(1)\le c
\qquad(l,m<\omega).
\]

Taking the supremum gives σ≤c in every such cover. Now choose a cover whose greatest label attains C(k,m). Its first unit source lies strictly below that greatest label, yielding

\[
\sigma\le c<C(k,m)
\qquad(k\ge2).
\]

This proves a **strict supremum gap**, stronger than showing each individual B(n) lies below C(k,m).

## 5. The exact next target obligation

The powers-of-two target subsequence is cofinal in the whole sibling image:

\[
\sup_m B(2^{m+1}-1)=\sigma.
\]

Three consequences are proved.

1. `no_finite_sibling_limit`: no monotone ordinal calibration H can send every finite repeated source to B(n) and send the next limit source to any finite B(k). A later finite iteration already has value above that B(k) while its source rank remains below \(\varepsilon_\omega\).

2. `E_continuity_forces_iterationSup`: if H has the finite iteration assignments and preserves the displayed E supremum at `source 1`, then
   \[
   H(t(\operatorname{source}1))=\sigma.
   \]

3. `no_full_chain_E_limit`: such an E-continuous calibration cannot assign the limit source any C(k,m) with k≥2, because every such value is strictly above σ. This consequence does not require a global monotonicity hypothesis; the finite assignments and the explicit E-continuity equation already force it.

Thus the necessary new value is \(\sigma\), strictly above all finite B(n) and strictly below every multi-unit full-chain value. The remaining question is an actual finite-code constructor or a separate nonattainment theorem for that value. No general impossibility for original patterns follows from excluding these two existing families.

The [earlier limit-row reversal](I1-RN-LIMIT-ROW-PLACEMENT.md) remains valid for its two old fixed assignments. The current correction interprets sibling codes as finite unit iterations and permits comparison with a separately justified weaker ordinary-root encoding. It does not reinstate full first-row saturation as the ordinary-root rule.

## 6. Verification

The three implementation modules and acceptance gate were compiled with the pinned Lean 4.32.0-rc1 toolchain using `/tmp/check-rn-boundary-one-20261214.py`. Outputs are isolated in the boundary overlay, and the existing repositories and published source files were read-only.

The enforced gate scans all definitions and theorems in the three new implementation namespaces, including private-name normalization and generated declarations. It rejects new axioms and any transitive dependency outside `propext`, `Classical.choice` and `Quot.sound`.

Final gate counts:

| Item | Count |
|---|---:|
| Audited definitions and theorems | 142 |
| Theorem declarations, including generated declarations | 120 |
| Private/generated private declarations included | 7 |
| Required named public interfaces | 76 |
| Typed acceptance examples | 26 |
| Guarded executable checks | 9 |

The executable checks cover exact literal recognition, the E index, rejection of the unrepresented limit source and independent-root syntax, rejection of transient self-E states, actual source encoding, and the three comparison outcomes. Their enforced Boolean results are

`true, true, false, false, false, true, true, true, true`.

The typed examples include the exact epsilon ranks and limit, general-signature/additive span covering, original-code comparison, the uniform interior-coordinate bound, the strict supremum gap, both finite/chain limit obstructions, and the finite ordinary-root source bound below positive epsilon iterations.

The persistent compile and gate receipt is `lean/verification/results/rn-limit-iteration-20261214.json`. It records each source hash, the exact compiler command, output, unchanged-source check, the gate's complete required-interface count, and the scope of the selective rebuild. This is not a full-repository rebuild.
