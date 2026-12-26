# Verification of the structural proof additions

## Focused I-1 continuation at X0027

A-R265 through A-R267 add finite-spectrum labels, protected minimal
witnesses, delayed dilation and separation of terminal BO resets from
seven-row sources. After preparing the same pinned Lineages overlay,
run from this verification directory:

```sh
lake build LogicUnity.CrossRepo.WindowFiniteSpectrum LogicUnity.CrossRepo.WindowDelay LogicUnity.Lanes.AstraA6.ResetSeparation
lake env lean i1/AxiomAudit.lean
```

The focused audit checks typed interfaces, requires all 41 newly added
public theorem names and the newly public `scale_exact` theorem, and
audits every imported LogicUnity theorem transitively. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. The focused
[receipt](results/i1-frontier.json) records its complete local source
closure and exact compiler/dependency pins. It supplements the previous
X0026 full-transfer receipt below; it does not claim that unrelated
transfer targets were rebuilt in this continuation.

The canonical-atlas application in A-R265 is also explained by a hand
proof from existing `mem_pool` and coordinate-preservation lemmas. The
new kernel-checked declarations are the generic finite-spectrum,
minimal-witness and bounded-witness implications. Signed minimality
remains semantic and no effective supplier is claimed.

From the Unity root, `python3 -m pytest -q tests/test_window_delay.py`
checks 9,088 finite cut ranks over all 128 seven-choice clocks followed
by inclusion. The infinite-tail and finite-prefix statements are Lean
theorems, not conclusions from that finite regression.

## Transfer profile

For A-R212 through A-R267 and C-R84 through C-R96, prepare the optional overlay from a
Lineages checkout containing commit `0b62da0e`. Run from the Unity root.

```sh
python3 lean/verification/prepare_lineages_overlay.py --checkout /path/to/logic-lineages
python3 lean/verification/check_formalization.py --transfer --plan
python3 lean/verification/check_formalization.py --transfer --receipt lean/verification/results/transfer.json
```

Add `--cache` on a cold mathlib cache. The profile verifies the 208 pinned
files before resolving any expanded Lineages imports. Its targets are
the explicit Unity imports of [the transfer audit](transfer/AxiomAudit.lean),
including the previous triple-omega lower band. Lake validates cached
modules together. Stale groups split in dependency order until a single
module needs building. The audit checks example types at the interfaces,
requires the listed theorem declarations and collects axioms transitively
for every imported theorem in the LogicUnity namespace.

The [receipt](results/transfer.json) covers the 1,561 local modules in
this closure and 16,828 Unity theorems. X0015 includes the mixed-row
step and finite sample, all-level IV-6 closure, the initial segment
of the signed core, and the exact cap at the first additive pair.
X0016 adds the exact one-row core, bounded II-6 witnesses, mixed-depth
paths, and two dimension-four component calculations. The larger
import closure includes the existing pair filtration proofs.
X0017 adds the ordinary extension characterization of the first
second-row pair, the exact bounded witness cut, and the mixed Qi
translation through the first closed row. The audit checks the types
of the least pair, successor in the intersection, witness cut, fixed
extension test, limit membership and full path theorem.
X0018 adds the uniform extension test below the next epsilon, the
principal-tuple reduction, both long-partner calibrations, and the
dimension-four mixed products and entrywise constraints. Most of the
additional modules come from existing pad certificates and their
dependencies.
X0019 adds the finite substitution and short-cap transport proofs,
the ε_(x+x) band, the restricted first-pair test and the three end-pair
constraints. The QPN regular theorem explicitly assumes the full-palette
balance. X0021 discharges this premise.
X0020 adds hereditary evaluation of moving cap tails, stabilized
assignments between epsilon fixed points, the exact prefix criterion,
the uniform extension band up to the first nonisolated fixed point,
the finite-level reduction and prefix obstruction, the singular NPQ
scale bound and the QPN middle-coordinate test.
X0021 adds finite-level compression, the certificate lower bound,
the diagonal and rigid successor tests, the QPN regular replay and
the mixed marked tail recurrence. All 235 generated replay modules
are in the import closure of the final certificate. The audit requires
each generated public theorem by name. To reproduce the sources and
compare them to the C-R75 JSON, run
`python3 -m pytest -q tests/test_qpn_replay.py`. The kernel checks the
literal data without invoking the generator.
X0022 adds marked archive descent, gap-three choices, the two
four-row cases for whole archives, branching budgets and the finite
seed calculus. The audit requires 101 additional public theorems
by name, including four additions to existing archive modules.
Typed examples check the rank hypotheses, threshold equivalences,
table composition, tuple games and failure of closure under application.

A-R249 and A-R250 add seven modules with 81 public theorems.
The audit checks both normalization routes, the variable-width
archive argument, the strengthened descent and its terminal cases,
and the 16-row critical actions. The old three-row archive interface
is retained as a specialization. The literal finite table uses kernel
reduction with no external computation trusted by the proof.

X0023 (A-R251 through A-R253) adds nine modules and requires 56 new
public theorems by name. The typed checks include the three global
BO equivalences, cap returns, the last unit stem and both sharp
generator bounds for the 16-row model. The transfer closure also
includes earlier BO dependencies reached by these imports.

X0024 (A-R254 through A-R256) adds eleven Unity modules and checks
79 new public theorems by name. The overlay adds eight pinned III25
sources through DyadicProjection at the same commit. Existing local
overlays need another run of the preparation command above. The
typed checks include the regenerated score, tape and BO equivalences,
exact four-row cost, well-foundedness, both projected row operations,
action stability, executable lookup and the rotated counterexample.

X0025 (A-R257 through A-R260) adds fourteen Unity modules and
requires 130 additional public theorem names. Refresh the overlay
for twelve more files at the same pin, through III25 DyadicLD and
N32 Compare. Typed examples check marked packet history and cost,
the BO leaf equivalence, the canonical factors at every precision,
strictness and LD completeness, critical recognition, the III25
supplier and the limits on decreasing labels for BO and long partners.

X0026 (A-R261 through A-R264) adds thirteen Unity modules and
requires 92 additional public theorems by name. The typed examples
cover literal suffix pointers, conservativity of raw ranks, the two
reflection queries, E and M under a repeated search, adjacent list
replay, the range of cut ranks, coherent labels and the dilation
counterexample. BO checks include the full reset equivalence, prefix
growth and the orientation test. The gate checks the relative rank
proof with its noncomputable supplier of canonical reflection tables.

The profile checks the listed imports and
their dependencies. It does not rebuild the entire historical repository.
Omitting `--transfer` keeps
the original profile and its two-file Lineages boundary.

## Original profile

This package checks the new Track A and Track C formalizations against the main
package's exact Lean and mathlib versions. Public dependencies are pinned to
mathlib. The original-presentation targets also use two unchanged source
files from Lineages, mirrored under [`upstream`](upstream/README.md) at an exact
commit. The gate verifies its Git blob SHA, SHA-256 and byte count before
compilation; it needs no checkout or authentication for the sibling repository.

From the repository root, with the pinned Lean toolchain on `PATH`:

```sh
python3 lean/verification/check_formalization.py --cache
```

The script computes the complete local import closure, fetches the required
mathlib cache, and builds each local module in dependency order. Serial module
builds keep the inherited moment certificate from competing for memory with
other compiler processes. The certificate's route and moment checks are split
into closed chunks, each checked by Lean's kernel and assembled using a proved
list lemma. Its data, theorem statements and assumptions are unchanged.

The three later sparse balance aggregates in `SourceBinaryPaddedBitCertificate`,
`SourceBinaryOnePaddedBitCertificate`, and `SinkPaddedBitCertificate` use
47, 50, and 31 checked chunk normal forms respectively. A private reducer
produces only data; ordinary `decide +kernel` proofs certify each normal
form and the final aggregate equality. The route data, features, original
balance propositions, and public exclusion theorems are unchanged.

`AxiomAudit.lean` checks typed theorem interfaces, requires the named theorem
declarations to exist, and audits the transitive axioms of every theorem in the
new namespaces. The only permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`; `sorryAx` and application-specific axioms fail the audit.

To save a reproducible source manifest and compiler receipt:

```sh
python3 lean/verification/check_formalization.py \
  --receipt lean/verification/results/formalization.json
```

The receipt records the installed compiler, matching dependency pins, every
local dependency's SHA-256, and the number of audited theorems. The workflow
`.github/workflows/lean-formalization.yml` runs the same gate when it is started by hand (`gh workflow run lean-formalization.yml`).
The checked [formalization receipt](results/formalization.json) and
[moment-certificate receipt](results/moment-certificate.json) are saved here.
The inherited aggregate run passed all 319 local modules and audited 1,248 theorems.
The [negative control](results/axiom-audit-control.json) confirms that the
same audit rejects an intentionally injected proof gap.
The [source-identity control](results/upstream-source-control.json) confirms
that the gate rejects a modified copy of the pinned Lineages definition.
The main `LogicUnity.lean` root imports the new results as well; this isolated
gate does not claim a build of the main package's unrelated targets.
The additional `OpusA7.Split` target checks the existing downstream import
affected by making `FirstLimit` depend only on the definitions it uses.

The protected-gap and nested-attainment modules can be checked separately:

```sh
(cd lean/verification && lake build LogicUnity.Lanes.AstraA6.CanonicalNestedAttainment)
```

## Proof coverage

| Note | Formalized result | Remaining hand-proof scope |
|---|---|---|
| A-R49 / A-R52 | For every positive `n`, `paired n` reaches the original `OpusA6.L n` in `3*n+4` transient moves. The first limits have the stated quadratic length, terminal pair, literal limit case, and completion stability. The BO rank reduction, supremum, and cofinality ω have no transient-trace premise. | Rank existence below the first limits remains open. |
| A-R51 / A-R53 | Stable-cut amplification for literal repeated blocks, Ξ·ω³ rank gain on successive positive pairs and first limits, Ξ·ω³ lower bound for `X5lim`, and Ξ·ω⁴ lower bound for an existing rank of original BO. | Existence and exact value of the full BO rank remain open. |
| A-R47 / A-R54 | Veblen rebasing at every ordinal index and derivative absorption in the first arity. | See A-R55 for higher finite arities and their standard limit stages. |
| A-R55 | Derivative absorption for every positive finite arity of the standard hierarchy, including equality of the range-intersection iterations at all positive ordinal stages. | See A-R56 for the comparison with `Lv` and `Sd`. |
| A-R56 | The operator and coordinate comparisons identify Ξ with the finite-coordinate small Veblen ordinal. Every existing rank of original BO is at least SVO·ω⁴. | Wilken's collapsing-notation identification, BO rank existence, and its exact value. |
| A-R57 | Given the stated Wilken reach laws, finite-exponent single arcs have the expected least sources and original raw ranks on the infinite shapes. The Γ gadget has least source Γ₀ and least partner Γ₀². | Derive the reach laws for the original presentation. |
| A-R58 | Under the reach laws, any finite nested gadget forces a gamma base. The canonical powers are the coordinatewise least partners and reduce realization to one normalized reach. | Least base in the original presentation. |
| A-R59 | From the original `presents` definition: the necessary nested normal form, all power-coordinate lower bounds, partner reach ceilings, and exact terminal endpoint/high/top rows. Under the explicit reach laws: ascending signed canonical realization and minimization. | Canonical positive attainment and complete reach laws for the original presentation; the source-proof least-base calibrations. |
| C-R21 | Real dimension-four mixed-rank equality under the six radix equations and corank-one/stable-square hypotheses; both mixed ranks are two under strict exact-leading orientation. | The arbitrary-field, arbitrary-finite-dimension version. |
| C-R22 | The marked-row condition implies `BitDegree I 1`; weak orientation with diagonal digit leading blocks forces that condition; standard first-entry bounds exclude every strict rule, in every dimension. | The separate Cayley–Hamilton reduction of the all-powers marked-row condition to finitely many powers. |
| C-R23 / C-R27 | Four-dimensional lower bounds for the augmented observable quotient and, for strict digit or right-marker rules, the unaugmented quotient. Full reachability and observability in ambient dimension four. A common invariant ternary-kernel line with nontrivial binary-zero action excludes same-sign generators. | The exact bounded-word description of the finite reachability and observability test. |
| C-R24 / C-R39 | The difference-space recurrence and dimension bound; exact finite-power and reachable-word generators; equivalence with the bounded coefficient test; exact agreement with `MatrixInterp.coef`; a strict dimension-four candidate has a nonzero coefficient with at least five differences and mask length at most 29. | Correctness of the Python echelon-basis implementation and formal verification of its explicit weak countermodel. |
| C-R25 / C-R26 | Exclusion of `A(ker F)=0`, common invariant binary image, mixed ranks and rank stability of T in the real dimension-four exact-leading residual. | The arbitrary-field and dimension version. |
| C-R28 | Common ambient ternary kernel line and common ternary image plane for the restrictions to the binary image in strict real dimension four. Both binary maps carry the line and plane onto themselves. Every nonzero kernel vector has a positive and a negative coordinate. The ternary-zero block cannot send the image plane into the kernel. | See C-R29 for the marked strictness exclusion. |
| C-R29 | Strictness is impossible for exact-leading and for strongly connected real dimension-four interpretations under the standard first-entry bounds. The checker verifies both padded moment certificates and their full affine-column and marker interface. | Reducible non-exact-leading real dimension four remains open. |
| C-R30 | Component persistence under strictness, finite difference degree across invariant subspaces, and rank two for ternary one on the three-state complement of a source singleton. | The remaining reducible cases. |
| C-R31 | Exact radix equations on component minors, transport of difference words, and the persistent two-state classification with invertible binary digits. The binary difference image is the common ternary kernel. | Exclusion of strictness for the remaining reducible configurations. |
| C-R32 | Persistence on a rank-two, regular-binary three-state component requires a complementary ternary kernel carrying unequal binary actions. Two differences kill the ternary image plane. Strictness gives persistence in the three-state complement of a source singleton. | See C-R33 for the strictness exclusion in the source case with regular binaries. |
| C-R33 | A ternary pad and checked quadratic prefix-bit certificate exclude regular binary blocks on the three-state complement of a source singleton under strictness. A persistent two-state component must have singular ternary one. | Source cases with singular binaries, sink cases, and the global contribution of persistent two-state components with singular ternary one. |
| C-R34 | A fixed-zero certificate forces singular binary one throughout the strict source case. A left-trit certificate excludes matching sink diagonals with both complementary binaries regular. A zero-ternary sink forces persistence on the complement. | See C-R35 for the full source and regular-binary sink exclusions. |
| C-R35 | All source singletons with a three-state complement and all regular-binary sinks with a three-state complement are excluded. Every strict `3+1` candidate has a sink singleton and a persistent complementary component with a singular binary digit. | See C-R36 for the singular-binary sink exclusion. |
| C-R36 | Every `3+1` configuration is excluded. Every leading support component of a strict real dimension-four candidate has at most two states. | See C-R37 for the `2+2` exclusion. |
| C-R37 | Singular-binary two-state classification, one-sided and two-sided component padding, and exact marked certificates excluding all `2+2` supports. | The partitions `2+1+1` and `1+1+1+1`. |
| C-R38 | All terminal persistence patterns for ordered singleton supports are excluded. Strictness forces a path from an unequal to a matching binary diagonal. Separate difference thresholds hold for the remaining split-prefix layouts. Both end-position pairs with matching singleton diagonals are excluded. | Rewrite balances for the remaining split layouts and the remaining ordered `2+1+1` cases. |
| C-R40 | Strict candidates with a supplied ordered `2+1+1` decomposition and an identified actual two-state support class reduce to three patterns with positive adjacent entries. A pair in the middle is persistent, both singleton endpoints match, and two marked split models hold. Exact full affine expansions and constrained offsets refine the three singleton layouts without a right pad. | Construction of the ordered decomposition from a bare partition, closing balances for the three pair patterns and four singleton patterns, and an offset refinement with the extra right pad. |

The original-presentation A-R46 bridge and the remaining calibrations in A-R47–A-R48/A-R50 retain their hand-proof grades.
The table records the A-R47 identities checked in A-R54 through A-R56.

The full `p_BO` and original `p_init` rank problems and the general real
dimension-four strict-interpretation problem remain open.


## I1 A7/A8 centralized verification (recovery, 2026-12-12)

The I1 research gate is separate from the default formalization targets above.
It checks every current A7/A8 module and the complete dependency closure of
`i1/Dec12ResearchSuite.lean`. The compiled-module axiom audit includes private
helpers, generated declarations, and definitions containing proofs. Only
`propext`, `Classical.choice`, and `Quot.sound` are allowed.

Use the Lean release in `lean-toolchain` and the exact dependency manifest.
The optional Lineages overlay is needed by this closure. Populate it from a
checkout containing the exact revision recorded in
`upstream/lineages-overlay.json`; the preparation command verifies every
upstream blob and does not modify that checkout.

```sh
cd lean/verification
python3 prepare_lineages_overlay.py --checkout /path/to/logic-lineages
python3 check_i1_lanes.py --cache --jobs 2 --receipt results/i1-lanes-recovery.json
python3 verify_i1_receipt.py results/i1-lanes-recovery.json
python3 -m unittest test_i1_imports.py
python3 -m unittest test_i1_axioms.py
I1_RECEIPT=results/i1-lanes-recovery.json python3 -m unittest test_i1_receipt.py
```

`--baseline` selects the original 89 modules recorded in
`i1/lane-baseline.json`; the default selects the full current inventory and
freshly elaborates the cumulative suite. `--lanes-only` checks every current
lane module and its complete closure, without claiming cumulative-suite
elaboration; it supports publishing a verified proof milestone before the
broader suite finishes. When deliberately adding a module,
run `check_i1_lanes.py --sync` to update the suite and the deterministic audit
imports before verification. For the original-only baseline, pair `--baseline`
with `--sync`, then with the verification invocation. Ordinary verification
does not rewrite these inputs.

Each successful receipt records all local input hashes, compiler/dependency
pins, command exit statuses, and command-log hashes. It is written only after
the source hashes and lane inventory agree before and after checking, and the
dependency revisions still match. Complete command outputs are archived in
`.logs.zip`; the exhaustive axiom transcript is also readable as `.axioms.txt`.
The integrity checker verifies sources, archive membership, command output
hashes, and the separate transcript. Check a historical receipt at the commit
that recorded it; later suite or audit changes intentionally change its inputs.
The integrity checker supplements the Lean gate and is not a proof checker.
Its controls use an actual successful receipt and reject altered source
inventories, counts, hashes, command statuses, and missing build targets.

Python regressions remain `pytest -q tests` from the repository root. Their
external tools include the CaDiCaL executable, `python-sat`, and `z3-solver`.
