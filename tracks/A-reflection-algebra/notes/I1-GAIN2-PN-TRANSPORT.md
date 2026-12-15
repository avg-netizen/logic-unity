# I-1 gain 2: changed-base Church bounds, hereditary numeral families, and a raw-PN obstruction

2026-12-14. Completed Lean continuation of A-R1028. This result concerns the existing `Gain2BodyForest.Tm` model fragment. The model has not yet been connected to all literal `DeepItems` terms.

## Result

The constant-frame Church bound now holds over concrete changed bases `PN X` and every finite tower of such bases, with the same ordinal count. An exact adapter connects that bound to the existing `Gain2BodyForest.sem` for nil/node/req material and arbitrarily nested unit0 constructors, including request-owner forms.

The hereditary/pointwise distinction is mathematically necessary. For every atom family, the existing ordinary empty-forest operation is **not monotone on the full raw PN carrier** with its original all-arguments pointwise order. A concrete pair of raw numeral families proves this. The counterexample is excluded by an explicit hereditary carrier, on which the same empty-forest operation preserves admission and order.

No upper bound or exact value for gain 2 follows from these results. The changed-base estimate for the stated constant-frame material class is closed; diagonal atoms, active forests/bodies inside material, and recursive transport between the raw and hereditary carriers remain open.

## Files

- `lean/LogicUnity/CrossRepo/Gain2PNUniform.lean`
- `lean/LogicUnity/CrossRepo/Gain2PNHereditary.lean`
- `lean/LogicUnity/CrossRepo/Gain2PNMaterial.lean`
- `lean/LogicUnity/CrossRepo/Gain2PNObstruction.lean`
- `lean/LogicUnity/CrossRepo/Gain2PNAudit.lean`

These are new files. The published A-R1028 implementation remains unchanged.

## 1. Concrete closure under PN and finite towers

A-R1028's `Gain2BodyUniform.Ch_uniform` was specialized to the ordinal base. Its proof used least countable suprema and least suprema indexed below an ordinal.

`SupBase X` records exactly that data over the existing `Gain2Body.Base X`. It does not assert that every original Base has arbitrary ordinal-indexed suprema. The implementation constructs:

1. `ordinalBase`, extending the existing ordinal base;
2. `pnSupBase S`, whose underlying Base is exactly `pnBase S.base`;
3. `towerBase S r` for `Tower X 0 = X` and `Tower X (r+1) = PN (Tower X r)`.

The suprema on PN are levelwise pointwise suprema. Their upper-bound and leastness laws are proved, so the changed bases are instances rather than an assumed model interface.

The hereditary order `LeH S` compares functions on hereditary-monotone arguments. `HM S` records hereditary monotonicity, and `Infl S d F` records inflationarity on those arguments. At every concrete base above, transfinite iteration satisfies the count, composition, repeated-iteration and omega-iteration bounds needed by the Church proof, including

\[
(P_d)^\beta(F^\alpha)\ \le_H\ F^{\alpha\cdot\omega^\beta}.
\]

For constant frame values a, the atom is

\[
\operatorname{cAtoms}(S,a,c,d)(F)=F^{\omega^{a_c}}.
\]

The generalized theorem is

\[
\operatorname{Ch}(S,a,t,d)(F)
\ \le_H\ F^{\omega^{\operatorname{ov}(a,t)}},
\]

for hereditary-monotone inflationary F. The ordinal code `ov a t` is independent of the landing base. In particular, the theorem applies to `PN O`, `PN (PN O)`, and every finite further zone change.

The proof also establishes that fixed ordinal iteration is itself hereditary as a functional of F. Consequently constant atoms are hereditary at every finite type. Inflationarity is required for the ordinal-count bound, but not for this hereditary-monotonicity statement.

## 2. Exact adapter to the existing semantics

`Num_P_eq_Ch` proves, for arbitrary atoms and any original Base,

\[
\operatorname{Num}(t,d+1)(P_d)(F)=\operatorname{Ch}(t,d)(F).
\]

This identity is the exact type shift appearing in the forest/body move hypotheses.

`Normalizes t own c` is a finite constructor certificate on the existing model term t. It admits:

- nil;
- node, with its child list read under ordinary ownership;
- req, with its child list read under the corresponding request owner;
- unit0 under an ordinary owner;
- unit0 under a request owner.

Thus units with an empty forest can occur recursively anywhere in admitted material. Their code is respectively node c c or req cap c c, matching the existing exact unit0 laws. An active forest, marker or copy body is outside this certificate.

`normalizes_sem` proves equality, for every base, frame depth and atom family:

\[
\operatorname{sem}(t,n,\operatorname{own},X,S)
=
\bigl(e\mapsto\operatorname{Num}(S,\operatorname{Atm}_{X,S},c,e)\bigr).
\]

No ordinal bound or naturality premise is used in that equality.

At a landing base where the atom family is the stated constant-ordinal family, `material_exponent_bound` and `material_atom_bound` derive the hereditary bound from `ov a c ≤ a cap`. The original material expression is retained.

| Interface | Actual landing expression | Conclusion |
|---|---|---|
| `mark0_material_bound` | `sem L n none (PN X) (pnBase S.base) 2 (P 1) (P 0)` | LeH at type 2 below the innermost level-1 atom |
| `copy_material_bound` | `sem L n none (PN X) (pnBase S.base) 3 (P 2) (P 1)` | LeH at type 3 below cstep |
| `tower_material_bound` | The same normalized material after any finite PN tower | The same constant-frame ordinal bound at that landing base |
| `reqLeaf_normalized_move` | The actual node-versus-req move, with normalized owner and material | The move inequality on hereditary-monotone inflationary arguments |

The local atom equality, ordinal super-consistency and hereditary argument hypotheses are explicit. These interfaces do not silently replace `LeH` by A-R1028's unrestricted pointwise `Le`.

## 3. A concrete obstruction on the raw PN carrier

Let N and M be raw numeral families over the ordinals.

- At level zero, `N 0 G x = 0` and `M 0 G x = 1`.
- At level one, both families are the same:
  `N 1 H G x = M 1 H G x = if x=0 then 3 else 2`.
- At every higher level, both are the identity functional.

Then N≤M in the original levelwise full pointwise order. Nevertheless, for every atom family, every G and every x,

\[
\operatorname{forestNil}(\mathrm{none},N)_0(G)(x)=3,
\qquad
\operatorname{forestNil}(\mathrm{none},M)_0(G)(x)=2.
\]

The ordinary-owner formula is independent of the atoms. Its lower-level result is supplied as an argument to the next level of the numeral family, where the chosen common operation is nonmonotone.

`forestNil_not_pointwise_mono` proves this failure for every atom family. `sem_nil_forest_not_HM` consequently proves that the actual empty-forest denotation cannot be assumed hereditary over a base that treats every raw PN object as an admissible level-zero argument.

This is a counterexample to that unrestricted strengthening. It is not a counterexample to naturality on denotable hereditary material. `low_not_good` and `high_not_good` prove explicitly that both witness families fail the hereditary admission predicate.

## 4. A constructive hereditary carrier

The predicate and order are

\[
\operatorname{GoodPN}(N)\iff
\forall e,\ \operatorname{HM}(e+2,N_e),
\]

\[
N\le_{\mathrm{PN},H}M\iff
\forall e,\ \operatorname{LeH}(e+2,N_e,M_e).
\]

Church exponents and counts preserve hereditary monotonicity for hereditary atoms (`Ch_HM`, `Num_HM`). Therefore every normalized material denotes a GoodPN family. This includes the arbitrary-depth nested unit0 material admitted by the exact adapter.

The existing `forestNil` operation preserves GoodPN and its hereditary order for both owner forms, provided the owner action is hereditary. The ordinary owner needs no atom hypothesis. Constant atoms discharge the request-owner hypothesis.

The subtype

\[
\operatorname{HPN}(S)=\{N:\operatorname{PN}(X)\mid\operatorname{GoodPN}(N)\}
\]

has a concrete Base and SupBase: countable and ordinal-indexed suprema are taken levelwise, and hereditary closure is proved. The operation `forestNilHPN` is the restriction of the original operation; `forestNilHPN_val` states that forgetting its admission proof gives the original value exactly.

`forestNilHPN_HM` proves that this operation is hereditary on the repaired carrier. The actual model's unit0 constructor also preserves hereditary families and their order, via `unit0_good` and `unit0_mono`.

HPN and its hereditary order are not definitionally the original raw PN and full pointwise order. No theorem here replaces every recursive base in `sem` by HPN or proves equivalence of such a replacement. The restriction theorem handles this constructor and preserves its values on admitted inputs; recursive preservation through all zones is a further obligation.

## 5. Exact remaining gain-2 input

The former “ordinal base only” restriction has been removed for the stated constant-frame material class, with actual PN instances and actual sem expressions.

The remaining work is now separated:

1. Choose and control diagonal frame atoms that are re-read at application points.
2. Prove admission and transport for material containing active forests, marker bodies and copy heads.
3. Propagate hereditary admissibility through recursive zone changes, including a precise relation between the original raw semantics and any HPN-based interpretation.
4. Establish the move inequalities on the relevant admitted arguments and transfer them to the scoped descendant grammar. The raw-carrier counterexample rules out declaring every PN argument admissible.
5. Complete the already recorded grammar plumbing: om/kf, requests in the other zones, lift invariance, roots/kids and the descendant class.
6. Only then use the SupLawful rank-transfer theorem for an upper bound, and compare that bound with a named ordinal.

A-R1029's `Wd < gain 2` remains the established lower bound. No new gain-2 upper bound, exact value or BHO comparison is claimed here.

## 6. Verification and provenance

The four implementation modules and `Gain2PNAudit` compile with the pinned Lean 4.32.0-rc1 toolchain. The enforced audit normalizes private names and scans all implementation definitions and theorems, including generated declarations.

| Namespace | Audited declarations |
|---|---:|
| Gain2PNUniform | 121 |
| Gain2PNHereditary | 38 |
| Gain2PNMaterial | 26 |
| Gain2PNObstruction | 29 |
| **Total** | **214** |

The total includes **114 theorem declarations and four private declarations**. The gate enforces **44 named interfaces** and **20 typed acceptance examples**. The examples instantiate the PN/tower bases, both unit0 owner forms, exact sem normalization, changed-base mark/copy bounds, the actual request move, the hereditary carrier, and the raw-carrier counterexample. These are kernel-checked mathematical checks; no executable comparator is claimed.

Every audited transitive axiom is among `propext`, `Classical.choice` and `Quot.sound`. Final logs contain no errors or warnings, and source hashes are checked unchanged during compilation. The [persistent verification receipt](../../../lean/verification/results/gain2-pn-uniformity-20261214.json) records the exact sources, commands, outputs, hashes and audit counts.

The A-R1028 source files were fetched at `828b7d98ee547791f2028b5a4612fc19289f3201` and checked against their Git blob identities before materialization. The generalized iteration proof follows the published ordinal-base proof, with all supremum laws supplied by explicit concrete base constructions. The original checkout and upstream projects were read-only.
