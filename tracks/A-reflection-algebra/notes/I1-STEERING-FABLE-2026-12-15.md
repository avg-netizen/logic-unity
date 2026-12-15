> Fable 5.2 (high) steering consult via claudep, 2026-12-15, cost $2.86; read-only; claims are reading/paper unless marked. Copied verbatim from `lanes/claudep/S1-steering/REPORT.md`. Main-thread check: `coreBound` is indeed defined semantically (`Alexander313.Carlson.Core`: sup of least realizations), confirming risk 4.

# S1 steering consult — the general I-1 programme (2026-12-15)

Read-only consult. No Lean written, nothing built, nothing committed. **Every claim below is
reading or a paper argument by this session; none is Lean-checked by me.** Where I rely on a
repo theorem I name it as the notes name it; I did not re-verify statements against source.

Read: `lanes/claudep/RULES.md`, `I1-PROGRAMME.md`, notes A-R1003, 1043, 1046, 1048–1053,
§4–6 of `notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, a few definition greps in
`lean/LogicUnity/CrossRepo`, and about 150 lines of Wilken 2021 (*Pure Σ₂-elementarity beyond
the core*, local text in `projects/inverse/logic-lineages/gunnar-wilken/text/`).
Shell was refused in this session, so I have no file sizes or directory census.

## 0. The one finding that changes the picture

**The canonical-value index ι is Carlson's κ-enumeration read backwards.** (PAPER, mine.)

Call κ *≤₁-minimal* if no u < κ has `rows 1 u κ`, and write lh(κ) for the greatest y with
`rows 1 κ y` when it exists (Wilken's notation). Using only transitivity of row one and the
interval property (a ≤₁ c and a ≤ b ≤ c give a ≤₁ b):

1. H is a hard wall ⟺ H = lh(κ) for a ≤₁-minimal κ with bounded reach.
   - (⇒) Take κ least with κ ≤₁ H. It is ≤₁-minimal by transitivity, and it cannot reach past H.
   - (⇐) If u ≤ lh(κ) reaches y > lh(κ): u ≥ κ gives κ ≤₁ u ≤₁ y, contradicting maximality;
     u < κ gives u ≤₁ κ by the interval property, contradicting minimality.
2. κ ↦ lh(κ) is strictly increasing, since κ < κ′ ≤ lh(κ) would give κ ≤₁ κ′.
   So **ι(lh(κ_ξ)) = ξ**, where κ_ξ is the ξ-th ≤₁-minimal ordinal.
3. A strict limit H* of hard walls is ≤₁-minimal, and the least hard wall above it is lh(H*).
   So **ν = lh(σ)**: the least value above σ is the furthest point σ itself reaches in row one.

With A-R1043 (`hardWall_of_valueIs`) and A-R1048 (`mem_unmarkedMaxima_iff_carlsonHardWall`)
this says: valid order-two codes name exactly the closed-off ≤₁-components, and the index of a
value is the κ-index of its component's root. A-R1053's encoder is then
x ↦ lh(κ_(rank x)): **Candidate A rank = κ-index**.

Wilken 2021 prints the landmarks this needs (READING, lines cited from the local text file):

| Wilken's statement | Line | What it predicts here |
|---|---|---|
| Least <₂-pair is ε₀·ω <₂ ε₀·(ω+1); R₁ and R₂ agree below ε₀·(ω+1) | 1151 | Matches A-R1032 |
| ε_ω is the ε_ω-th ≤₁-minimal ordinal, κ_(ε_ω) = ε_ω | 1358 | ι(ν) = ε_ω, as A-R1053 conjectures |
| lh(ε_ω) = ε_ω·(ω+1)+1 | 1212 | **σ = ε_ω and ν = ε_ω·(ω+1)+1** (CONJECTURE; needs ι(B j) cofinal in ε_ω) |
| φ(2,0)·ω² is the least ordinal with two <₂-successors, φ(2,0)·(ω²+i), i = 1, 2 | 1212 | V(Q₂) = φ(2,0)·(ω²+2), so **ν ≠ V(Q₂)**, and ι(V(Q₂)) should be φ(2,0), the supremum of `UnitForest.U` ranks (CONJECTURE) |
| Core(R₂) is the initial segment below 1^∞ = \|KPℓ₀\|; κ restricted to 1^∞ enumerates all ≤₁-minimal ordinals | 301, 1773 | `unmarkedOrderType = coreBound` is "κ has domain 1^∞" |

I could not reconcile line 1212's "two <₂-successors" with Lemma 3.2 for the ε_ω component in
the time available; treat the ν and V(Q₂) predictions as targets to test, not facts.

Two consequences for steering:

- The R_n lanes have been re-deriving Wilken's §3 examples one family at a time
  (first pair, T_k, A_n, W, B, σ, ν, v₅, Q₂, P₃). The paper "displays the entire structure R₂".
  It should be the source of target statements. A-R1030 recorded it as "guidance, not checked"
  and it is cited in only two of the last 25 notes.
- 1^∞ is ψ(Ω_ω), the same ordinal as Qi's claimed r(p_BO). So the sharp form of the
  correspondence is: **Candidate A ranks are the κ-indices of Core(R₂)**. If true, Candidate A
  is order-theoretically a presentation of pure R₂ (regime 2), not of anything at the I3 end.

## 1. Is the allocation right?

Mostly, but two of the three running lanes are aimed at the wrong grain.

**Best value per effort for the next two days:**

1. The κ-index law of §0 in Lean. Small, general, and it turns "calibrate ι" from an open
   search into computing a function the literature already defines.
2. Index calibration, re-targeted at the three Wilken landmarks (ι(T₁) = ε₀; σ, ν; V(Q₂)),
   with shift-additivity of the index as its one general lemma.
3. One gain-2 lane on the decisive dichotomy in §2, boxed to two days.

**Pause:**

- **Exact W(k,n) as its own lane.** It is a particular family; under §0 its value is κ-index
  arithmetic plus the relative-wall shift (A-R1050's B1). Keep B1 as a lemma of lane 2 and drop
  the rest.
- **The evq cap (A-R1049, U-head).** It caps a valuation, not gain 2. Resume only if lane 3
  shows the cap is the truth.
- **The call-closed computable fragment between S and L(1)** (A-R1026/1031, full TermCall
  closure). It is internal to Candidate A and pays only once the encoder reaches that height;
  the encoder is currently below φ(2,0).
- **Further pattern-hunting around σ** (v₅, Q₂, P₃, D_lim). ν = lh(σ) replaces it.
- **Extending V/W/B and computing more "complete quotients".**

Leave R₃, R₂⁺ and I-2 untouched; nothing in the last 36 hours makes them cheaper.

**Astra and Gemini.** Astra owns `RnCanonicalValueLimit`, so lane 2 fits there. Gemini's
non-compiling `RnCanonicalOrderTypeLaws.lean` (shift-additivity of valueIndex) is exactly the
lemma lane 2 needs; a corrected version is worth more than a new blueprint. Ask Gemini for
page-cited definitions of κ, ν, μ and lh from Wilken §3 restricted to below lh(ε_ω).

## 2. Gain 2

**An exact value is not worth pursuing now.** Reasons:

- The collapse route carries three stacked debts, not one.
  - The header H (conditions a–d in the draft); two designs have failed.
  - `CollapseExists` is a stated def. The Buchholz system is not formalized, so even a finished
    header gives a bound conditional on `Nonempty CollapseSys`.
  - A bound of the form ψ₀(…) inside an abstract `CollapseSys` cannot be compared in Lean with
    `howardThreshold`, Λ₂(0) or D_ω f0 (0) until the abstract ψ is tied to those ordinals.
    Until then it is no more informative than gain 2 < ω₁.
- The two sides currently predict different answers. The lower-bound side (spine law, frozen
  frames, partial cap) points near nextType(Λ₁)(0), far below Bachmann–Howard. The collapse
  heuristic points above it. That disagreement is the real open question, and neither
  prediction is evidence.
- Its programme value is indirect: it matters through Qi's ψ(Ω_ω) claim, which also needs the
  stage-supremum and stage-alignment premises.

**The cheaper decisive question** is whether gain 2 ≥ Λ₂(0), the first rung the evq family
provably cannot reach. BH is the supremum of the arithmetic reach levels the repo already has
(Λ_n, towerMinimum n; this is the R₁⁺ core, Carlson 2001 / Wilken 2006–07, from memory). So
"gain 2 vs BH" starts with that one inequality.

**The route: localize at K′.** `blockTerm_gap` shows the only place a second collapse level
enters is the level-1 unit K′ inside block's own forest, whose argument is ≥ Ω₂. The draft
describes how descendants reach a `unitLeaf` redex over that forest (`mark0` at block's top
frame, material `nil`). So:

- Exhibit that one descendant explicitly.
- Then decide one of two things.
  - Its rank exceeds nextType(Λ₁)(0). That is a new lower-bound mechanism and the first real
    evidence for "above BH".
  - K′ is inert along every descendant of `blockRoot` (frozen frames, A-R1042). Then
    `GenForests` holds where it is used, and the naive argument gives gain 2 ≤ ω^ω^ψ₀(L_b, 0)
    with L_b < Ω₂, below ψ₀(Ω₂) = BH.

Either outcome is a specific object and a specific inequality. If neither comes out in two
days, park gain 2 at "D_ω f0 (0) ≤ gain 2, BH comparison open" and say so in the table.

## 3. R_n correspondence

Calibrating ι is the right target, but by family extension it is the slow way. By §0, exact ι
values are κ-index computations, which is Carlson's and Wilken's core analysis itself. There is
no cheaper exact route. There is a more structural one:

- Prove the κ-index law once (lane 1).
- Take Wilken's recursion for κ and lh below lh(ε_ω) as the statement to verify against `rows`,
  using the hard-wall shift theorem (A-R1040, `iso_of_zero`) as the engine. Index additivity is
  the shift theorem read on indices.
- Read the encoder as x ↦ lh(κ_(rank x)).

This feeds component 3 for Candidate A directly. "A `UnitForest.U` term of rank ξ names the
ξ-th ≤₁-component of R₂" is an isominimal-realization statement about Candidate A, and
A-R1047's normal forms become a notation for κ-indices below φ(2,0). The next structural
question is which Candidate A constructor corresponds to Wilken's ν (the <₂-components inside a
≤₁-component). That is where a recursive calculus would come from.

One caution about A-R1053. `hasValueU_iff` and `eq_encoder_of_recursion` say the encoder is the
unique order isomorphism between two well-orders, and `exists_strictMono_iff` says one
well-order embeds in another iff its order type is no larger. These are correct framing, not
correspondence. The content is in the explicit code-level families (V/W/B) and in
ι(value p) = rank p.

## 4. The biggest gap

**Nothing proved so far depends on an embedding moving an ordinal.**

- Every ordinal calibration for Candidate A sits at or below the pure-R₂ core (conjecturally
  all of it does, by §0).
- The only large-cardinal statement is a one-way upper bound consistent with V = L.
- The correspondence being built is with Carlson's *non-moving* order-two level.
- Components 7 (iteration and comparison) and the cardinal half of 8 are empty, and component 1
  has no formalism between R_n and I3.

Carlson's first stated goal is a fine structure for large-cardinal axioms; the repo has made
real progress only on his second (computable well-orderings).

**Smallest theorem that starts closing it.** A-R1003 already isolates where moving content
lives: a pattern records only the row-image law, and growth comes from closure under
application (`P1Realization.span` against `p1_bare_realization`). The first question is whether
that growth is visible to *rank*, not just to realization size:

> For Qi's first successor pattern p₁, decide whether the rank order on its rows computed in
> the self-applicative extension (`LevelSystem`, on leveled terms, where `wf_on_leveled` is
> unconditional) agrees with its plain Candidate A rank order.

If they agree in general, ranks are blind to application, and the ordinal side of Candidate A
can never carry large-cardinal information: a sharp negative theorem. If they differ at p₁,
that is the first ordinal invariant that sees a moving embedding. I have not read
`LaverFBridge.lean`; the lane must first write the statement precisely.

The secondary gap is a recursive core for Candidate A itself. Its smallest theorem is
ι(T₁) = ε₀ via the κ-index law, i.e. the first exact instance of "rank = κ-index".

## 5. Risks

1. **Rediscovery.** Covered in §0. Check each new R₂ target against Wilken 2021 before a lane
   starts.
2. **Height mismatch between the two main fronts.** The correspondence works below index
   φ(2,0); gain 2 lives above the large Veblen ordinal. They cannot meet in days. Do not
   justify work on one by the other.
3. **"Complete quotient" order types** (ω, ω², ω²·2, ω²·2+ω) are quotients of selected
   families. Against an index scale that reaches ε_ω at the first interesting limit and 1^∞
   overall, they measure the families, not coverage of R₂.
4. **`coreBound`.** `value_lt_coreBound` is proved from `label_lt_coreBound`, which suggests
   `coreBound` is defined semantically. If so, "below Carlson's coreBound" and
   `unmarkedOrderType ≤ coreBound` carry no numerical information yet, and nothing in Lean ties
   it to ψ(Ω_ω). I did not open the definition; someone should, before it is cited as Carlson's
   ordinal.
5. **The collapse conditional theorem is probably vacuous** (the lane's own conjecture) and
   rests on unformalized existence. It should not appear in the component table as a bound.
   The current row 8 text is accurate on this; keep it that way.
6. **Gemini's Lean** is installed verbatim after a scan for `sorry` and axioms. That checks
   soundness, not that the statements say what the memo says. Statement review should be part
   of the install step.
7. **If §0's conjecture holds,** more Candidate A ordinal work is more R₂ analysis under
   another name. That is fine for component 6 but should be said plainly to the user, per the
   priority rule ("if Candidate A stops making progress, say so").
8. **The component table.** Rows 3, 6 and 8 are now single cells of several thousand words with
   superseded statements inline. An agent told to "read the table" cannot recover the frontier
   from them. A ten-line frontier block per row, with history moved below, would cut briefing
   cost for every future lane.
9. **Component 4 is unchanged.** Rank existence for Candidate A is still open in ZFC, and
   `gain` is a `Classical.choose`; every gain-2 statement is about that chosen ordinal.

## 6. Recommended lanes, ranked

**1. κ-index law (Lean; small; general).**
Target: (a) `HardWall rows H` ⟺ H = lh(κ) for a ≤₁-minimal κ; (b) `valueIndex` of a value
equals the order type of the ≤₁-minimal ordinals below its root; (c) for a strict limit H* of
hard walls, H* is ≤₁-minimal and the least value above it is lh(H*), hence ν = lh(σ);
(d) restate `hasValueU_iff` as "the root of v is the (U.t x)-th ≤₁-minimal ordinal".
Halt when (a)–(c) compile, or when a needed property of `rows 1` (transitivity, interval
closure, existence of a greatest reach below `coreBound`) turns out not to be available from
`presents`; then report exactly which. Build on `RnSerialCalibrationShift` (`HardWall`),
`RnHardWall`, `RnHardWallSigma`, `RnUnmarkedCore313`, `RnCanonicalValueLimit`, `RnEncoderCore`.

**2. Three landmarks against Wilken (Astra, with a Gemini blueprint).**
Target: ι(T₁) = ε₀; index shift-additivity above a hard wall (repair Gemini's
`RnCanonicalOrderTypeLaws`); then σ = ε_ω and ν = ε_ω·(ω+1)+1; then V(Q₂) = φ(2,0)·(ω²+2).
Halt at the first statement where the Lean `rows` disagree with Wilken's printed value and
report that at once (it would mean a misreading or a presentation mismatch), or when all are
proved. Replaces the standalone W(k,n) lane; A-R1050's B1 is a lemma here. Build on A-R1040,
A-R1043 (`iso_of_zero`), A-R1051, A-R1053, and Wilken 2021 §3 (text lines 1140–1250, 1350–1360).

**3. Gain 2: the K′ dichotomy (one Claude lane, two-day box).**
Target: write down the explicit descendant of `blockRoot` whose `unitLeaf` redex sits over the
forest containing K′. Then prove either that its rank is ≥ nextType(Λ₁)(0), or that K′ is never
iterated along descendants of `blockRoot` so that `GenForests` holds on the terms that matter.
Halt on either theorem, or after two days with the explicit term and the obstruction named.
No further header designs until this is decided. Build on `Gain2CollapseBlock`
(`blockTerm_gap`, `V_blockRoot`), `Gain2CollapseLim`, A-R1039, A-R1042, `Gain2CapIter`.

**4. Does application change rank? (Lean; component 12 and the moving gap.)**
Target: the statement in §4 for p₁. First deliverable is a half-page precise statement; then
prove agreement or exhibit the first disagreement.
Halt at p₁ and its first two successors; no census of patterns. Build on `LaverFBridge.lean`
and A-R1003.

**5. Kruskal embedding versus R₂ covering on `UnitForest.U` (Lean; component 5).**
Target: for U terms x, y, if x embeds in y as forests (A-R993's rank-monotone relation) then
the encoded code of x covers into that of y; or a two-term counterexample.
Halt on either. This would be the first positive link between a Candidate A relation and
Carlson's coverings, and a candidate for the "right" covering after A-R993's negative result.
Build on A-R993, A-R999, `RnEncoderUnitForest`, the serial and shared-root encoders.

**6. Sweep: what a hard wall is under a moving realization (paper; one session).**
Target: a two-page note. Under the G31 realization of a U-term, what do the ≤₁-minimal ordinals
and hard walls of its encoded R₂ pattern correspond to (critical points, the θ's, neither)?
And what is the analogue of κ-enumeration for finite iterations of one normal measure and for
o(κ) = 2? Output: at most three candidate lemmas for Candidate A. No translation of existing
work into a new formalism.
Halt when the note is written. Build on `I1-G31-MASTER-PROOF.md`, component 2's arity-3 note,
Carlson 2009 §1.

Run 1–3 now (1 and 3 as Claude lanes, 2 with Astra and Gemini), with 4 as the third Claude
lane. Lanes 5 and 6 follow when a slot frees.

## 7. What I did not do

- I did not verify any Lean statement against its source beyond four greps, and built nothing.
- I did not read A-R1019–1042 individually; I relied on the brief's digest and the table.
- The §0 argument is a paper proof of mine. Its three hypotheses on row one are standard for
  ≤₁ but I did not confirm they are available from `presents (· ≤ 2) false rows`.
- Statements about the R₁⁺ core being Bachmann–Howard and 1^∞ = ψ(Ω_ω) are from memory plus
  Wilken's introduction; the Wilken landmarks are quoted from OCR text and should be checked
  against the PDF before being used as Lean targets.

**Single next step:** start lane 1; it is the cheapest result here and every other R_n decision
depends on it.
