# Moving sweep: what a hard wall is under a moving realization — draft

2026-12-15 · steering lane 6 (`I1-STEERING-FABLE-2026-12-15.md` §4, §6), paper sweep, one
session. No Lean was written or built and no existing file was edited. Lean names are cited
from the notes and source greps; I did not rebuild them. Head at writing: `1bb4997`.

Grades: **[Lean `name`]** kernel-checked in the repo; **[repo-paper]** argument in a repo note;
**[paper]** argument made here; **[lit]** named literature result, *from memory* unless said
otherwise; **[conj.]**; **[reading]** an interpretation of existing results.

## 0. Answers in brief

1. **Neither.** In both existing moving realizations the θ's *are* the critical points. In G31
   (and in the Lean dyadic realization) the chart is the orbit of one map, and it does not
   depend on the term beyond its length. All chart points lie in one ≤₁-component of R₂ and on
   one ≤₂-chain, so no hard wall falls between them. On the moving side the κ-index of the
   encoded code is not located at a point. It is carried by (i) the descent of certificate
   tops along calls (G31) and (ii) the number of non-orbit critical points below the cap
   (dyadic algebra, through Qi's f).
2. (a) One normal measure: the orbit itself. The measure "algebra" is just the self-square
   chain, its critical set is the orbit, and this is exactly G31's input. (b) o(κ) = 2: an
   order-0 orbit can be inserted into each gap of the order-1 orbit, giving positions of type
   ω². Those insertions are *permitted*, not forced. (c) u_(n+1) = u_n·u_n: the orbit sits at
   positions F(n) of the algebra's *forced* critical sequence. Transfinite content appears only
   in the direct limit (the depth chart ρ, with Laver–Steel at limit caps).
3. Three lemmas (§3): L1 *Hardy visibility* (rank becomes a growth rate of forced critical
   points); L2 *moving-order rank dominates Candidate A rank*; L3 *least-top enumeration* for
   image certificates, the κ-index law with tops in place of hard walls.

## 1. Q1: hard walls and ≤₁-minimal ordinals under the G31 realization

### 1.1 Encoder side, read on U-terms

- The value of a U-term of rank ξ is lh(κ_ξ), the reach of the ξ-th ≤₁-minimal ordinal
  [Lean `hasValueU_iff_kappaIndex`, `hardWall_iff_lh`, `lh_strictMono`].
- Limit-type terms [reading of Lean `encoder_lim_iSup`, `limit_min1`, `limit_next_value`]: the
  values of the E-approximants are hard walls cofinal in a root r. The root r is a strict limit
  of hard walls, hence ≤₁-minimal, and the term's value is lh(r). So **≤₁-minimal limit roots ↔
  E-calls, hard walls ↔ values, and lh ↔ "least value above"**.
- Nesting ↔ components [reading of Lean `muCode_isLeast`, `an_isLeast`, `lt_W_of_mem_lt_val`].
  Items nested inside a root stay in that root's ≤₁-component, while top-level items become
  separate components. Compare the serial tail (n separate walls) with the A_n tail (inside
  one component), §1.4.

### 1.2 G31 side

- [repo-paper, `I1-G31-MASTER-PROOF.md` §3] For **every** valid P of length L the chart is
  κ_0, …, κ_B with B = L+1, and point i goes to κ_i. Rows are compositions and transports of one
  j; non-consecutive rows use caps δ_i = κ_i+ω². The flat-rank-cuts refinement lowers the
  height to L. In the powerset-free supplier (§2) the κ_i are the critical points of finite
  iterates M_0, …, M_m of one weakly amenable measure, moved by the shifted arrows h_i.
- Later calls (including E-children of unbounded length) are realized at carrier points
  supplied by **Reflect**, an existential pull-back below the cap. They are not chart points.

**Proposition A [paper].** Let K : V_(e+p) → V_(c+p) be elementary (in a forcing extension;
domain and codomain ground sets) with critical point x_0 and K(x_0) = x_l < e. Then x_0 ≤₁ x_l
and x_0 ≤₂ x_l in pure R₂.
*Sketch.* R₂ ∩ γ² is defined uniformly from γ by Carlson's recursion, so it lies in a padded
rank segment and is absolute to the extension. So K(R₂|x_0) = R₂|x_l. Since K fixes every
parameter below x_0, (x_0; <, ≤₁, ≤₂) ≺ (x_l; <, ≤₁, ≤₂) fully. *Unchecked:* the pad needed
for that definability.

Applied to G31's chart (steps l between any κ_i and κ_k, i < k ≤ B):
1. κ_i ≤₂ κ_k for all i < k ≤ B. Hence **no hard wall lies in [κ_0, κ_B)**, since κ_0 reaches κ_B.
2. All κ_i have the same root r (the least u ≤₁ κ_0), hence one κ-index. Whether r = κ_0 is not
   decided here, and nothing below depends on it.
3. No order-preserving map from the least cover of an encoded code containing a unit into the
   chart can preserve signed row 2. The code is exact [Lean `muCode_exact`] and has
   ¬ rows 2 ε₀ (ε₀·ω), because every proper pair has source ≥ ε₀·ω [Lean, serial checkpoint;
   `firstPair_eq_of_presents`]. The chart would turn that absent edge into a present one.

**Dyadic realization [Lean `AppDyadicOutputBound.pow_output_le_F`, `kappa_eq_F`,
`AppSourceSupply.realize_valid`].** θ is the generator orbit started at the input m, with top
θ(L+1) = κ(m+L). Again the chart is fixed up to L and m.

**Contrast [paper, from Lean facts].** The exactly classified native strip lies below
3C < ε₀ < ε₀·ω, so no two of its points form a proper row-2 pair. G31 charts are all row 2
and native charts none; neither matches an encoded code's mixture. **Answer: neither.**

### 1.3 Where the rank goes instead

The raw call tree of P has two order-preserving maps out of it.
- **enc:** term ↦ value (a hard wall), with ι(enc x) = rank x. This is the Mostowski collapse.
  It is canonical and continuous at E-calls.
- **top:** call ↦ certificate top. The top strictly decreases at *every* call, neutral ones
  included [Lean `ReflectionCompletion.cert_M`, `cert_dropLast`; `ranked_of_imageCert`]. It is
  chosen by Reflect: not a function of rank and not continuous.

In the dyadic algebra the rank enters only through f: 2^(f(P,m)) is at most the level of the
top [Lean `pow_output_le_F`]. Qi's Thm 2.25 reads the same inequality as a count of
critical points of the application algebra below the last cardinal [repo-paper, A-R03].

So **hard walls ↔ certificate tops (up to collapse), limit roots ↔ the supremum of the tops of
the E-children, and lh(root) ↔ the parent's top.** Whether this can be made exact is L3.

### 1.4 Worked examples

T_j = ε₀·(ω·j+1) (T_0 = 0), P = T_1 [Lean `T_eq`, `Bw`, `off`].

| | serial V(k,n) | A_n |
|---|---|---|
| U-term | `source ms n` (k wrapped `pEp` roots, then n top-level leaves) | a_n := child nil (rep n unitKids nil); a_0 = `pEp` |
| rank = κ-index of value | ε₀·k+n [Lean `valueIndex_serial`] | ε₀·ω^n: t(a_n) = ω^(ε₀+n) [paper, from `U.t`]; ι(A n) = ε₀·ω^n [Lean `valueIndex_An`] |
| least cover | blocks j<k: (T_j+ε₀, T_j+ε₀·ω, T_(j+1)); tail T_k+1, …, T_k+n [Lean `muCode_isLeast`] | (W_n, W_n+ε₀·ω, W_n+P, …, W_n+P+n), W_0 = ε₀, W_n = ε₀·ω^(n+1) [Lean `an_isLeast`, `W_succ_eq`] |
| ≤₁-minimal code points | T_j+ε₀ = κ_(ε₀(j+1)); each T_k+i | W_n only (κ-index ε₀·ω^n; a limit of hard walls for n ≥ 1) |
| hard walls in code | T_1, …, T_k, T_k+1, …, T_k+n | only the top, val n [Lean `lt_W_of_mem_lt_val`] |
| E-children | pEp's E(m) approximants, values cofinal in ε₀ | E_m(a_n) = 2^m serial copies of a_(n−1); for n = 1 this is V(2^m, 0), values T_(2^m) → ε₀·ω² = W_1 [paper, from `U.E`] |

HasValueU a_n (val n) follows at once from `hasValueU_iff`, `valueIndex_An` and `an_eq`
(A-R1053, A-R1055, A-R1045). It is not stated in Lean.

**G31 reading, serial.** V(1,0) is Qi's p_ep: six literal rows on points 0..7, rank ε₀
[Lean `raw_rank_pEp`]. Its chart is κ_0..κ_7, from a 7-iterable cardinal or a virtually
7-huge* one (height 6 under flat cuts). The code's root ε₀ and wall T_1 have no chart
counterpart, because κ_0..κ_7 form a single ≤₂-chain (Proposition A). The E(m)-children have
lengths growing in m and are realized at reflected carrier points below κ_7. *Their* tops play
the part of the hard walls below the root ε₀. For k ≥ 2 the tape is the `pat3` / A-R08
translation; I did not compute its length. The k+n walls correspond to n successor calls
V(k,n) → V(k,n−1) and k unit consumptions, and each of these lowers the top.

**G31 reading, A_n.** a_1 has a fixed length L_1. Its children V(2^m, 0) have unbounded length,
so they cannot use a_1's chart. They sit at reflected carrier points below κ_(L_1+1). The
≤₁-minimal *limit* root W_1 corresponds to the supremum of those reflected tops: a carrier
ordinal with no role in the chart.

## 2. Q2: analogues of the κ-enumeration

**(a) Finite iterations of one normal measure U on κ.** [lit, Kunen's iterated ultrapowers,
from memory; standard] κ_n = j_(0,n)(κ) and W_(n+1) = j_(n,n+1)(W_n), so the iteration *is* the
self-square chain W_(n+1) = W_n·W_n computed in M_n, with crit(W_n·W_n) = W_n(crit W_n).
U ∉ Ult(V,U) [lit], so any word that needs an earlier measure inside a later iterate (e.g.
W_1·W_0) is undefined. [paper] The critical set of all defined words is therefore the orbit.
- Enumeration: n ↦ κ_n (index = stage; continuous at limit stages of transfinite iterations).
- Critical points below κ_n: n.
- Proposition A applies to each j_(i,k), so the orbit is one ≤₂-chain.

This is G31's actual input (powerset-free §2). [reading] Candidate A's rank-existence proof
reads only the *length* m = L+1 of the moving structure.

**(b) o(κ) = 2, U_0 ◁ U_1.** U_0 ∈ Ult(V, U_1) [lit, definition of the Mitchell order]. In
M_1 = Ult(V, U_1), κ is still measurable, so U_0 can act at κ again:
κ < j^(M_1)_(U_0)(κ) < κ_1 = j_(U_1)(κ) [paper; standard j_U(κ) < (2^κ)^+ bound]. Repeating
this fills a gap of the order-1 orbit with a finite order-0 orbit.
- Enumeration [paper, heuristic]: positions (gap a, step b) ↦ ω·a + b, order type ω².
- Normal iterations of length ω² match this. They use order 1 exactly at the limit stages ω·a
  and order 0 elsewhere. This is the shape of Magidor's club of order type ω^α from o(κ) = α
  [lit, Magidor 1978, from memory]. The reading of Magidor sequences as iteration critical
  points is folklore/Mitchell [from memory, unverified].
- Parallel [conj., heuristic only]: R₂'s limit clause, where a strict limit of hard walls is
  ≤₁-minimal (`limit_min1`), mirrors the use of the higher-order measure at limit stages.
- **Difference from I3 [paper]:** the insertions are a *choice* of iteration. Closure under
  application does not force them, so nothing here forces a count. Qi's lining inequality
  (2^f ≤ count) has no analogue for measures of any order: in (a) and (b) the count below
  κ_n is n plus whatever one chooses to insert.

**(c) u_(n+1) = u_n·u_n (Dot's route).** crit u_(n+1) = u_n(crit u_n) [Lean `crit_uWord`,
`kappa_strictMono`]. In the leveled tables the n-th orbit point is critical index
sig H (uL n) [Lean `kappa_eq_F`]. By Laver/Dougherty [lit, from memory; A-R1003] the algebra
*forces* F(n) critical points below κ_n.
- *(c1) Finite layer:* the analogue is the full forced critical sequence γ_k of the generated
  algebra, with the orbit at positions F(n).
- *(c2) Transfinite layer:* same-cap descent is a numeric order on keys
  [Lean `sameCapLess_iff`]; depth strictly increases under promotion [Lean `depthMap_lt`];
  cap order ⟺ bands [Lean `capLT_wf_iff_bands`]; the block ⟺ an ordinal depth chart ρ
  [Lean `block_iff_realization`]; ρ is a Laver–Steel rank at limit caps
  [Lean `general_rank_of_F_and_limit`]. At bounded stage everything is finite (A-R1068), so
  ordinals appear only in the direct limit, conjecturally the ω-th iterate of u₂ (A-R1067).
- Analogy with the κ-index law [conj.]: `depthMap_lt` ↔ `lh_strictMono`; limit caps ↔
  `limit_min1` at σ; Laver–Steel rank at a limit cap ↔ ν = lh(σ).

| structure | enumeration | critical points below n-th orbit point | forced? | used by Candidate A for |
|---|---|---|---|---|
| (a) one measure | orbit κ_n | n | — | rank existence (G31) |
| (b) o(κ)=2 | (a,b) ↦ ω·a+b | n + chosen insertions | no | nothing yet |
| (c) I3 self-square | γ_k, orbit at F(n) | F(n) | yes | numeric lower bounds (`pow_output_le_F`) |

[reading] So Candidate A takes rank existence from (a) and numeric growth from (c). No result
yet takes an *ordinal* from a moving structure. The lemmas below target the three places
where one could.

## 3. Candidate lemmas

None of them translates Candidate A into a new formalism. Each is a statement about existing
Candidate A objects.

**L1. Hardy visibility (I3 algebra; components 8, 12).**
*Statement.* Let x : U3, Top x, m > 0, and suppose `QiEvaluator.Computes (pat3 x) m v`. Then
H_(t3 x)(m) ≤ v, where H is the Hardy hierarchy for a fixed system of fundamental sequences
below `veblen ω 0` with the Bachmann property.
*Corollary,* with `pow_output_le_F`: for every `H : Leveled`,
2^(H_(t3 x)(m)) ≤ sig H (uL (m + (pat3 x).length)). By `raw_rank3_range` every α < φ(ω,0)
occurs.
*Meaning.* Under total F (I3), the rank of a tape becomes the growth rate of the *forced*
critical points of the moving algebra. Qi did this below ε₀ (Thm 1.1, Lemma 3.22, read in A-R01
and A-R03). L1 would reach φ(ω,0) [conj. that it holds]. This is a step on A-R06's route.
*Plan.*
- Part A: define H^E along `E3` (zero: m; successor: H^E(del, m+1); limit: H^E(E3 m x, m)).
  Prove f ≥ H^E by induction using `E_pat3`, `M_pat3`, `raw_of_U3`. Expected to be routine.
- Part B: H^E_x ≥ H_(t3 x). This needs t3(E3 m x) ≥ (t3 x)[m] in the ≺_m sense.
*Halting.* Either both parts are proved for all Top x, or Part B is proved below ε₀·ω^ω (the
serial and A_n shapes) and the first U3 constructor (`unit`/J or `tr`/`Hier`) where the ≺_m
comparison fails is named, with a two-term witness. No numerical evaluation of f.

**L2. Moving-order rank dominates Candidate A rank (component 12, moving gap).**
*Statement.* Let `H : Leveled`, `S : State H`, `R : Realized S P` and `a : Acc Below S`
(`AppMovingRawLift`). Then `HasRankRaw P α → α ≤ a.rank` (Mathlib `Acc.rank`).
*Proof route.* Induction on a with `lift_raw`. Neutral raw steps (del, M) need only weak
monotonicity of HasRankRaw along `rawStep`; the successor clause gives +1 and the limit clause
gives a sup.
*Meaning.* `Below` is the stage-moving order defined by actual application in the canonical
algebra. If it is well-founded (the open block; reduced to SameCapBlock, ValBlock or
LimitLaverSteel in A-R1068/1070/1072), its height on realized roots is ≥ every Candidate A
rank: ≥ ε₀ for p_ep [`raw_rank_pEp`] and ≥ φ(k+1,0) for `pat3 (theta k)` [`raw_rank_theta`].
This would be the first theorem whose conclusion is an ordinal lower bound for an order
generated by a moving algebra.
*Stretch.* Bound `a.rank` by the band order composed with `OrdinalDepthRealization.chart`. That
gives α ≤ (an explicit ordinal function of the Laver–Steel rank ρ).
*Halting.* The main inequality compiles, or the raw clause where HasRankRaw fails to be
monotone along `rawStep` is reported (that would itself be a finding). Attempt the stretch only
if it is direct.

**L3. Least-top enumeration for image certificates (components 3, 7; the G31 side).**
*Statement.* For `S : ImageSys Ω` with `[WellFoundedLT Ω]`, let
lt_S P := min {θ (P.length+1) | Cert S.toSys P θ}.
- (a) If P is valid and certified and `rawStep P j = some Q`, then Q is certified and
  lt_S Q < lt_S P. This repackages `cert_M`, `cert_dropLast` and the E and successor cases of
  `acc_of_chainCert`.
- (b) If HasRankRaw P α and β < α, then some raw descendant of P has rank exactly β. Hence
  τ_S(ξ) := min {lt_S P | Valid P, HasRankRaw P ξ} is strictly increasing on attained ranks.
- (c) Decide whether τ_S(ω) is the least lt_S-value above sup_n τ_S(n), on one Lean instance.
*Meaning.* τ_S is ξ ↦ lh(κ_ξ) with certificate tops in place of hard walls. For G31's virtual
ImageSys (repo-paper §2), (a) and (b) transfer on paper. So Candidate A rank indexes a strictly
increasing family of least caps of pinned virtual elementary maps: an enumeration in the
moving region. (c) asks whether that enumeration is order-type continuous, as the κ-index law
is at limits (`limit_next_value`).
*Halting.* Prove (a) and (b) in Lean. Decide (c) on an ImageSys instance that certifies
`succPat n` for all n (`rank_succPat`) and one valid rank-ω pattern; candidates are the native
starters or the `CleanTwoLeafZFC` system, after checking that they are ImageSys instances. If
no such instance exists, or its least tops leave the exactly classified fragment, stop after
(a) and (b) and report which.

## 4. Not done, and caveats

- No Lean was written or built; theorem names are from the notes and greps.
- Proposition A's definability and absoluteness step is standard but unchecked here,
  including the pad size.
- The R₂ status of κ_0 (whether it is ≤₁-minimal, and its κ-index) is not decided. Wilken 2021
  "beyond the core" may settle it; I did not read it.
- [lit] items are from memory: Kunen; U ∉ Ult(V,U); Magidor's ω^α club; Laver's γ_k and F;
  Laver–Steel; Hardy domination of provably total functions (Buchholz–Wainer). Check each
  before citing.
- For V(k,n) with k ≥ 2 and for a_n, the U-term → tape step uses `pat3` only if these are Top U3
  terms (not checked); otherwise it rests on A-R08 Lemma M (paper).
- The (b) enumeration and every analogy marked [conj.] are heuristics, not results.
