# Foothills L: resemblance of order 1 over other bases

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l`. Proofs: `NOTE.md`, `NOTE-2.md`, `NOTE-3.md`, `NOTE-4.md`, `NOTE-5.md`, `NOTE-6.md`, `NOTE-7.md`, `RoadFoothillBase`, `RoadFoothillBaseJump`, `RoadFoothillBasePair`, `RoadFoothillBaseTower`, `RoadFoothillBaseShow`, `RoadFoothillBaseRegion`. Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated.

**Region.** A base is a structure B on the ordinals. α ≤₁ β means: every finite tuple below β has a copy below α that fixes its points below α, where copies keep order, the relations of B, and ≤₁ itself. Question: how does the base decide where the first pairs lie, and where the least α ≤₁ ∞ lies (∞: every β ≥ α)?

**Known**

| Base | Least α ≤₁ ∞ | Source |
|---|---|---|
| order alone | ε₀; closed formula for the greatest β with α ≤₁ β; the picture repeats after each multiple of ε₀ | Carlson 1999, as quoted by Wilken, arXiv 1710.01870, Prop. 1.1 |
| order, 0, + | the ordinal of Π¹₁-CA₀ | announced by Carlson 2001, proved by Wilken 2007, as quoted by Freund, arXiv 2012.10292 |
| constructors of a normal dilator D | "for each D some Ω ≤₁ D(Ω+1)" is equivalent to Π¹₁-comprehension | Freund, same paper, Thm. 1.1 |

Carlson's and Wilken's older papers were not read themselves. Coloured orders and single maps were not found in the few places looked at (three searches, two papers).

**Outposts**

| | Question | First test that can fail | State |
|---|---|---|---|
| **1** | What does α ≤₁ β say when nothing crosses the cut at α? | a parameter below α that matters | **done** [Lean]: only the finite pictures that come back beyond every point below α count |
| **2** | Stages against ≤₁: is the least α ≤₁ β the first stage below β? | a gap, as in region E | **done** [Lean]: yes, over every coloured order |
| **3** | Do finitely many colours cause a jump? | two colours that delay all pairs beyond ε₀ | **done** [hand]: no. ε₀ is the exact closure point for every number of colours |
| 4 | One map x ↦ ω^x: the least α ≤₁ ∞ | is it ε_{ε₀}, "ε₀ again, counted in fixed points"? | **done** [hand]: no, it is ε_{ε₁} (`NOTE-2.md`, section 4) |
| 5 | The smallest base with a jump: what does a relation z = p(x, y) add, where x < α ≤ y, z? | p(x, y) = T(y) + x with one normal function T | **done**: p strictly increasing in x, y ≤ p(x, y), gives a Bachmann–Howard collapse [Lean], so α is at least that ordinal [hand]. A p that forgets x gives no jump. For uniform p no third case [Lean] |
| 6 | Colourings of pairs by a finite semigroup | does 3 survive? | open; `par_of_additive` in region E is the tool |
| 7 | Are the finite pictures decidable for colourings given by a rule (a finite automaton, "multiple of ω^n")? | a colouring by a rule with an undecidable set of pictures | open |
| 8 | The least length θ_k(δ) that forces some α ≤₁ α+δ with k colours | δ = 1 | δ = 1 done: ω^k. The rest open |
| 9 | p that grows only weakly with x, e.g. y + h(x) | h bounded: is there still no jump? h unbounded: a collapse with fewer parameters? | **done**: h unbounded: at least the ordinal of Π¹₁-CA₀ [Lean + hand]; h bounded: no jump [hand] (`NOTE-3.md`) |
| 10 | Upper bound for y + x with y = ω^ρ only: is it the ordinal of Π¹₁-CA₀, as for full addition? | does ≤₁ over the restriction give more than one collapse? | **done**: yes, the same place. Not lower: `tower` [Lean] and a translation [hand]; not higher: classes K_m with names for all points [hand, no second reader] (`NOTE-4.md`) |
| 11 | Other normal functions g for ω^x, or two maps: is the place always "the next ε-number after the type of the box, counted in fixed points"? | g enumerating the ε-numbers | open |
| 12 | y + x with x < y·ω: does the predicate "power of ω" change ≤₁ over (0, +)? | a power of ω that is copied to a sum | **done**: over this relation ≤₁ is that of (0, +, powers of ω) [hand], and the place is the ordinal of Π¹₁-CA₀, too [hand, no second reader] (`NOTE-4.md`) |
| 13 | p for which *cls* fails: new values at x for some y only | p(x, y) = y + min(x, k(y)) with k growing slowly | **done** [Lean]: k unbounded is enough, and the points that show new values need not be ≤₁ ∞ (`tower_show`, `cut_show`; `NOTE-5.md`, section 1) |
| 14 | Does the upper bound of `NOTE-4.md` hold for every p given by a rule that does not depend on the place, e.g. y + h(x) with a simple unbounded h? | h = the greatest limit ≤ x | partly done (`NOTE-5.md`): for y + x over closed classes E of powers with small gaps, yes [hand]; with large gaps the place lies above the gaps. New values shown only nearby: the place can be ≤ ε₀ [hand]. Weakly growing h: open |
| 15 | Uniform rules of kind (II), where only data cross at limit points of E: is the place always small after the data? | p(x, y) = y + x if no ε-number lies in (x, y], else y | **done**: no. A block may contain a longer and longer piece of y + x; then the place is at least the ordinal of Π¹₁-CA₀ [Lean + hand] (`NOTE-6.md`, section 2). In the example with ε-numbers no power z reaches z·2 [hand]; its place is ≤ ε_{ε₂} [hand, sketch] (`NOTE-7.md`, section 1) |
| 16 | Uniform rules of kind (I) without *cls*: two kinds of y that show different things | y + x for some powers y, y + (greatest limit ≤ x) for others | open |
| 17 | Rules that do not grow with x | y + (last summand of x) | half done: not lower than the ordinal of Π¹₁-CA₀; growth is needed on marked points only (`tower_on`) [Lean + hand]. Upper bound open: lowering fails |
| 18 | E the powers of ω, P read off from normal forms: is the place either small or at least the ordinal of Π¹₁-CA₀? | a rule without a crossing that can move away: an upper bound | **done**: no. For y + r at x = c·2 + r, and y at other x, the place is the Bachmann–Howard ordinal [hand, no second reader]; if all labels t(x) in y + t(x) are finite, it is ≤ ε₁ [hand] (`NOTE-7.md`) |
| 20 | y + t(x), t read off the normal form: which places occur? Labels tied to positions through n steps only: ϑ₀(ε_{Ω_n+1})? | an example for n = 2 | open |
| 19 | Local addition over a class E, y + x if no point of E lies in (x, y]: which nested terms occur, by the length of the blocks compared with their start? | the first E for which some z reaches z·2 | open; ε-numbers: none does [hand] |

Ranking of the open ones: 20, 17 (upper half), 19, 16, 14 (weak growth), 11, 6, 7, 8.

**Killed.** *"A rule read off normal forms has a small place or at least the ordinal of Π¹₁-CA₀."* False (`NOTE-7.md`, section 3).

*"If only data cross at limit points of E, the place is the next ε-number after the data."* False (`NOTE-6.md`, section 2).

*"If p shows new values beyond every point, the place is at least the ordinal of Π¹₁-CA₀."* False if each value is shown only nearby (`NOTE-5.md`, section 3).

*"Over y + x, y = ω^ρ > x, a power z ≤₁ z·2 reaches z·ω."* False: the least such z does not reach z·2 + 2 (`NOTE-4.md`, section 1).

*"Over one map with fixed points e₀ < e₁ < …, e_λ ≤₁ e_η iff λ ≤₁ η in the pure order."* False: e_ω ≤₁ e_ω + 2 would need e_n ≤₁ e_n + 1 for some finite n. A block between two fixed points counts as a long interval, not as a point.

*"The test `Top` for finite systems (lane D) separates bases with and without a jump."* False: y + x with y = ω^ρ passes `Up` and `Top` and has the collapse.

## Closing table (26 December 2026, after seven climbs)

κ* = the ordinal of Π¹₁-CA₀; BH = Bachmann–Howard; y a power of ω unless said otherwise. No hand proof had a second reader from this lane.

| Rule | Place | Grade | Carried by |
|---|---|---|---|
| order alone | ε₀ | [literature] | Carlson 1999, as quoted |
| finitely many colours | closure point ε₀ | [Lean] + [hand] | `RoadFoothillBase`; `NOTE.md` |
| y + n in blocks of length ω² | ≤ ε₀ | [hand] | `NOTE-3.md`, 4; `NOTE-5.md`, 3 |
| y + h(x), h bounded | ≤ next ε-number after the data | [hand] | `NOTE-3.md`, 4 |
| y + t(x), t(x) finite, read off normal forms | ≤ ε₁ | [hand] | `NOTE-7.md`, 1 |
| the map x ↦ ω^x | ε_{ε₁} | [hand] | `NOTE-2.md`, 4 |
| y + x if no ε-number lies in (x, y], else y | ≤ ε_{ε₂} | [hand, sketch] | `NOTE-6.md`, 3; `NOTE-7.md`, 1 |
| **y + r at x = c·2 + r, else y** | **BH** | [hand] | `NOTE-7.md`, 3 |
| y + (x without its first summand) | ≥ κ* | [Lean + hand] | `tower_abs`; `NOTE-7.md`, 2 |
| y + (last summand of x) | ≥ κ* | [Lean + hand] | `tower_on`; `NOTE-6.md`, 4 |
| a copy of y + x below e in the block of e | ≥ κ* | [Lean + hand] | `region`, `lower`; `NOTE-6.md`, 2 |
| y + min(x, k(y)), k unbounded; y + h(x), h growing weakly, unbounded | ≥ κ* | [Lean + hand] | `tower_show`, `tower`; `NOTE-3.md`, 2 |
| y + x, also for y in a class E of powers with gaps up to the next ε-number | κ* | [Lean + hand] / [hand] for "≤" | `NOTE-4.md`; `NOTE-5.md`, 4 |
| (0, +) with "is a power of ω" | κ* | the same | `NOTE-4.md` |
| (0, +) | κ* | [literature] | Wilken 2007, as quoted; not read |

**What Lean carries:** all lower bounds up to "the closed terms of n nested collapses lie below α"; the last step, that these terms reach κ*, is by hand (`NOTE-3.md`, 2). **What hand proofs carry:** every upper bound, and both bounds for BH. The names of `NOTE-4.md`, section 3, with `NOTE-5.md`, 4.1–4.2, carry κ* from above; the lowering of labels in `NOTE-7.md`, 3.2, carries BH. These two should be read by somebody else before the results are used.

**The picture in one sentence.** The base only has to show something; how far it goes is decided by whether ≤₁ can tie what is shown to the place where it is.

**What I would open next**
1. *Near:* outpost 20. Labels that are tied to positions through n steps only. If each n occurs, the bases of this kind give the ordinals between BH and κ* step by step.
2. *Near:* the BH lower bound in Lean. It needs one collapse only and no nesting; the copying lemmas `Tower.copy`, `trans`, `region` are there.
3. *Farther:* the same distinction for Freund's bases from dilators (order 1): is there a dilator whose constructors, with one argument hidden, give one collapse only?
4. *Far:* outpost 7. Is the set of finite pictures over y + x decidable in a simple way from the names of `NOTE-4.md`? The names give an algorithm in principle; its cost is not known to me.
