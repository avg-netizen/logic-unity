# I-1 (Candidate A): the extension problem Ext for suitable facts in D⁺

2026-12-14 · Claude subagent (Lean and paper) · draft, not filed

**Status: halted at (c).** Ext for D⁺ is **not decided** either way. What
is PROVED in Lean is the exact form of the target. It comes in three
versions: a total legal graph, a strategy family, and a game with an
ordinal-trap dichotomy. It also gives a corrected Ext reduction, and Ext
splits into a successor clause whose answer is forced and a limit clause.
The open statement is given below as a Lean proposition.

Lean: `lean/LogicUnity/CrossRepo/SigmaPlusExt.lean` (634 lines). It builds
with `lake build LogicUnity.CrossRepo.SigmaPlusExt` (3,613 jobs). Every
reported theorem prints only `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`.

## 1. Partial Σ₁⁺ maps as graphs (PROVED, Lean)

`Legal R e c high G` for `G : Set (Ω × Ω)` has three parts. Every pair lies
in [0,e] × [0,c]. Rows among domain points go forward (`fwd`, on lists of
pairs). Every finite target set F pulls back by some `h`: h is
order-preserving on F, sends each range point in F to its preimage, and
pulls rows inside F back to rows. This is `PosMap` with the back clause
pinned only on the domain.

* `Legal.mono`: legality passes to subgraphs.
* `Legal.src_lt`, `Legal.func`, `Legal.inj`, `Legal.tgt_lt`: the back
  clause alone makes G the graph of an injective, strictly increasing
  function.
* `legal_sUnion`: the union of a nonempty chain of legal graphs is legal.
  So legality has finite character (via `gather`).
* `graph_legal`, `posMap_of_total`: total legal graphs are exactly Σ₁⁺ maps.

## 2. The reduction, made exact (PROVED, Lean)

Let `pinned a a₁ e e₁ c` be the graph of g₀: the identity below a, and
a ↦ e, a₁ ↦ e₁, e ↦ c.

* `fact_iff_total`: `Fact [a,a₁,e,e₁,c] 2` iff a<a₁<e<e₁<c and some total
  legal graph (high views, D⁺) contains g₀.
* `pinned_legal_of_fact`: a suitable fact makes g₀ legal.
* `fact_of_ext` (**sufficient**): if the chain holds, g₀ is legal and Ext
  holds, then the fact exists. Here Ext means that every legal G ⊇ g₀ with a
  least missing point x ≤ e has some y with G ∪ {(x,y)} legal. The proof
  uses Zorn through `total_iff_strategy`.
* `fact_iff_strategy` (**exact**): the fact holds iff the chain holds and
  some family W has these properties: g₀ ∈ W; every member is legal and
  contains g₀; W is closed under unions of nonempty chains; and every
  non-total member has a strictly larger member.

**Correction to A-R1012.** "suitable fact ⟺ g₀ legal ∧ Ext" holds only
in the direction ⟸. Ext quantifies over *all* legal extensions. A legal
extension that is a dead end (legal, with no total extension) refutes Ext
without refuting the fact. Necessity is not claimed. The exact forms are
`fact_iff_strategy` and the game below.

## 3. Game form and ordinal traps (PROVED, Lean)

`arena Fact e c true g₀` is an `Arena` from `ReflectionDiagramGame`.
Positions are graphs, a request is a source point x, and the answer y
gives G ∪ {(x,y)}. Requests above e change nothing. A position is legal
when it is `Legal` and contains g₀.

* `losing_not_total`: a losing position has no total legal extension.
* `not_fact_of_trap`: an `OrdinalTrap` marking g₀ refutes the suitable
  fact. **This holds for every e.** It is the exact form of outcome (b).
* `fact_iff_not_losing`, `fact_iff_no_trap`: when [0,e] is countable,
  the fact holds iff the chain holds and g₀ is not losing, iff no ordinal
  trap marks g₀. The proof plays `Supports.play` along an enumeration of
  [0,e] and takes the union of the chain. `losing_iff_trap` turns any
  `Obstruction` into an `OrdinalTrap` by well-founded rank.

For uncountable e the game decides only *virtual* existence (paper, the
same as G32 §1). `suitable_search_bound` places the search below s₀, but no
countable bound on s₀ is known. So the trap direction is exact for all
candidates, and the live direction is exact only for countable tops.

## 4. Successor requests are forced (PROVED, Lean)

* `Legal.succ_forced` (ordinals): if (u,v) and (u+1,w) are both in a
  legal graph, then w = v+1. The proof is the order part of `map_succ`, at
  the level of graphs.
* `ext_iff_succ_lim`: Ext ⟺ **ExtSucc** ∧ **ExtLim**.
  ExtSucc: at a least missing successor u+1, the *forced* answer v+1 is
  legal. ExtLim: at a least missing non-successor x (including 0),
  some answer is legal.
* `fact_of_succ_lim`: the chain, legal g₀, ExtSucc and ExtLim give the
  suitable fact.

So the challenger can only win through an infinitary type in one of two
ways. One is at a limit request. The other is through a successor whose
forced answer breaks the forward or back clause. In ExtSucc the h from G's
back sends v+1 to *some* point in (u, …), not necessarily to u+1, and
moving it there needs a row law of D⁺ that is not available.

## 5. Why neither (a) nor (b) is reached (paper)

* (a) requires that, at a limit x over D = [0,x) ∪ {a₁, e}, some y realize
  x's forward row type over D (an infinite set of D⁺ facts). That y must
  also have no target configuration that fails to pull back. Positive
  theories (A-R1012) and finite-depth nests (A-R1009) both control only
  finite fragments, and the gap example shows that finite control is not
  enough. No saturation property of D⁺ high views is proved here. Even the
  first successor request a+1 ↦ e+1 (ExtSucc at u = a) is open. It would
  give the five-entry core [a,a+1,e,e+1,c]/2, which is known only as a
  *consequence* of a suitable fact.
* (b) requires an explicit OrdinalTrap on graphs of D⁺, so an infinitary
  type below every candidate. The known invariants (ω^(ω+1) ∣ a,
  e+(e−a) ≤ c, theory constant on [a,c]) are all consequences of finite
  configurations. No candidate trap was found.
* Remark (paper, not a claim): if limit answers could be taken continuous,
  y = sup g[x], then succ_forced would determine the whole map. The map
  would be the translation a+ξ ↦ e+ξ (equality in `suitable_spacing`), and
  existence would reduce to checking one explicit map. No such continuity
  law is proved.

## 6. The open sub-lemma (c), as Lean statements

Exact positive target (countable top), stated with this file's names:

```lean
∃ a a₁ e e₁ c : Ordinal.{0}, (Set.Iic e).Countable ∧ Chain5 a a₁ e e₁ c ∧
  ¬ Losing (arena Fact e c true (pinned a a₁ e e₁ c)) (pinned a a₁ e e₁ c)
```

Sufficient positive split (any top):

```lean
∃ a a₁ e e₁ c : Ordinal.{0}, Chain5 a a₁ e e₁ c ∧
  Legal Fact e c true (pinned a a₁ e e₁ c) ∧
  ExtSucc Fact e c true (pinned a a₁ e e₁ c) ∧ ExtLim Fact e c true (pinned a a₁ e e₁ c)
```

Exact negative target (any top):

```lean
∀ a a₁ e e₁ c : Ordinal.{0}, Chain5 a a₁ e e₁ c →
  ∃ T : OrdinalTrap (arena Fact e c true (pinned a a₁ e e₁ c)), pinned a a₁ e e₁ c ∈ T.marked
```

The first unresolved instance is ExtSucc at u = a, i.e. whether
g₀ ∪ {(a+1, e+1)} is legal whenever g₀ is (CONJECTURE: undecided).
