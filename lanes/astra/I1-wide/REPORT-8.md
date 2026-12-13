# I1-wide, run 8

**`LateClosure Six` remains open.** The two run-7 tests both close
when the context lengths are bounded. Neither has been closed globally.
Agreement on an old external supplier is false for FixedCut. FreshCut
can have edges inside a single ranked history, where it is well-founded
independently of FixedCut.

The strongest result uses A-R790 in
[RelativeCuts](../../../lean/LogicUnity/Lanes/AstraA8/RelativeCuts.lean).

```lean
theorem relative_cuts (s : Six P) :
    Ranked P ↔ ∀ X, Under P X → Raw.case X=.M → Ranked X.dropLast → CutTests X

theorem relative_cuts_iff : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast → CutTests X
```

For one such X, every remaining context **extends X.dropLast and ends
strictly past X**. Its row at the old terminal position already has a
strictly smaller protected boundary budget. The output is under X and
outside `Under X.dropLast`. There are three well-foundedness tests on
this region, two with a fixed H and one with fresh H. None assumes
failure as an endpoint condition.

## FixedCut counterexample

[FixedDisagreement](../../../lean/LogicUnity/Lanes/AstraA8/FixedDisagreement.lean)
proves `Disagreement.different`. Use base and roots at 3 through 6,
then donor `[5,7,8]/1` and blocker `[3,4,5,6,8,9]/3` to form K.
Take the copy operators over K for the first and second last rows below.

```text
K ++ [[5,6,7,8,9,10]/2]
  → K ++ [[7,9,10]/1]
  → K ++ [[5,9,10]/1, [3,4,5,6,10,11]/3]
```

The first test input is K through 7, the second is all of K. Both
source prefixes end at 6. There is a single Switch and a full FixedCut.
The donor at 7 supplies the link and witnesses both Exposed predicates,
including all Light tests. Its **source 5 maps first to 7 and then to 5**.
The donor defeats Light at 7 and the blocker defeats Light at 5.
Both outputs are ranked. This refutes the proposed unconditional
restriction of the two renamings even for actual successive copies
and identical contexts. It gives no counterexample to accessibility.

## What can be projected

[CutRestriction](../../../lean/LogicUnity/Lanes/AstraA8/CutRestriction.lean)
splits a later failure at the image `y.op.out x.arg` of the first
argument over the later K. The split works on every FixedCut.

* If the restriction fails, `FixedCut.restrict` finds a Link from an
  old supplier in the **full** later test. The actual ranked prefix W
  before its failing row extends the later K by a Piece. An actual
  Trial produces W strictly below the original input.
* To descend with a **failed** test, `FixedCut.project` minimizes over
  descendants of the original input keeping the later H, K, support
  and renaming. The accept predicate is relaxed to allow the smaller
  arguments. Either a literal strict descendant gives a failed
  terminal test with an original supplier signature, or the last row
  of the original argument itself has a direct failing Link under the
  later map. In the strict case the minimizing witness may differ
  from the first Link.
* If the restriction succeeds, the added argument D is nonempty.
  Test D over that successful image with source prefix equal to the
  entire first input. The output remains exactly the failed output.
  There is a failing link from D with W extending the successful
  image. Its source may be in the first argument, since the new
  external boundary has moved.

The second case of the projection, a direct last-row failure, prevents
a general strict comparison. The successful restriction case also has
no strict bound on the added argument's input.

## FreshCut and the scope of one history

[FreshExample](../../../lean/LogicUnity/Lanes/AstraA8/FreshExample.lean)
proves `fresh_inside`. Take X to be W followed by `[11,12,13]/1`.
X is Six and transient and W is ranked. The example belongs to the
call- and prefix-closed class Six. W consists of base, roots at 3 and 4,
`[3,5,6]/1`, a root at 6, then the following rows.

```text
7   [3,6,7,8]/1
8   [5,7,8,9]/1
9   [3,5,7,8,9,10]/3
10  [3,7,10,11]/1
11  [5,10,11,12]/1
```

Write K for W through 9. The initial Checked test has argument row 7,
source prefix through 6 and target K. Its partial renaming sends 3 to
6 and 6 to 7, shifting names above 6 by 3. It is an arbitrary allowed
test. The next three tests are copies, at `[6,7,10,11]/1`,
`[3,5,10,11,12,13]/3` and `[11,12,13]/1`. The last link uses prefix
extraction. All three switches together witness FreshCut. Their four
contexts are K, K, W, W and the final tested interval starts at 11.
The third output has length 16 and the last has length 12. The example
does not require all outputs to be under X.

Thus the edge relation is nonempty even with one common history. Its
well-foundedness there follows immediately from increasing context
length bounded by X.length. No reduction to FixedCut is needed.
[HistoryCuts](../../../lean/LogicUnity/Lanes/AstraA8/HistoryCuts.lean)
proves the stronger `history_cuts` for Growth and both subrelations,
and `history_paid` for Under descendants of any base-containing
proper prefix. The issue with applying that observation globally is
that call closure allows the next context to extend beyond X. Ranking
the history does not put every later output under that history.

## Why a bounded K suffices even with fixed H

[CutBudget](../../../lean/LogicUnity/Lanes/AstraA8/CutBudget.lean)
uses `RawProtectedBoundary.boundary_budget`. An unranked output path
above ranked K must keep K through both calls and Below prefix
extractions. A drop to K or shorter would already be ranked. At index
K.length the budget therefore weakly decreases. If a switch keeps K,
its last edge has to be a crop. The linked W extends K and is a prefix
of the new K, since the zeroth repeat would be ranked. Hence W = K.
The call from W with one more row strictly lowers that budget. Earlier
edges in the switch need only weak decrease.

`bounded_cuts` combines the distance to the context length bound with
this budget. For a ranked output it uses `Checked.switch_iff` directly.
It never assumes that a prefix extraction from an unranked pattern
is a literal path. `Growth.escape` and `advancing_iff` show that
strictly increasing context lengths suffice in the global test.

## Separation of the remaining obligations

[FixedProfiles](../../../lean/LogicUnity/Lanes/AstraA8/FixedProfiles.lean),
[FixedSampling](../../../lean/LogicUnity/Lanes/AstraA8/FixedSampling.lean)
and [SeparatedCuts](../../../lean/LogicUnity/Lanes/AstraA8/SeparatedCuts.lean)
give the following global versions.

```lean
theorem fixed_iff :
    WellFounded FixedCut ↔ WellFounded Stationary ∧ ∀ i, WellFounded (MovingName i)

theorem separated_iff : LateClosure Six ↔ WellFounded Stationary ∧
    (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote
```

For the fixed tests, the external (source, head, stamp) set increases
inside one finite set, so sample after it stabilizes. Sample each
external name image either constantly or beyond the length of the
whole previous output. Context lengths are unbounded by `bounded_cuts`,
so they too can be sampled beyond that length. At a Switch endpoint
at most one name through H can map above H.length + 1. Repeats fix
those names, short copies have no late image and Six allows just one
late destination for a wide copy. This yields two cases.

1. **Stationary.** The maps agree on every name through H.
   `Stationary.insert` identifies the new image of the old argument
   as literal insertion into the old output just after K.
2. **MovingName i.** The same exceptional address i works throughout
   the sampled sequence. All other names through H agree. Its new
   image lies beyond the previous output. `MovingName.supplier` proves
   that a Link with a changed source/head pair must use i as source.
   The head then agrees or is tied to the source. The exceptional
   address need not occur in a supplier.

In either case `Spaced.origin` finds an original donor of the same
signature for every later external Link. This controls the signature,
not the entire intervening argument. **Remote** is FreshCut with H
ending beyond the entire old output. All three tests exclude the old
output from Under of the new K. These are subsequence comparisons.
Intervening edges need not have any of these extra properties.

For the relative version, `ranked_of_under` supplies the transient
frontier X with ranked strict prefix. Its M child is the output of
a Checked copy with that prefix as K. From a failed output take an
infinite Switch path, then use `switch_growth` and `bounded_cuts` to
pass beyond X. The first M call strictly lowers the old terminal
budget, and `Below.live` preserves that comparison at all later
unranked outputs. The retained row is now in their contexts.
`CutTests.stop` samples H and the name images as above inside this
same region. Conversely a ranked P pays every output under each such
X and makes the local tests well-founded.

## Conjecture and single next step

I expect Stationary to be the most tractable case. Literal insertion
at the old boundary is now proved, and a failure on the original
argument can only escape strict input descent by occurring directly
at its last row. Neither fact by itself ranks a changed context.

**Next step.** Prove a comparison for those direct last-row failures
under `Stationary.insert`. Track the first position at which the
later ranked K differs from the earlier output, using the boundary
budget there. The existing strict decrease uses a call at that
position. A proof must account for the case in which it has already
become protected inside a longer K. I have no argument that the
comparison persists across such changes of position.

## Verification

On `work/i1-recovery-20261212`, Lean 4.32.0-rc1 compiled all nine new
modules without Lean warnings. All 59 theorem names matched individual
`#print axioms` outputs. Only `propext`, `Classical.choice` and
`Quot.sound` occur. No proof placeholders or `native_decide` uses.
Both witnesses are literal Lean proofs. No bounded search, shared
gate, commit or push. The environment lookup reported pre-existing
local changes in Lake dependencies. I made no dependency edits.

Reproduce from the repository root with cached imports available.

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for n in FixedDisagreement FreshExample CutBudget HistoryCuts FixedProfiles FixedSampling SeparatedCuts CutRestriction RelativeCuts
do
  f="LogicUnity/Lanes/AstraA8/$n"
  lean "$f.lean" -o ".lake/build/lib/lean/$f.olean" || exit 1
done
```

## Exact theorem statements

The headers below are copied from the new modules with proofs omitted.
The linked files contain the local definitions and open namespaces.

### [FixedDisagreement](../../../lean/LogicUnity/Lanes/AstraA8/FixedDisagreement.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {x y : Checked}

theorem Checked.no_back (sub : x.input<+:y.input) :
    ¬TransGen (StepR rawStep) y.input x.input

theorem Checked.crop_switch {W : Pat} {t q : R}
    (l : Link x.op x.arg t W q) (hi : 3≤hd q)
    (a : Test (copyOp W q) (spanRows W q))
    (go : StepR rawStep ((copyOp W q).out (spanRows W q)) (W++[q]))
    (ctx : x.op.K<+:y.op.K)
    (cut : FromContext x y (copyOp W q) (spanRows W q))
    (sub : x.input<+:y.input) : Switch y x
namespace Disagreement

theorem different :
    ∃ x y : Checked, FixedCut y x ∧ Switch y x ∧
      x.op=copyOp tape first ∧ y.op=copyOp tape second ∧
      x.arg=[donor] ∧ y.arg=[donor,blocker] ∧
      Link x.op x.arg donor tape second ∧
      src donor≤x.op.H.length ∧ x.op.f (src donor)=7 ∧ y.op.f (src donor)=5 ∧
      A x.output ∧ A y.output
end Disagreement
end LogicUnity.Lanes.AstraA8.Transform
```

### [FreshExample](../../../lean/LogicUnity/Lanes/AstraA8/FreshExample.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {o : Op} {B C : Pat} {t : R}

theorem prefix_link (v : Test o (B++[t]++C)) (ext : src t≤o.H.length) (a : A (o.out B)) :
    Link o (B++[t]++C) t (o.out B) (mapRow o.f t)
namespace FreshExample

theorem ranked : Ranked K ∧ Ranked W

theorem first_test : Test initial [one]

theorem fresh_inside :
    Six (W++[u]) ∧ Raw.case (W++[u])=.M ∧ Ranked (W++[u]).dropLast ∧
    ∃ x a b y : Checked, Switch a x ∧ Switch b a ∧ Switch y b ∧ FreshCut y x ∧
      x.op.K=K ∧ a.op.K=K ∧ b.op.K=W ∧ y.op.K=W ∧ K<+:W ∧
      x.arg=[one] ∧ y.arg=[eleven] ∧ x.op.K.length=9 ∧ y.op.H.length=10 ∧
      b.output≠W++[u] ∧ ¬b.output<+:W ∧ ¬y.output<+:W
end FreshExample
end LogicUnity.Lanes.AstraA8.Transform
```

### [CutBudget](../../../lean/LogicUnity/Lanes/AstraA8/CutBudget.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q K : Pat} {x y z : Checked}

theorem Below.six (s : Six P) (d : Below P Q) : Six Q

theorem Below.live (s : Six P) (p : K<+:P) (a : A K) (d : Below P Q) (n : ¬A Q) :
    Six Q ∧ K<+:Q ∧ K.length<Q.length ∧
    Weak (atBudget Q K.length) (atBudget P K.length)

theorem CutEdge.below (e : CutEdge y x) : Below x.output y.output

theorem CutEdge.budget (e : CutEdge y x) (bad : ¬A y.output)
    (le : y.op.K.length≤x.op.K.length) (nd : ¬TransGen (StepR rawStep) y.input x.input) :
    ¬A x.output ∧ Less y.liveBudget x.liveBudget

theorem Switch.budget (e : Switch y x) (bad : ¬A y.output)
    (le : y.op.K.length≤x.op.K.length) :
    ¬A x.output ∧ Less y.liveBudget x.liveBudget

theorem Growth.budget (e : Growth y x) (bad : ¬A y.output)
    (le : y.op.K.length≤x.op.K.length) : Less y.liveBudget x.liveBudget

theorem Checked.bad_output (bad : ¬Acc Growth x) : ¬A x.output

theorem Growth.escape (b : ¬Acc Growth x) :
    ∃ y, Growth y x ∧ ¬Acc Growth y ∧ x.op.K.length<y.op.K.length

theorem advancing_iff : LateClosure Six ↔ WellFounded Advancing
end LogicUnity.Lanes.AstraA8.Transform
```

### [HistoryCuts](../../../lean/LogicUnity/Lanes/AstraA8/HistoryCuts.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P X : Pat} {x y : Checked} {R : Checked → Checked → Prop}

theorem bounded_cuts (sub : ∀ {x y}, R y x → Growth y x) (n : ℕ)
    (cap : ∀ {x y}, R y x → y.op.K.length≤n) : WellFounded R

theorem history_cuts (X : Pat) :
    WellFounded (Within X Growth) ∧ WellFounded (Within X FixedCut) ∧
      WellFounded (Within X FreshCut)

theorem history_paid (s : Six X) (a : Ranked X.dropLast) (b : base<+:P)
    (h : P<+:X.dropLast) {Y : Pat} (d : Under P Y) : Ranked Y

theorem Checked.history_escape (s : Six X) (a : Ranked X.dropLast)
    (baseX : base<+:X.dropLast) (b : ¬Acc Growth x) : ¬Under X.dropLast x.output
end LogicUnity.Lanes.AstraA8.Transform
```

### [FixedProfiles](../../../lean/LogicUnity/Lanes/AstraA8/FixedProfiles.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {x y z : Checked}

theorem mem_profile {p b : ℕ} {s : Stamp} :
    (p,b,s)∈x.profile ↔
    ∃ t∈x.arg, src t≤x.op.H.length ∧ src t=p ∧ hd t=b ∧ stamp t=s

theorem rowsUpTo_mem {n j : ℕ} {l : Row} (len : l.length≤j) (bd : ∀ i∈l,i≤n) :
    l∈rowsUpTo n j

theorem Checked.profile_bound (x : Checked) : x.profile ⊆ signatures x.op.H.length

theorem FixedCut.trans (d : FixedCut z y) (e : FixedCut y x) : FixedCut z x

theorem FixedCut.sub (e : FixedCut y x) : x.profile⊆y.profile

theorem Switch.singleLate (e : Switch y x) : SingleLate y

theorem Growth.singleLate (e : Growth y x) : SingleLate y
end LogicUnity.Lanes.AstraA8.Transform
```

### [FixedSampling](../../../lean/LogicUnity/Lanes/AstraA8/FixedSampling.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform

theorem sample_one (v cap : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ Sampled (v ∘ g) (cap ∘ g)

theorem sample_many (v : ℕ → ℕ → ℕ) (cap : ℕ → ℕ) (n : ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i<n, Sampled (v i ∘ g) (cap ∘ g)
variable {w : ℕ → Checked}

theorem fixed_chain (h : ∀ n, FixedCut (w (n+1)) (w n)) {i j : ℕ} (l : i<j) :
    FixedCut (w j) (w i)

theorem fixed_head (h : ∀ n, FixedCut (w (n+1)) (w n)) (i : ℕ) :
    (w i).op.H=(w 0).op.H

theorem fixed_stable (h : ∀ n, FixedCut (w (n+1)) (w n)) :
    ∃ m, ∀ j, m≤j → (w j).profile=(w m).profile

theorem fixed_unbounded (h : ∀ n, FixedCut (w (n+1)) (w n)) (k : ℕ) :
    ∃ n, k<(w n).op.K.length
end LogicUnity.Lanes.AstraA8.Transform
```

### [SeparatedCuts](../../../lean/LogicUnity/Lanes/AstraA8/SeparatedCuts.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {x y : Checked} {w : ℕ → Checked}

theorem Checked.out_len (x : Checked) : x.output.length=x.op.K.length+x.arg.length

theorem Checked.outside (b : ¬Acc Growth x) (y : Checked) : ¬Under y.op.K x.output

theorem fixed_outside (h : ∀ n, FixedCut (w (n+1)) (w n)) (i : ℕ) (y : Checked) :
    ¬Under y.op.K (w i).output

theorem fixed_sample (h : ∀ n, FixedCut (w (n+1)) (w n)) :
    ∃ v : ℕ → Checked, (∀ n, ∃ k, v n=w k) ∧ (∀ n, Spaced (v (n+1)) (v n)) ∧
      (∀ i, i≤(v 0).op.H.length →
        Sampled (fun n=>(v n).op.f i) (fun n=>(v n).output.length))

theorem spaced_choice (h : ∀ n, Spaced (w (n+1)) (w n))
    (s : ∀ i, i≤(w 0).op.H.length →
      Sampled (fun n=>(w n).op.f i) (fun n=>(w n).output.length)) :
    (∀ n, Stationary (w (n+1)) (w n)) ∨
    ∃ i, ∀ n, MovingName i (w (n+2)) (w (n+1))

theorem fixed_iff :
    WellFounded FixedCut ↔ WellFounded Stationary ∧ ∀ i, WellFounded (MovingName i)

theorem separated_iff : LateClosure Six ↔ WellFounded Stationary ∧
    (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote
end LogicUnity.Lanes.AstraA8.Transform
```

### [CutRestriction](../../../lean/LogicUnity/Lanes/AstraA8/CutRestriction.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {x y : Checked} {o : Op} {B D W : Pat} {t q : R}

theorem Spaced.origin (e : Spaced y x) (l : Link y.op y.arg t W q) :
    ∃ r∈x.arg, src r≤x.op.H.length ∧ src r=src t ∧ hd r=hd t ∧ stamp r=stamp t ∧
      src q=y.op.f (src r) ∧ hd q=y.op.f (hd r)

theorem Stationary.insert (e : Stationary y x) :
    Insert (x.op.K.length+1) x.output (y.op.K.length-x.op.K.length) (y.op.out x.arg)

theorem test_restrict (v : Test o (B++D)) (s : Six (o.out (B++D))) :
    Test (restrictOp o) B ∧ Six (o.out B)

theorem restrict_link (v : Test o (B++D)) (l : Link (restrictOp o) B t W q) :
    Link o (B++D) t W q

theorem test_after (v : Test o (B++D)) (a : A (o.out B)) :
    Test (afterOp o B) D ∧ (afterOp o B).out D=o.out (B++D)

theorem FixedCut.restrict (e : FixedCut y x) (bad : ¬A y.output) :
    (¬A (y.op.out x.arg) ∧
      ∃ t∈x.arg, ∃ W q V, Link y.op y.arg t W q ∧ Failure W q ∧
        W=y.op.K++V ∧ Piece x.input y.op.K.length V ∧
        ∃ a, Trial x.input y.op.K V a) ∨
    (A (y.op.out x.arg) ∧
      ∃ D, y.arg=x.arg++D ∧ D≠[] ∧
        let a := afterOp y.op x.arg
        Test a D ∧ a.H=x.input ∧ a.out D=y.output ∧
        ∃ t∈D, ∃ W q, Link a D t W q ∧ Failure W q ∧ y.op.out x.arg<+:W)

theorem MovingName.supplier {i : ℕ} (e : MovingName i y x)
    (l : Link y.op y.arg t W q) :
    (src q=x.op.f (src t) ∧ hd q=x.op.f (hd t)) ∨
    (src t=i ∧ x.output.length<src q ∧
      (hd q=x.op.f (hd t) ∨ hd t=src t))

theorem FixedCut.project (e : FixedCut y x) (bad : ¬A (y.op.out x.arg)) :
    (∃ B t, x.arg=B++[t] ∧ Link y.op y.arg t (y.op.out B) (mapRow y.op.f t) ∧
      Failure (y.op.out B) (mapRow y.op.f t)) ∨
    ∃ B t, Test (restrictOp y.op) (B++[t]) ∧
      TransGen (StepR rawStep) (y.op.H++(B++[t])) x.input ∧
      Origin x.arg t ∧ src t≤x.op.H.length ∧
      Failure (y.op.out B) (mapRow y.op.f t)
end LogicUnity.Lanes.AstraA8.Transform
```

### [RelativeCuts](../../../lean/LogicUnity/Lanes/AstraA8/RelativeCuts.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q X : Pat} {x y : Checked} {w : ℕ → Checked}

theorem below_under : Below P Q ↔ Under P Q

theorem Below.chain (a : Below X P) (b : Below P Q) : Below X Q

theorem Switch.below (e : Switch y x) : Below x.output y.output

theorem switch_subchain (h : ∀ n, Switch (w (n+1)) (w n)) {i j : ℕ} (l : i<j) :
    TransGen Switch (w j) (w i)

theorem switch_growth (h : ∀ n, Switch (w (n+1)) (w n)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, Growth (w (g (n+1))) (w (g n))

theorem growth_chain (h : ∀ n, Growth (w (n+1)) (w n)) {i j : ℕ} (l : i<j) :
    Growth (w j) (w i)

theorem CutTests.stop (t : CutTests X) (h : ∀ n, Growth (w (n+1)) (w n))
    (live : ∀ n, Past X (w n)) : False

theorem CutTests.pay (t : CutTests X) (s : Six X) (a : Ranked X.dropLast)
    (b : base<+:X.dropLast) (go : StepR rawStep x.output X)
    (eq : x.op.K=X.dropLast) : A x.output

theorem CutTests.close (t : CutTests X) (s : Six X) (m : Raw.case X=.M)
    (a : Ranked X.dropLast) : Ranked X

theorem relative_cuts (s : Six P) :
    Ranked P ↔ ∀ X, Under P X → Raw.case X=.M → Ranked X.dropLast → CutTests X

theorem relative_cuts_iff : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast → CutTests X
end LogicUnity.Lanes.AstraA8.Transform
```
