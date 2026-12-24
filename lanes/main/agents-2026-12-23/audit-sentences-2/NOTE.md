# audit-sentences-2: second reading of `RoadWeakBaseSenClo` and `RoadWeakBaseSenNam`

24 December 2026, Claude (Opus 5.6), subagent. The author of the two modules is another agent of the same model. Most of the notions in the formulas (`rep_names`, `ClosedB`, `LeaB`, `CmpB`, `MulF`) are by the reader; so this reading tests the formulas, not the notions. The notions have a second reader in `sentences-2/NOTE.md`, section 4.

## 1. Result

**No error in the formulas, the `sat_…` and `tru_…` theorems or the derivability theorems.** One phrase on the pages is wrong, in three places (section 3): `shiftX` does not say that "the shift is unique". It says that two functions that give the same shift on all names agree on the order: the function is determined by its shift. That an increasing function gives at most one shift is another statement (`shf_uniq`), and it is not a part of `fullSent`.

## 2. What was checked

**Method.** The meaning of a sentence in a model is given by a theorem, so a slip in a variable index would show there. I wrote down the meanings again without copying them, with the short notions spelled out, and proved them equivalent to the truth of the sentences in every model: `full_again` (all eight new parts, with `levelSent` left as it is), `lea_again`, `cmp_again`, `mul_again` (`scratch/Again.lean`, compiles, three standard axioms) [Lean, scratch file].

| Sentence | Verdict |
|---|---|
| `closedX` | right; only for increasing tuples, as the words say |
| `hullX` | right; "no new seeds": each seed that is an entry of the copy is the first component of a term of a given name |
| `sameX` | right; two orders, which may differ |
| `setX` | right; the same set of entries gives the same tuple and the same datum |
| `occsX` | right |
| `goodX` | right; "good" is about increasing tuples of the order itself, for each length in the model |
| `shiftX` | right as a formula; the function need not be increasing and no order is assumed, so it says more than its docstring; the words on the pages are wrong |
| `fewX` | right; the bound is for the codes, for each n in the model, also nonstandard |
| `leaBX`, `cmpBX` | right; every well-order, every β, closed tuples; in `cmpBX` the set depends on the order and on β, as the pages now say |
| `mulX` | right; "infinite" means increasing tuples of every length in the model; the function is only restricted on names |
| `isigX`, `IS2` | right; one formula with a set parameter, and the scheme for ∃y ∀z θ, θ bounded, with parameters of both sorts (`is2_iff`, `is2_isig`) |

`lea_prv`, `cmp_prv`, `mul_prv` are equivalences derivable in RCA₀ with `collSent`, `isigSent`, `rangeSent` on the other side; `tru_collS`, `tru_range` were read in `audit-sentences`. The list of what `fullSent` does not contain, at the head of the module, is right.

## 3. Corrections

Each old text occurs once in its file (checked by script). The daggers and "not audited" go because of this reading.

**`ROADMAP.md`**

Old:
> least copies exactly along good orders, uniqueness of the shift, finitely many data of each size (`full_prv`) [Lean, not audited, N:sentences-2].

New:
> least copies exactly along good orders, a function on the order is determined by its shift, finitely many data of each size (`full_prv`) [Lean, second reader N:audit-sentences-2, N:sentences-2].

Old:
> definitions of the notions: second reader N:sentences-2; the sentences not audited]

New:
> definitions of the notions: second reader N:sentences-2; the sentences: second reader N:audit-sentences-2]

**`ROADMAP-DETAILS.md`**

Old:
> the closed set around a finite one has no new seeds, the shift is unique, least copies exist exactly along good orders;

New:
> the closed set around a finite one has no new seeds, a function on the order is determined by its shift, least copies exist exactly along good orders;

Old:
> [Lean, `RoadWeakBaseSenClo`, not audited, `lanes/main/agents-2026-12-23/sentences-2/NOTE.md`]

New:
> [Lean, `RoadWeakBaseSenClo`, `lanes/main/agents-2026-12-23/sentences-2/NOTE.md`, second reader `lanes/main/agents-2026-12-23/audit-sentences-2/NOTE.md`]

Old:
> [Lean, `RoadWeakBaseSenNam`, not audited]

New:
> [Lean, `RoadWeakBaseSenNam`, second reader `lanes/main/agents-2026-12-23/audit-sentences-2/NOTE.md`]

**`lanes/main/stage-3/EXPOSITION.md`**

Old:
> and that the shift is unique [`WeakBase.Syn.full_prv`†]

New:
> and that a function on the order is determined by the shift that it gives [`WeakBase.Syn.full_prv`]

Old:
> [`WeakBase.Syn.mul_prv`†, `WeakBase.Syn.lea_prv`†, `WeakBase.Syn.cmp_prv`†]

New:
> [`WeakBase.Syn.mul_prv`, `WeakBase.Syn.lea_prv`, `WeakBase.Syn.cmp_prv`]
