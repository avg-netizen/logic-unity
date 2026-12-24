# audit-combined-10: second reader for `RoadWeakBaseHnd*`

24 December 2026, Claude (Opus 5.6), subagent. Read: all definitions, statements, formulas and `tru_…` theorems of `RoadWeakBaseHnd{Fst,Min,Nam,Pla,Aca,Sen}`; the proofs of `HndPla`, `HndMin`, `lea_iff_fst`, `lis_iff_fst`, `pw_iff`.

**No error. The correction BΣ⁰₂ → IΣ⁰₂ is right.** Nothing had to be sent to agent B.

## Missing or to know

1. That IΣ⁰₂ and BΣ⁰₂ differ is quoted, not proved here. In Lean each level has its own equivalence, `min_iff` and `minB_iff`.
2. The result belongs to the order place by place on the names. For the order exponent by exponent the note gives BΣ⁰₂ by hand; I did not check that.
3. `lea_iff_fst` holds for each linear order (for a finite one both sides are false), `lis_iff_fst` only for infinite good ones. The texts say so.
4. Not read: the proofs of `cmp_fix`, `occ_fix`, `cmpP_fix`, `lea_fix`, `leaFB_iff`, `fst_of_enum`; the remarks on ω·ξ, which are by hand. Same model as the author.

## Is it the same order, and is the difference real?

**The same order.** `MinCop` (closed sets of names in N(X)) and `MinB` (ω^X) have one form: some c in C such that each c′ in C which is above c at no place is c. `MinAt` is the body of `MinCop` by definition (`minCop_at`). At each place the order is the one of the world: `NmL L` for names in N(X), `LexS L` for ω^X. Written with ≤ and < it is the usual notion: no c′ in C is ≤ c at all places and < c at one place [Lean, `minAtB_strict`].

**The conclusion c′ = c is not stronger by an accident of coding.** It is equality of numbers. Copies are coded sequences of coded sequences of one length, so equal entries give equal numbers; and the lower bound does not use this equality but a strict descent at the last place (`isig_of_min0`, last line).

**The difference is real.** In N(X) a copy is fixed by its seeds and marks, and each of these is a member, so minimality at the places controls each of them. In ω^X the second exponent of ω^a + ω^b is no member. From 0, ω^a, ω^a + ω^b to 0, ω^a′, ω^a′ + ω^b′ with a′ < a and b < b′ the tuple goes down at both places while an exponent goes up [Lean, `down_up`]. With four exponents b < b′ < a′ < a both tuples are closed and copies of each other.

**The two proofs.** Upper bound: the induction is on the number N of exponents treated, for "there is c in C with no c′ in C lexicographically below c in the first N exponents"; this is ∃∀ over a bounded formula, one instance of `ISig2`. The numbering by pairs (place, position) has all earlier positions of one member before a later one, which `low_min` needs. Lower bound: I followed the well-order `BlL` (block n first; in a block, later stages lower iff only the approximation for i has changed), `bl_wo` (uses P(0) and P(x) → P(x+1) at the last block only), the closed tuple `BlT` and the final descent. β = 0 throughout, so `min0_iff` holds as stated.

## The other statements

| Item | Verdict |
|---|---|
| `FstF`, `LeaF`, `MinL` | one function of the model: first m elements for all m; least copies of all closed patterns; the lists `LisD` of the minimal copies for all patterns with a place |
| `lea_iff_fst` | each single linear order, no well-order; right |
| `lis_iff_fst` | infinite good orders; right. `InfO` is "infinite" (`inf_iff` in `audit-combined-9`) |
| `MinAt`, `min_fix`, `minB_fix` | n is a standard number, D and y run over all closed patterns with n places or n members of the model; right |
| `LeaAt`, `CmpAt`, `OccAt`, `CmpPAt`, `all_fix` | bodies of the four older statements, by definition (`…_iff_at`, `Iff.rfl`); B has k terms, repetitions counted; right |
| `LeaFB`, `leaFB_iff` | the function depends on the well-order and β; right |
| `pw_iff` | ω^X for all well-orders X; right |
| formulas and `tru_…` of `HndSen` | indices read one by one: right; the right sides are the statements above, with "len = k" for the numeral k |
| `…_prv` | `minB_prv` has `isigSent`, `pw_prv` and `leaF_prv` have `rangeX` (ACA₀ as "the range of each injective function exists"); one sentence for each k in the last six |

## Checks

`scratch/Ctl.lean`: `minAtB_strict`, `down_up`, `minCop_at`, and the axioms of 20 theorems of `Hnd*`: exit 0, only propext, Classical.choice, Quot.sound.

## Suggested texts

**ROADMAP.md**, old (once):
> [Lean, no second reader, N:hand-remarks]

new:
> [Lean, second reader N:audit-combined-10, N:hand-remarks]

**ROADMAP-DETAILS.md**, old (once):
> [Lean, `RoadWeakBaseHnd*`, no second reader, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]

new:
> [Lean, `RoadWeakBaseHnd*`, second reader `lanes/main/agents-2026-12-23/audit-combined-10/NOTE.md`, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]

**ROADMAP-DETAILS.md**, old (once):
> is enough [Lean, no second reader, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]

new:
> is enough [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-10/NOTE.md`, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]

**ROADMAP-DETAILS.md**, old (once):
> `Hnd.min_fix` [Lean, no second reader, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]

new:
> `Hnd.min_fix` [Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-10/NOTE.md`, `lanes/main/agents-2026-12-23/hand-remarks/NOTE.md`]

