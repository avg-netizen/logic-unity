# Region U, eleventh climb: new names are not enough, they must last (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [sketch]. *Place* = the least point that reaches everything; BH = the Bachmann–Howard ordinal; ℓ(x) = the greatest point that x reaches. A rule is z = y + lab(x, y) for y in a class of powers of ω, x < y, lab(x, y) ≤ x; b is a *code* of a at y if lab(b, y) = a.

**Answer.** The criterion N fails in both directions, even in its strongest form. There is a rule for which N holds beyond every point below the place, and the place is far below BH. The reason is general: N looks at one reach only, and a rule may show all labels in one reach and forget them in the next. What does suffice is that codes are seen *for ever* and keep their label [Lean]. But this is a statement about many far points at once.

## 1. The definition

> **N(x)** (strong form). There is one y ≥ x such that for every a < x some code b < x of a is seen at y, and x reaches y + a. The label of a code does not depend on y as long as it is seen.

Weaker forms (different y for different a; codes b ≥ x allowed; labels that change with y) are easier to satisfy, so a counterexample for the strong form refutes them all.

| Rule | N | Place |
|---|---|---|
| fixed stretch σ (labels only < σ) | only for x ≤ σ | ε-number |
| B_D (`NOTE-9.md`) | no: only labels of the last block are shown | ≤ ε₁ |
| M; y + x; sums | beyond every point | BH; κ*; κ* |
| M_D, short or long blocks | beyond every point (limits of D, labels of sort 0) | BH or more |
| **F, section 2** | **beyond every point** | **≤ ε_{ε_{ω·2+1}}** |
| **order with one marked class, section 4** | **never for x > 2** | **> BH** |

Without F the table would look like a criterion.

## 2. The counterexample: M that forgets

Let E be the class of ε-numbers.

> **Rule F.** p(c·2 + r, y) = y + r for powers c < y and r < c, *if no ε-number lies strictly between c·2 + r and y*. Otherwise p(x, y) = y, except for a mark: p(1, g) = g + 1 if g is a limit of ε-numbers.

(1 is no code, as codes are ≥ 2.) So F is M with a window: a code is seen up to and including the next ε-number, and never again.

> **Theorem 1** [hand]. (a) N(x) holds for every x = ε_{μ+1}, with y = x. (b) The place for F is at most ε_{ε_{ω·2+1}}, and it is a limit of ε-numbers. So N holds beyond every point below the place, and the place is below BH.

*Proof of (a).* Let e = ε_μ, x = ε_{μ+1}. Each a < x has a code c·2 + a with e < c < x, seen at x. For powers y = ω^{θ+ω^κ} with e < y < x the usual argument gives: y reaches y + κ and no further. For the copies, a set in [y, y + κ) that uses labels s < κ is moved to y′ = ω^{θ+ξ}, ξ < ω^κ with last exponent large enough; the codes are below y and can be taken as parameters, all of them seen at y and at y′, as both lie in the window. Now x is a limit of such y for every κ < x. So x reaches x + a for every a < x. ∎

*Proof of (b).*
1. *No point reaches far.* Points inside (e, x) do not pass the next power after their loss, and x does not pass x·ω: take a code b with e < b < x. It is seen at x and not at x·ω. In a copy x′ < y″ below x, above b, it is seen at both. So x loses at x·ω at the latest.
2. *Blocks.* Put f_μ = ε_{ω·μ}. At a limit of ε-numbers no code is seen, since an ε-number lies between. So the rule joins no points of different blocks [f_μ, f_{μ+1}), except that 1 marks the points f_μ, μ > 0, which are exactly the limits of ε-numbers. The mark makes the block starts recognizable, as the block lemma asks.
3. *Tame points.* Take a finite set in a block and close it under Cantor normal forms. It uses finitely many ε-numbers < f_μ. Send them in their order to ε-numbers below ε_ω, keeping those that are already there; keep the ε-numbers of the block. This substitution keeps order, +, ω^x, so it keeps codes, labels, windows, and the reaches of (a) and 1, which are read off normal forms. No point goes up. So each block has the same tame points: terms over fewer than ω·2 ε-numbers. Their type is at most ε_{ω·2}.
4. *End.* The block lemma of `../L/NOTE-7.md`, section 1, with D = the next ε-number after ε_{ω·2}: the point f_D = ε_{ω·D} = ε_D reaches everything.
5. *Limit.* By 1, a point that reaches everything is neither inside a block (e, x) nor the next ε-number after another one. So the place is a limit of ε-numbers, and by (a) N holds beyond every point below it. ∎

**The pattern.** Give a rule a memory that ends at the next point of a class E. What a point sees within its own reach stays as it was, in particular each condition of the kind "x reaches a value for each a < x". But no label ties two reaches that are far apart, so all blocks look alike, and the place is only some ε-numbers above the length of one block. So I do not expect a criterion among the conditions that speak about one reach at a time. This is a heuristic; refuted by examples are D, T and N.

## 3. What suffices: codes that last [Lean]

> **`persistent`** (`RoadFoothillsPersist`). Let y run through a class E of powers of ω, and let lab(x, y) ≤ x depend on y in any way. Suppose there are codes cd(v), for v = 0 and for limits v of E beyond cd(0), with v ≤ cd(v) < the next limit of E, and that **each cd(v) shows the same label at every later y in E**, larger labels for larger v. Suppose that points of E that reach everything occur beyond every bound. Then below each α ∈ E beyond cd(0) that reaches everything there are values for all closed terms of one collapse, strictly increasing.

That these terms have the order type BH is by hand, as for `label_rule`. So this is the answer to "what does `label_rule` need besides labels beyond every bound that are seen for ever":
- *Nothing is needed at other x.* All other labels may depend on y, come and go, or be tied.
- *The proof needs that the label of a code does not change with y.* I expect a rule that shows all labels, but by codes in ever new orders, to have a small place [sketch].
- *The proof needs dense codes:* one between v and the next limit of E. I do not know whether this can be weakened.

**It is not necessary.** Take F with a class E whose first point e₁ is beyond BH. Below e₁ the rule is M, and there no point below BH reaches everything. So the place is ≥ BH, although no code lasts beyond the end of its block. For the rules "M with memory of length η" I expect: the place is ≥ BH exactly if η is [sketch]. So here strength is put in by hand, as the length of memory.

## 4. The other direction

"Place ≥ BH implies N" is false for a cheap reason: the place is a size. Take the order with one marked class D whose first point d lies beyond BH. The mark at d cannot be copied below d, so nothing below d reaches everything. The place is > BH, and there is no label except the mark. One would have to measure the *index* of the place among the blocks, as region T does. For uniform rules, given by normal forms, I know no counterexample to this direction, and no proof.

## 5. Types and decidability

- *N alone is harmless.* For the rules looked at, N(x) is a statement about the loss of x: "x reaches the end of the labels < x behind some y". So it is a colour that the run computes, like D, and the theory with <, ≤₁ and N should stay decidable where Lemma 1′ holds [sketch].
- *This is also the reason why it fails.* The run knows the types of one reach. That the same code is seen again far away is not in the types.
- *Persistence compares far points.* To say it one needs the rule itself, or at least "x and x′ lose at the label of the same code". Restricted to finite labels this is the relation ≈ of `NOTE-7.md`, section 4, which gives true arithmetic [there by hand for sums; for M sketch].

**The balance after three attempts.** What can be read off one reach (D, T, N) does not measure strength; with D the theory stays decidable [hand, on Lemma 1′], with N I expect it. What is known to suffice, codes that last, compares many far reaches. I have no proof that every criterion must be of the second kind.

## 6. What could be wrong

Theorem 1(b) uses that the substitution of ε-numbers keeps the reaches inside a block; for that the rule for the reach must be complete there, including the free zone behind y·2 and the exact point at which x = ε_{μ+1} loses between x·2 and x·ω. Only the uniformity is used, not the exact value. The mark at the limits is there because the block lemma asks for recognizable block starts; a first version of the rule did not have it. Lean covers section 3 only.

## 7. Next

1. **A uniform converse** (middle): for rules given by normal forms, does a place ≥ BH need codes that last? `soon` of region T [Lean] says that there a label is seen soon or again and again.
2. **The least memory** (middle): the exact place of M with memory η, for countable η below BH.
3. **Density of codes in `persistent`** (near).

## For the log

26 December 2026, foothills U, eleventh climb (lane F). **"Every a < x is the label of a value that x reaches" is no criterion for a collapse** [hand]: rule M with a memory that ends at the next ε-number satisfies it beyond every point below its place, which is at most ε_{ε_{ω·2+1}}. The converse fails for a rule with no labels but a mark. **Codes that are seen for ever with a fixed label suffice for one collapse, whatever the rule does otherwise** [Lean, `persistent`; order type of the terms by hand]; they are not necessary. Orders 2 and 3, labelled patterns, E and I not treated.
