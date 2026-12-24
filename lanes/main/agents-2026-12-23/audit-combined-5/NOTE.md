# Combined audit, part 5: free letters, seen seeds, ordinal systems, ordinal parameters

23 December 2026, Claude lane (Opus 5.6), second reader. I wrote none of the four lanes. No module and not ROADMAP.md is changed. Grades as usual: [Lean, scratch] is in `scratch/` here, [hand] is argued only.

## 1. Result

**I found no wrong definition and no wrong theorem.** Two things in the texts are wrong as they stand, both on `ordinal-systems`; the other changes are missing hypotheses or loose words.

| Lane | Definitions | Sentences in ROADMAP.md |
|---|---|---|
| `ordinal-systems` | right | **wrong**: the names have "their own + and ·"; proved are + and the products by ω^(ω^j). **Weakness understated**: the list of minimal solutions, not only solvability, is computable from Büchi's theorem. Loose: "bound for solutions" |
| `ordinal-parameters` | right | the hypothesis α₀ < … < α_(n-1) is missing |
| `free-letters` | right | the hypothesis "there is a seed" is missing at `frl_shift_fails`; `fro_not_least` holds in more worlds than stated |
| `seen-seeds` | right | "the patterns see only the number of seeds" is true of `sds` only; those of `frl` do not see it either |

## 2. `ordinal-systems`

**Definitions.** `Atom.holds`, `Sol`, `MinSol` are the plain ones, over mathlib's `Ordinal`. A minimal solution is 0 at all numbers that are not variables of S (`minSol_lt`); this is harmless.

**Statements.** `minSol_iff`, `below_min`, `sols_primrec`, `pull_down`, `mul_def` say what the text says. Two remarks:

- `pull_down` gives below each solution one with values below ω^(ω^(J+1)). So the bound is for minimal solutions; solutions as such are unbounded. `bound_sharp` is about the class of all systems with j ≤ J: for each δ below the bound there is a solvable system all of whose solutions have a value ≥ δ. One system can have a smaller bound.
- `ord_mul` is about `mulN j`, the product by ω^(ω^j). The bridge has no theorem on the product of two names. The initial segment is ω^(ω^ω·(1+β)) for an order of type β (`ord_onto`).

**The step to Büchi's theorem** is right [hand]. "<" is definable from +; the quantifiers in `IsMul` are bounded by the values; by `pull_down` and `small` a system is solvable in the ordinals iff it is solvable below ω^(ω^ω). The source, opened in full text: Bès and Choffrut, arXiv 1803.01418, introduction, say that Büchi proved the weak monadic second-order theory of ⟨α; <⟩ decidable for every ordinal α, deduced the decidability of the elementary theory of ⟨2^α; +⟩, and that this gives it for ⟨ω^ξ; +⟩, every ξ. That is the case ξ = ω^ω needed here. I did not open Büchi's paper.

**The weakness is larger than stated** [hand]. The same theorem gives the list of minimal solutions:

1. the minimal solutions are finitely many (`minSol_iff`; also by a direct argument on well-partial orders) and lie below ω^(ω^ω);
2. each ordinal below ω^(ω^ω) is definable from +, by 1, sums and the products of `mul_def`;
3. so for a finite list M of names "all members of M are solutions, and every solution is above one of them" is a sentence that can be decided;
4. go through all finite lists until it is true, and keep the minimal members.

So computability of the list does not need the calculus. What the calculus adds is that the list is primitive recursive. Whether a direct proof gives this too was not looked at.

**The program cannot be run.** `sols` goes through all tuples of the search space. Already for one variable the bound for the lengths is at least 100^(2^511)/10, a number with more than 10^150 digits (`lb_ge`, `scratch/Bd5.lean`) [Lean, scratch]. This is no error, but "a program lists" should not be read as a usable program.

**Small systems.** I solved them by hand, then proved three of them from the definitions (`scratch/Ord5.lean`) [Lean, scratch], and ran the library's own test `IsCp` and order `Le` on a small set of names in place of the search space (`scratch/Run5.lean`, `Run6.lean`) [computation]. All answers agree.

| System | Minimal solutions | How |
|---|---|---|
| not x + y = z | (1,0,0), (0,1,0), (0,0,1) | Lean (`ex_add`), run |
| x ≠ 0, x + y = y | (1, ω) | Lean (`ex_abs`), run |
| x + y = z, not y + x = z | (1, ω, ω), (ω, 1, ω+1) | run, hand |
| x·ω = y, x < z < y | (1, ω, 2) | run, hand |

The runs are complete only relative to the small set of names; that nothing is missing there is by hand or by the Lean proof.

## 3. `ordinal-parameters`

**Definitions.** `Good α` is α = ω^(ω^ω·γ) with γ ≠ 0. `Par n α` asks for good **and strictly increasing** parameters; the sentence in ROADMAP.md leaves out the order. Without it the statement as written is not what is proved: for α₀ = α₁ "x₀ < x₁" is not solvable, for α₀ < α₁ it is.

**Statements.** `minP_iff`: the list depends on n and S only; right. `solvP_same`: right, also across universes. `good_max`: α is good iff every system with one parameter has the same answer over α as over a fixed good β. `club_form`: for every uncountable cardinal κ one club, the same for all systems; minimal solutions are below κ. `club_max`: for regular uncountable κ; the hypothesis is only that solvability of systems with one parameter is constant on the club, so it is stronger than the text. No clause is empty: there are good ordinals below every uncountable κ, and both answers occur (below).

**Stated weakness**: the lane says that this is a use, not a needed one, and by hand that such statements are not expected to need the calculus. That is the whole weakness that I see. The remark on ω-tails has its source: Braud, arXiv 0911.4792, introduction, quotes Büchi 1973, Theorem 4.9, for "the monadic theory of a countable ordinal only depends on a small portion of it, called the ω-tail" (opened in full text).

**Small systems**, α good:

| System | Minimal solutions | How |
|---|---|---|
| α < y | y = α + 1 | Lean (`ex_succ`), run |
| α + y = y | y = α·ω | run, hand |
| y + z = α | (0, α), (α, 0) | Lean (`ex_split`), run |
| y·ω = α | none; solvable over ω^(ω^ω + 1), which is not good | Lean (`ex_root`), run |
| α₀ + y = α₁ | y = α₁ | run, hand |
| α₀ < y, not y + α₁ = α₁ | y = α₁ | run, hand |

## 4. `free-letters`

**Definitions.** `Cf` asks for 0, 1, ω and closure under the parts of sums and products, and is what the text calls closed with a sign for ω. `Move` is κ_i ↦ κ_(e i)^(ω^(u i)), e strictly increasing, u arbitrary, points without seeds fixed.

**Statements.** `move_iff`, `cl_moves_iff`, `frl_rep`, `frl_seedless`, `frl_occurs`, `frl_not_rigid` say what the text says. `frl_passes` is `Level.Passes` with `Move` as embeddings; the lane says itself that recovery is then partly by definition.

- `frl_shift_fails` has the hypothesis that the world has a seed. It is needed: in a world without seeds the renamings do recover (`shift_ok_empty`, `scratch/Frl5.lean`) [Lean, scratch].
- `fro_not_least` has the hypothesis of two seeds. It is not needed: with the letters ω, ω^(ω²), ω^(ω⁴) in place of ω, κ, κ' the same proof works in every world (`fro_not_least_any`, `scratch/Frl5.lean`) [Lean, scratch].
- "first at {0, 1, ω, κ, κ'}" is [hand]: with at most two letters the exponents (0, 2), or (0, 1) if the second letter is a power of the first, are least. I agree, but no theorem says it.

**Stated weakness**: complete. Least copies contain no seeds and every pattern occurs in every world, so nothing about the measure is seen.

## 5. `seen-seeds`

**Definitions.** `Sm p q`: for a mark m, q ≤ p^m and p ≤ q^m; for letters it is "same seed", and the letters without a seed form one more class (`sm_let`).

**Statements.** `sds_occurs`, `sds_least`, `sds_not_rigid`, `frl_never_apart`, `same_new` say what the text says. `sds_shows` is the exact form of "only the number": all patterns of w occur in w' iff w' has infinitely many seeds, or w has finitely many and w' at least as many.

- "None of these levels …: the patterns see only the number of seeds" is true of `sds`. For `frl` not even the number is seen (`frl_occurs`). Not wrong as an upper bound, but unclear.
- "Two seeds are different" includes one more thing that is new: a letter can be said to have a seed, as it is not in the class of ω. "Same seed" is not new, it can be forced in `frl` with extra points (`frl_forces`).

**Stated weakness**: complete.

## 6. Corrections for ROADMAP.md

Each old text occurs exactly once in the file as of commit `682d10f` (`python3 scratch/pairs.py`).

1. Old: proved through least copies of the calculus with sums, not through closed sets; the names over a well-order are an initial segment of the ordinals with their own + and · (`ord_onto`, `ord_append`, `ord_mul`).
   New: proved through minimal copies of the calculus with sums and these products, not through closed sets; it is a program in principle only, since already for one variable its search bound has more than 10^150 digits; the names over a well-order are an initial segment of the ordinals with their own + and products by ω^(ω^j) (`ord_onto`, `ord_append`, `ord_mul`).

2. Old: But the bound for solutions, ω^(ω^(J+1)) if all j ≤ J, best possible (`pull_down`, `bound_sharp`), has a direct proof by normal forms, and solvability is decidable by Büchi's theorem, as quoted in arXiv 1803.01418, since these products are definable from + (`mul_def`) [Lean; the last step by hand;
   New: But the bound for minimal solutions, ω^(ω^(J+1)) if all j ≤ J, best possible for each J (`minSol_lt`, `bound_sharp`), has a direct proof by normal forms (`pull_down`), and solvability is decidable by Büchi's theorem, as quoted in arXiv 1803.01418, since these products are definable from + (`mul_def`); in the same way the list of minimal solutions is computable, so what the calculus adds is only that it is primitive recursive [Lean; the steps from Büchi's theorem by hand;

3. Old: With parameters of the form ω^(ω^ω·γ), γ ≠ 0, the minimal solutions are finitely many fixed normal forms in the parameters, listed by one program (`minP_iff`, `solsP_primrec`);
   New: With parameters α₀ < … < α_(n-1) of the form ω^(ω^ω·γ), γ ≠ 0, the minimal solutions are finitely many normal forms in the parameters, which depend only on n and the system and are listed by one program (`minP_iff`, `solsP_primrec`);

4. Old: with renamings it fails (`frl_shift_fails`).
   New: with renamings it fails as soon as there is a seed (`frl_shift_fails`).

5. Old: Without a sign for ω least copies fail, first at {0, 1, ω, κ, κ'} (`fro_not_least`), and the second score holds (`fro_front`).
   New: Without a sign for ω least copies fail in every world (`fro_not_least` with two seeds; without seeds in `audit-combined-5/scratch/Frl5.lean`), first at the pattern of {0, 1, ω, κ, κ'} ("first" by hand), and the second score holds (`fro_front`).

6. Old: new is only that a finite pattern can say that two seeds are different (`frl_never_apart`, `same_new`).
   New: new is only that a finite pattern can say that two letters have different seeds, or that a letter has a seed (`frl_never_apart`, `same_new`).

7. Old: **None of these levels says anything about the measure: the patterns see only the number of seeds**
   New: **None of these levels says anything about the measure: the patterns see at most the number of seeds (`sds_shows`), those of `frl` not even this**

## 7. Checks

- `scratch/Frl5.lean`, `Ord5.lean`, `Sds5.lean`, `Bd5.lean`, `Run5.lean`, `Run6.lean`: no errors. No `sorry`, no `native_decide`.
- Axioms of all theorems named in the task: only propext, Classical.choice, Quot.sound.

## 8. Not checked

- Proofs were read in part only: not `Press` of the two ordinal lanes, nor the modules `Rep`, `Greedy`, `Prog` of the two letter lanes. For these I rely on Lean.
- No new run of leanchecker; all four lanes report one with exit 0.
- The definitions of `Level`, `PwT`, `Add` and `Mul` were read in earlier audits and not again.
- The hand argument in section 2 on the list of minimal solutions has no Lean proof. Büchi's papers were not opened.
