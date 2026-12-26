# count-lean: the count as a statement on models of Π¹₂-CA₀, and a plan

Lane D, 25 December 2026. T is Π¹₂-CA₀, in the outside project `theory 2`. "Outside project" is proof-theoretic-ordinal-results, folder bms-bounds; its files are named relative to that folder. Rows 33 and 35 to 39 were not touched.

## 0. State

- **The goal is exact, and what follows from it is proved [sandbox]:** `outside/CountGoal.lean`.
- **P2a is finished [sandbox]:** `outside/ModelChains.lean`, `aca_of_closed`: the columns of a set closed under the six operations of the outside project are a model of ACA₀.
- **P3 is finished [sandbox]:** `outside/Truth.lean`, `outside/Finite.lean`. All true arithmetic may be assumed in M, statements on ℕ are moved to M by a tactic, and M has comprehension, induction, least numbers, finite choice and recursion for relations given by its sets. Statements in section 6.
- **The count can be done inside U without a β₂-model that is correct for the universe [hand]:** section 5. It rests on (R), which is open in Lean until P2b is proved.
- **The count itself is not proved.** The large part, the construction of the model with k points inside a model of `theory 2`, has not been started. Work pauses here, by the user's wish; to take it up again: P4 (6.5), then P6 or what `count-short` finds.
- All four files: axioms propext, Classical.choice, Quot.sound; no sorry. No kernel replay yet.

## 1. The goal

`Count R`, for a coding R of the orders C_k^∞ (`Codes R`, exists by `CoreTwo.recursive`):

> for each k there are an arithmetical formula φ for "x is before y in C_k^∞" and an arithmetical sentence g, true in ℕ, such that for each model M of `theory 2` with g true in M, and each set P of M, there is a family C of sets of M with P in C, such that in C each non-empty set has a minimal element for φ.

From `Count R` (or `CountT R`, 6.1) and `Codes R` [sandbox]:

| Theorem | Statement |
|---|---|
| `derivations` | for each k a derivation from `theory 2` that C_k^∞ is well-founded, for an arithmetical formula with the right meaning in ℕ |
| `type_lt` | each C_k^∞ has type < `pto 2` |
| `core_two` | the core of R₂⁺ has type `pto 2` |
| `core_two_matrices` | it has the type of the standard matrices with at most 3 rows |

Three things in this form save work.

1. **k is outside.** Induction on k in Lean is allowed, also for the Σ¹₃ statement "there is a state with k points".
2. **g is free.** Every arithmetical truth may be assumed in M: the laws of all stages of the program, that each step is allowed, that the order is linear, all finite combinatorics on codes. Only statements with a set parameter need a proof in M.
3. **C is free.** The work may be done inside the last model of a chain (section 2). That model need not be correct in M.

## 2. The tools of the outside project

| Lemma | File | Statement | Fits? |
|---|---|---|---|
| `fragmentDerive` | `Lower.lean` | true in all models of `theory n` ⇒ derivation from `theory n` | yes, used |
| `guardedProof`, `guard_read` | `FragmentLower.lean` | a true sentence g may be put into the formula | yes, used |
| `minimum_of_local_domains` | `RealSubmodel.lean` | the minimum principle may be checked for each P in its own family of sets | yes, used |
| `positive_reflection` | `Forest.lean` | for n ≥ 1, `FixedReflection n`: in each M ⊨ `theory n`, for each set X and standard t, a chain A₀ ∈ … ∈ A_t ∈ U of sets, X in A₀, closed under six operations, which agree with U on the tests of levels < n | yes, after the next row |
| `BetaChains M n` | `RelativeChains/Beta.lean` | the same with models of ACA₀ and agreement on **all** Σ¹ₙ formulas with parameters. **This is the form that we need.** It is defined there and used as a hypothesis (`reflection_of_beta`); RELATIVE-MODELS.md says that the main theorem does not assert it. | to be proved: piece P2 |
| `universal` | `RelativeChains/Universal.lean` | the tests name each question of the form ∃V (arithmetical ∧ no listed test of lower level) | the tool for P2 |
| `Program.available`, `Program.sound` | `RelativeChains/Program.lean` | tables for arithmetical formulas inside a closed set | used in `aca_of_closed` |
| `Proj.both, either, num, all, set, every, collect` | `Ramified/Projective.lean` | closure of the Σ¹ₕ and Π¹ₕ formulas; `collect`: the set exists if h ≤ n | yes, for the form of the questions (t1), (t2) |
| `Proj.ind`, `Proj.least` | `Ramified/Comprehension.lean` | induction and least number for such formulas | yes |
| `Hierarchy.comprehension_true` | `Hierarchy.lean` | comprehension from its reading in a model | used |
| `BetaOne`, `aca`, `pi11` | `ChartAbsoluteness.lean`, `BetaComprehension.lean` | coded models correct for Π¹₁ in M | not needed |

**The chain is relative, and that is enough [hand]; in full in section 5.** We do not get (B₂), a coded model correct in M. We get A₀ ∈ … ∈ A_t ∈ U, each Aᵢ correct for Σ¹₂ formulas *in U*. So the whole count is done in U, for the given P in A₀:

- Step i of the count starts with a state coded in Aᵢ and asks (t1), (t2) for sets of Aᵢ. The answers in U and in Aᵢ agree. The new state is arithmetical in the code of Aᵢ, so it lies in Aᵢ₊₁, a model of ACA₀. With t = k all k steps are done.
- "All models N′" in `Star` now means all N′ in U.
- *Σ¹₁ choice* for the form of the questions: U is only a model of ACA₀, so the chosen certificates are put into the definition of a model (section 5).
- At the end there is in U a well-ordered model with k points, C_k^∞ maps into the sums over it, and P in U gets its minimal element.

This replaces (B₂), and with it Kondo's theorem and the citations of Simpson in count-two, section 4, once P2b is proved.

## 3. Is there a shorter way?

**A map into the matrices.** If for each k there is an order-preserving map of C_k^∞ into the standard matrices with at most 3 rows, then the core is ≤ `pto 2` by `pto_matrices` and `typeIsSup`. *The map need not be provable in any theory:* the types are true ordinals, so a proof in Lean is enough. But no such map is known to us. We have the other direction (matrices into the core), and for order 2 with addition the comparison is known only through |T|. This is open question 1 of patterns-text, in the form with addition. A comparison with initial segments of the matrices is the same question. For order 3 it is row 35.

**The method of the outside project for patterns [idea, not worked out].** Its proof for matrices builds no well-ordered model. It takes the coded models in U themselves as points, with a < b for a ∈ b, and a ≺₀ b, a ≺₁ b for agreement on Σ¹₁ and Σ¹₂ tests. It copies finite blocks by reflection and finds a minimal label by a diagonal argument. For the rules of Carlson one would map the stages of the program into these labels, as in `cov_into`. This would replace the whole construction of the model (P6). The obstacle is addition: the relation x <₁ a₁ + … + a_r needs a meaning on labels when the target is a sum, and I have none. **If that is solved, P6 falls away.** So it deserves a bounded trial before P6 is written out in full.

## 4. The pieces

Sizes are estimates of lines of Lean.

| | Piece | Needs | Lines | State |
|---|---|---|---|---|
| P1 | goal and consequences | – | 80 | done |
| P2a | closed sets are models of ACA₀; programs for arithmetical formulas | – | 380 | done |
| P2b | **`Reflection M h → BetaChains M h`**: a normal form for Σ¹ₖ₊₁ formulas (∃V: arithmetical, and no listed test of lower level), by induction on `Prefix`; then agreement by `universal` | P2a | 250 | open |
| P3 | finite objects in models of `theory 0`: section 6 | – | 830 | done |
| P4 | sums over a well-order are well-ordered: 6.5 | P3 | 250 | open |
| P5 | the formula φ_k from `CoreTwo.prog`, the guard, and `cov_into` in a model: the stages map into S (`sq_val`), so C_k^∞ has minimal elements | P3, P4 | 700 | open |
| P6a | the free extension C(Q/N) over a structure N of the model: stages, laws, coverings, reflection (`Tools`, `Laws`, `Move`, `Cover`, `Refl`, `Real`) | P3 | 3500 | open |
| P6b | legal templates, certificates, Lemmas 1 to 3 (`Class`, `Model`, `Univ`) | P4, P6a | 1500 | open |
| P6c | one step: the questions in Σ¹₂ form, the chain in Aᵢ, the limit, the new top (`Chain`, `Start`, `Top`, `Main`) | P2b, P6b | 2000 | open |
| P7 | assembly: k steps in U, then `Count R` | P5, P6c | 150 | open |

**The hardest is P6,** and in it P6a. The 13 modules `RoadFreeExt*` have 5116 lines and use `Finset`, `List`, `Fin n → A` and ordinals. In a model with non-standard numbers all of these must be the finite objects *of the model*, so the modules cannot be applied; their proofs must be written again over P3. The guard helps only for statements without set parameters.

**Independent pieces, for B or C:**

- **P2b** depends only on `outside/ModelChains.lean`. It is useful in itself. Statement: `∀ M, Models M (theory n) → 1 ≤ n → BetaChains M n`.
- **P3** depends on nothing. Its interface decides how P4, P5 and P6 look, so one lane should write it, and the others wait for its statements, not for its proofs.
- **P5** and **P6** are independent of each other after P3. They meet in one statement: "in U there are a well-ordered structure S that satisfies the laws and reflects, and k points in it with xᵢ <₂ xⱼ for i < j".
- **The trial of section 3** (a meaning of x <₁ sum on coded models) is independent of everything.

Division by the coordinator: P2b lane B (count-beta); a shorter way than P6 lane C (count-short); P3 here. P4 to P7 wait: the user has asked for a pause after this round.

## 5. The count inside U, in full [hand]

This replaces (B₂) in count-two, section 4: no coded β₂-model that is correct for the whole universe is needed. Names as in count-two and read-count.

**What is used of T.** For each standard t:

> **(R)** For every set P there are sets A₀, …, A_t, U, each a code of a countable model of ACA₀ (the sets of the model are the columns), such that P is a set of A₀; the code Aᵢ is a set of Aᵢ₊₁, and A_t is a set of U; and each Σ¹₂ formula with parameters in Aᵢ is true in Aᵢ if and only if it is true in U.

Nothing is said about truth in U and truth. In models of `theory 2` this is `BetaChains M 2`: `positive_reflection` of the outside project with `aca_of_closed` and the piece P2b (task count-beta; until that is proved, (R) is open). By hand (R) also follows from (B₂), used t + 2 times. So the argument below assumes less than count-two.

**Claim.** From (R) with t = k: if P is a non-empty set of elements of C_k^∞, then P has a least element.

From here on "true", "exists", "for all sets" mean: in U. U is a model of ACA₀, so everything that count-two proves in ACA₀ holds in U. The code of U is a set, so truth in U of a fixed formula is arithmetical for us, and no strength is hidden in the word "true".

*Facts*, for A = Aᵢ and A⁺ = Aᵢ₊₁ (or U, if i = t):

- **F1.** The code of A is a set of A⁺, and A⁺ satisfies ACA₀. So each set that is arithmetical in the code of A is a set of A⁺ and of U.
- **F2.** Boolean combinations of Σ¹₂ formulas with parameters in A are true if and only if they are true in A.
- **F3.** Let θ(n, Y) be a Boolean combination of Σ¹₁ formulas with parameters in A, and for each n let there be Y with θ(n, Y). By F2 there is such a Y in A, and θ(n, Y) is true in A. Let e(n) be the least index in A of such a Y. The sequence e is arithmetical in the code of A. So a choice of witnesses exists as a set, by F1. This is the only choice below.

**One change in the definitions.** In count-two, "N is a model" (`Mod`) says that each good point has a certificate, and the form Π¹₁ ∧ Σ¹₁ needs Σ¹₁ choice. In U this choice is not available for an arbitrary N. So the choice is put into the definition:

> `Mod*` N: the arithmetical clauses, WO(N), and *there is one set W* that contains, for each good point v, a certificate α with, for each l and each closed Q, a number l′ ≥ l and, if the clause "Q is illegal over N below α_{l′}" is used, a witness (a fair list and a descending sequence, or a violated clause) for it.

`Mod*` is literally Π¹₁ ∧ Σ¹₁, and the class 𝕂* and the questions (t1), (t2) with it are literally Σ¹₂. All lemmas on `Mod` hold for `Mod*`, in ACA₀, because in each of them the new W is arithmetical in given sets:

| Lemma | The new W |
|---|---|
| empty model | nothing to give |
| part of a model (`Mod.part`, `Mod.rs`) | the old certificates, restricted |
| extension by a legal Q (`Mod.extend`) | S = C(Q/N) has no new good points; the old certificates, moved by the embedding |
| isomorphic copy | moved by the isomorphism |
| union of the chain (`lim_mod`) | the chain is given with its Wₙ; a good point v is taken from the first stage that contains it |
| new top (`top_mod`) | the old ones, and the certificate of the top, see step 4 |

Where a model is used, the proofs in count-two take one certificate at one point, so they can use W.

**One step.** Let 0 ≤ i < k, A = Aᵢ, and let 𝒯 = (T, X, W) be a state with i points that is a set of A: `Mod*` T, and `Star` T, where `Star` speaks of all N′ in 𝕂*, that is, all in U. (For i = 0 this is the empty model.)

1. *The chain.* Consider triples (N, j, W) in A, where N is in 𝕂* with W, and j is the initial embedding of the model before. The answers to (t1), (t2) for N are Σ¹₂ with parameters in A, so by F2 a positive answer has a witness in A. "Triple n and triple n + 1 satisfy `Spec` for the task n" is a Boolean combination of Σ¹₂ formulas about sets of A. By F2 it may be read in A, so it is arithmetical in the code of A. The least index gives the next triple. So the sequence (Nₙ, jₙ, Wₙ) of indices is arithmetical in the code of A.
2. *The limit* N, its embeddings and its W are arithmetical in the code of A. By F1 they are sets of A⁺. WO(N) holds in U: a descending sequence in U stays in the part where it begins, and WO(Nₙ) is true in U by F2.
3. *Certificates for old points:* from the Wₙ, as in the table.
4. *The certificate of the new top.* α_l is the least point outside N_l. Let l and a closed Q be given, m a stage at which the task for Q is treated, m ≥ l. If Q is legal over N_m, then C(Q/N_m) with W moved shows that (t1) is true, and the stage realizes Q. If Q is illegal over N_m, there is a witness for this, by F2 in A; by F3 the witnesses can be chosen for all (l, Q) at once. So the certificate with its witnesses is a set of A⁺.
5. *`Star` for the new state, downwards.* Let N′ in U be in 𝕂* over the new part, and let it realize a template P that the stage m asked for. N′ need not be in A. It shows that a Σ¹₂ formula with parameters N_m, T is true. By F2 it is true in A, so the answer at stage m was yes, and P is realized in N.
6. *`Star`, upwards.* If P is illegal over some N′ in 𝕂* over the new part, then (t2) was true at stage m, so it was true in A, and the stage made P illegal over N_{m+1}. By Lemma 1 it stays illegal. This is the proof in count-two with "true" read in U.
7. *`Star` for the older points* speaks of the same class of models over an older part, and stays true.
8. *The new top* with its relations is arithmetical in N. Its reflection uses two instances of `Star`, for models in U.

The new state is arithmetical in the code of A. So it is a set of A⁺ = Aᵢ₊₁, and the next step can use Aᵢ₊₁, by the equivalence in (R) between Aᵢ₊₁ and U.

**The end.** After k steps there is in U a model S with WO(S), the laws, reflection, and k points x₀ < … < x_{k−1} with xᵢ <₂ xⱼ for i < j. U contains P and the computable order C_k^∞. By count-program there is, in ACA₀, an increasing map f from C_k^∞ into the sums over S, arithmetical in S. The sums over S are well-ordered in U, by (a). The image of P is a set of U and has a least element; since f is increasing, so has P. "P has a least element" is arithmetical in P, so it does not depend on U. ∎

**What this gives for the paper.**

- Kondo's theorem and the citations of Simpson for β₂-models (count-two, 4.1 and 4.2) are not needed. Neither is Σ¹₁ choice as an axiom.
- In their place stands (R). Its proof for models of `theory 2` is in the outside project, in Lean, for a list of tests; from the tests to all Σ¹₂ formulas it is P2b. So the text should cite that project for (R), and **it should wait until P2b is proved**. Until then (B₂) stays as the proof of (R).
- Not used: that U or the Aᵢ are correct for the whole universe, that U satisfies any choice, and that ∈ between codes is well-founded.
- This section is by hand and rests on the steps of count-two and count-program. Nothing of it is in Lean.

## 6. P3: the interface

Proved in the sandbox, except 6.5. In Lean the assumptions on M are two classes: `Tru M` (6.1) and `Th0 M` (M is a model of `theory 0`; `Th0.of` gives it from `theory m`).

| Section | File | Names |
|---|---|---|
| 6.1 | `Truth` | `Tru`, `guard_of_true`, `CountT`, `derivations_true` (gives `Derivable R`, from which `type_lt`, `core_two`, `core_two_matrices` follow) |
| 6.2 | `Truth` | `sr`, `sr₁`, `sr₂`, `sr₃`, `sf₁`, `sf₂`; `Q.transfer` and the tactic `transfer h`; `ari₁`, `ari₂`, `ari₃`, `arf₁`, `arf₂` (computable relations and functions are arithmetical); `L`, `ln`, `gt`, `sn`, and in M `Ln`, `Gt`, `Sn` with `Ln_nil`, `Ln_Sn`, `Gt_Sn`, `Gt_Sn_last`, `Gt_ext` |
| 6.3 | `Finite` | `Dn`, `Dt`, for relations and functions `Dn₁`, `Dn₂`, `Dn₃`, `Dt₁`, `Dt₂`; the tactic `dn`; `Dn₁.set`, `Dn₁.ind`, `Dn₁.least` |
| 6.4 | `Finite` | `seq_ex`, `choose_ex`, `rec_ex` |
| – | `Finite` | `tru_model`, `sr_model`, `sf₁_model`, `sf₂_model`: a model given by sets of M (U and the Aᵢ) has the numbers of M, `Tru`, and the same `sr`, `sf` |

*Use.* For a computable F: `instance : Arf₁ F := arf₁ h`. A theorem h on ℕ with quantifiers over numbers, built from =, <, +, ·, +1 and such F and R, gives the theorem on M by `by transfer h`, with `sf₁ M F` for F, `succ` for +1 and `below` for <. In `dn`, relations and functions for which `Dn₂ …` or `Dt₁ …` is among the hypotheses may occur. A relation defined by `let` has to be unfolded first.

**6.1 All true arithmetic may be assumed.** `Tru M`: each sentence with number quantifiers only that is true in ℕ is true in M.

> `guard_of_true`: if the sentence s is true in every M with M ⊨ `theory n` and `Tru M`, then there is one arithmetical sentence g, true in ℕ, such that s is true in every M ⊨ `theory n` with g true in M.
>
> `CountT R`: as `Count R`, with "`Tru M`" in place of "g true in M". `derivations_true : CountT R → ` the derivations of section 1.

So no lane has to collect the guards. In P5 and P6 one may use `Tru M` as often as one likes.

**6.2 Numbers of M as finite objects.** For each relation R ⊆ ℕⁿ and each function F on ℕ with an arithmetical definition (all computable ones have one) there are `sr M R` on the numbers of M and `sf M F`. They do not depend on the definition chosen.

> `transfer`: a first order statement about such R and F that is true in ℕ is true in M with `sr`, `sf` in their places.

So **the finite combinatorics is done in ordinary Lean over ℕ**, with `List`, `Finset`, `ℚ` and mathlib, through a numbering, and is then moved to M. Lists: `ln c` (length), `gt c i` (entry), `sn c x` (one more entry), numbered by `Denumerable (List ℕ)`; equal length and entries give equal codes.

**6.3 Relations given by sets of M.** `Dn G`, for G ⊆ (numbers of M)ⁿ: G is arithmetical with finitely many sets and numbers of M as parameters. Closed under ¬, ∧, ∨, →, ↔, ∀ and ∃ over numbers, `sr`, `sf`, membership in sets of M, and substitution of functions with `Dn` graph (`Dt`).

> `Dn.set`: such a G ⊆ numbers is a set of M. `Dn.ind`: induction. `Dn.least`: a least number.

**6.4 Finite sequences from sets.** For G, F with `Dn`, `Dt`:

> `seq_ex`: for each number n of M there is a c with `ln c = n` and `gt c i = F i` for all i < n.
> `choose_ex`: if for each i < n there is x with G i x, there is c with `ln c = n` and G i (`gt c i`) for all i < n.
> `rec_ex`: for a number a and a step F there is s with `Dt s`, s 0 = a, s (n + 1) = F n (s n).

`rec_ex` gives the stages of the free extension (stage n is a number), the maps from the stages, and the chain in Aᵢ.

**6.5 For P4, not started.** `WO E lt`: lt is a linear order of E, both given by sets of M, and each non-empty set of M that is contained in E has a least element. Wanted: if `WO E lt`, then the non-increasing lists over E, coded by numbers, with the lexicographic order are `WO`. *Proof without descending sequences* [hand]: let Q be a non-empty set of such lists. By `rec_ex` build a list entry by entry: s₀ is empty; if s_n is in Q, stop; else s_{n+1} is s_n with the least a such that a member of Q begins with s_n, a. If this stops, s_n is the least member of Q: a smaller member l differs from s_n at a first place i; if l ends there, the building had stopped earlier, and otherwise its entry at i contradicts the choice of the least. If it never stops, the entries do not increase, so from some place p on they are equal to the least one, a. Take l in Q that begins with s_{p+1}. Its later entries are ≤ a, so by the choice of the least they are a, and l begins with s_n for each n up to its length. So l = s_n for its length n, and the building stopped there.

## 7. Files

| File | Contents | Check |
|---|---|---|
| `outside/CountGoal.lean` | section 1 | compiled in the sandbox on the T14, after `RowCores` |
| `outside/Truth.lean` | 6.1, 6.2 | compiled there |
| `outside/Finite.lean` | 6.3, 6.4 | compiled there |
| `outside/ModelChains.lean` | P2a: `term`, `dec` (each arithmetical formula has a program), `encode`, `comp_closed`, `aca_of_closed`, `code` | compiled there |

All need outside modules and are not part of our library. No outside text or code was copied. No page text changes: the main theorem has the same status as before.
