# count-short: can piece P6 of the count be avoided or made smaller?

Lane C, 25 December 2026, Claude Opus 5.6. All by hand, except the test in section 3; no Lean was written. U is the last model of the chain in `../count-lean/NOTE.md`, section 2, so a model of ACA₀. Sizes are estimates. No safeguard stop; rows 33 and 35 to 39 not touched, no claim of Codex used.

## 0. Answer

1. **P6 does not fall away.** Coded models as points work for the pure relations (section 1), but not for sums, for a reason that is also why the free extension is there at all (section 2).
2. **P6 can be made smaller: P3 and P6 together about 4,300 lines instead of 7,600 to 7,900.** P5 shrinks, too. The combinatorics of the free extension need not be proved again inside the model. It concerns finitely many points at a time, so it becomes a list of true arithmetical sentences, which the guard g gives for free; the existing Lean theorems prove them in ℕ (section 3). The embeddings between models disappear, too (section 4).
3. **Recommendation:** this way, with a first step of about 500 lines that shows whether it holds (section 5).

## 1. What works: coded models as points, without sums [hand]

Points: the sets a in U that code ω-models of ACA₀. Let a < b mean that a is a column of b, a ⊏₁ b that a < b and a, b agree on Σ¹₁ formulas with parameters in a, a ⊏₂ b the same for Σ¹₂.

- *Laws.* Transitivity is clear. Betweenness: a Σ¹₁ formula true in s < t is true in t, so in x. Law 7 (x ⊏₂ z, y ⊏₁ z, x < y): if ∃X θ with θ Π¹₁ is true in y, it is true in z, since y ⊏₁ z, so in x; upwards from x to z and down to y for θ.
- *Reflection.* "There are models with the relations of P, above H" is Σ¹₁, since relations between coded models are arithmetical in them. This gives a ∞₁ b. For a ∞₂ b, down: "c ⊏₁ this world" is Π¹₁, so the marks are carried along by a Σ¹₂ formula. Up: "above each set there is a copy" is Π¹₂.

The order is only partial and may have descending sequences, but the diagonal argument that the outside project uses for matrices takes the place of well-foundedness: a non-empty class of models, arithmetically definable from a set that all its members contain, has a member that contains no other one.

So for templates whose targets are single points nothing of P6 is needed. Not checked further, because C_k^∞ is about sums.

## 2. Why sums break it [hand; a reason, not a proof that every such way fails]

**"Only the last term counts" is false.** For x ⊏₁ y₁ + … + y_r the *first* term decides which points can be copied (those up to y₁), and the others decide which targets the copies may have. So x ⊏₁ y₁ + y₂ is stronger than x ⊏₁ y₁ + v for v < y₂. An order of terms over the chain alone does not see this.

**What a sum must mean.** Let ℓ(p, v) be the model that stands for p + v. New points are inserted below v later on, and then sums p + v′ with v′ < v must find a place: above p, below p + v, and above any p + v″ already there. So one needs

> (T) for v′ < v and each set e in ℓ(p, v) there is ℓ′ in ℓ(p, v) that contains e and can stand for p + v′, in the same sense.

ℓ(p, v) is a tower of height v above p. Everything that a copy must take over has to be said inside the model, since reflection moves only what the model can say. Then:

- *If v has a descending sequence c, there is no such ℓ that contains c.* The class of these ℓ, for the members of c, would have in each member another one, against the diagonal argument.
- *Copies can be ill-founded.* If d ⊏₁ b only means agreement on Σ¹₁ formulas, a copy v′ below d of a well-founded v need not be well-founded; "v′ is a well-order" is Π¹₁. Then p + v′ has no place once p knows the descending sequence of v′.
- *Asking for well-founded copies costs one level.* "There is a well-founded copy" is Σ¹₂, so ⊏₁ would become agreement on Σ¹₂, and ⊏₂, which must carry ⊏₁ as a mark, on Σ¹₃. This way could at best give Π¹₃-CA₀.

**What the free extension does.** By Lemma 1 a template Q has a copy above N in *some* well-ordered structure exactly if C(Q/N) is well-ordered. The first statement is Σ¹₂, the second Π¹₁. This is the one level that is missing above. So a substitute for the free extension must also turn "there is a well-founded copy" into a Π¹₁ statement. I know of none that is simpler.

**The other candidates.**

- *(b) Formal values for the elements of C_k^∞.* A value for p + v is again a tower of height v; the same obstacle. A purely finite version does not work either: "C(D/∅) is well-ordered", for finite patterns D, is one Π¹₁ set of numbers, and no use of k nested models can be read off from it. The infinite models N are where the k uses of `BetaChains` enter.
- *(c) A map into the three-row matrices.* Both orders are well-orders. So a map exists for each k if and only if the types are at most `pto 2`, which is the goal itself. A map that is *named* compares two notation systems; that is open question 1 of patterns-text in the form with addition. Left alone.
- *(d) Only the well-order of C_k^∞.* This is already used: reflection in C(C_k/∅) and the core are not needed (`../count-program/NOTE.md`). Inside the k steps nothing can be dropped: rule (V) is used for the reflection of C(Q/N) from old points, the certificates in Lemma 2, both halves of `Star` in Lemma 5.

## 3. What makes P6 smaller: one insertion looks at finitely many points

**Finite patterns.** A pattern D is a number: finitely many points with their order, finitely many true targets (x, t) from which ⊏₁ arises by "l ≤ t", the pairs of ⊏₂, and the good points (x ⊏₁ every later sum). For a structure N let D ≤ N mean that D is the part of N on its points, with targets from a finite set of lists that contains all single points.

- **(L) Each finite set of facts of N lies in a D ≤ N, and D satisfies the laws,** and the local part of (G). *Proof.* Take the points that occur, the lists that occur and all [y], and all relations of N between them. Betweenness holds by definition. In the other laws the conclusion is a relation of N between points and lists of D. ∎
- **(M) For the insertion of a template P below d:** if D ≤ N contains d and the parameters of P, then `Clo` and `Fit` pass from N to D, and `ins D` is the part of `ins N` on its points. Each fact of `ins N` lies in `ins D` for some D ≤ N. *Proof.* `ins` uses N only through the positive statements "there is t with K.R1 x t and l ≤ t" and "x ⊏₂ p for a listed parameter p". The places of the new points depend on the new points only. ∎

So the stage after the tasks t⃗ over N is the union of the finite patterns **Run(D, Q, t⃗)**, D ≤ N, and Run is a computable function on numbers. Every law, and every statement "if these relations hold, a copy arises there", speaks of finitely many points, so of one Run(D, Q, t⃗). **It is an arithmetical sentence, true in ℕ, without a set parameter: it goes into the guard g.** That it is true in ℕ is an instance of the theorems of `RoadFreeExt*`, for a finite N with standard points.

**One correction, found on the way.** Whether a task is *allowed* is not local: (D2) asks for all sources x ⊏₂ a in N, and (V) for copies cofinally below c in N. A task that is allowed over D may be forbidden over N. The other direction holds: allowed over N implies allowed over each D ≤ N with the parameters. So the list of the tasks that are really carried out is computed over N (a sequence of bits, by recursion on numbers with a step arithmetical in N), and Run gets only these.

**Test** (`scratch/local.py`, two runs of 60 s): 463 old parts N of blocks and good points, with random Q on top, 2,996 tasks (D1 1,874, D2 284, U 140, V 698) and 1,389 random parts D. The laws held in D and in the stages; each task allowed over N was allowed over D, gave the same new points, the same ⊏₂ on D and the new points, and the same ⊏₁ from the new points for all lists of length ≤ 2 and random ones of length 3. For x in the old part only "D implies N" was tested. No exception.

## 4. No embeddings: N ⊂* N′ as inclusion

In count-two N ⊂* N′ is an embedding, and all notions must be shown invariant. This is not necessary. **Let the points be numbers, and let N ⊂* N′ mean that N is an initial part of N′ as it stands.** Keep the set of unused numbers infinite: a model has a co-infinite set of points.

- When the answer N′ to a task (t1), (t2) is chosen in Aᵢ, rename its points outside N: this is arithmetical in N′ and a list of free numbers, so the renamed model is also in Aᵢ. In step m keep m further numbers free for good; then the union is co-infinite, too.
- C(Q/N) gets free numbers for its new points.
- Unions are unions of sets. The certificates and the earlier tops h of Lemma 5 are parts of N as they stand. *(down)* and *(up)* speak of models N′ that contain N.

So the maps j and the invariance go away in the theory, as in Lean, where the models live on ordinals. Also gone: `collapse`, `Iso`, `push`, `Sub` with maps.

## 5. The way I recommend

R3 to R7 are statements on U, in which g is true.

| | Piece | Contents | From the 13 modules | Lines |
|---|---|---|---|---|
| R1 | Interface | patterns, templates, tasks, finite maps as numbers; the relations Pat(D), D ≤ D′, Run(D, Q, t⃗, S), Occ(P, g, S), Map(f, S, S′), Full(…), "lists below"; an arithmetical formula for each | `RoadCoreTwoPlainRec` as a model for the computability | 700 |
| R2 | True sentences | about 20, each proved in ℕ from an existing theorem: laws of Run (`run_ok`, `ins_laws`, `st0_laws`); (M); one sentence for each rule: after the task a copy of the template stands there (`ins_rea`, `ins_mark`, `free_ins`, `full_tmpl`); a covering extends when the copy is given (`ins_cov`, `nx_val`); templates (`tmpl_clo`, `tmpl_r1`); cutting a template at h (`ref2_trans`); a new top (`top_laws`, local part) | `Laws`, `Move`, `Cover`, parts of `Refl`, `Start`, `Top` | 600 |
| R3 | Structures in M | N as a set, D ≤ N, (L), laws, (C), (G); inclusion, parts below v; reflection of parts and wholes | `Tools` (`cof_sub`, `ref1_sub`, `ref2_sub`, `up_sub`) | 450 |
| R4 | The free extension | the sequence of tasks carried out; C(Q/N) as the union of the Run(D, Q, t⃗); laws, N ⊂ C(Q/N); reflection by the four rules and fairness; copies cofinally below c, with the finite pigeonhole | `Refl`, `Real`, `Start` | 500 |
| R5 | Lemma 1 | "each covering of stage m extends to stage n above H", arithmetical induction; the sequence of least extensions | `Univ` | 400 |
| R6 | Lemmas 2 and 3 | legal, certificate, model; induction along the sums | `Model`, `Chain` | 450 |
| R7 | One step | unions; the questions in Σ¹₂ form with renaming; the chain in Aᵢ; Lemma 4; the new top | `Class`, `Chain`, `Top`, `Main` | 1,200 |

R1 to R7: **about 4,300 lines**, in place of P3 and P6 together (7,600 to 7,900). Of these R1 and R2 are ordinary Lean about ℕ and need no thought about models.

**P5 becomes a special case.** With N empty, all tasks are decided by a finite search, and C(C_k/∅) is the union of the Run(∅, C_k, t⃗) for a computable list. `Count R` leaves the coding R free. So R can be read off from Run instead of `prog`, and "C_k^∞ maps into S" is R5 for N = ∅. That R codes the C_k^∞ is outside the theory, in Lean (`rep_all`, `el_fair`, `iso_run`, and the coding of sums as in `rk_iso`). This saves about 300 of the 700 lines of P5. If P5 has already been begun for `prog`, leave it: the two do not disturb each other.

**First step, about 500 lines, before anything else:** R1 only for Pat, ≤ and one insertion, the sentence "an insertion keeps the laws" in g, and from it, in a model M, "`ins N` satisfies the laws" for a set N of M. If this comes out much longer than 500 lines, the estimate above is wrong, and D's plan is no worse.

**Order.** The first step; then R1 and R2 on one side, R3 on the other; R4 and R5 are independent of each other after R3; R6; R7. P2b and P4 stay as they are.

## 6. Weak points

- The sizes are guesses. The doubtful part is the cost of using a sentence of g inside M (reading a formula in M, instantiating it). A general lemma "a true sentence of this form gives this statement on M" for relations given by formulas should come first; I have not looked at how well the outside project supports it.
- R7 is the least reduced piece. The choice of the chain in Aᵢ and the Σ¹₂ forms are the same work as in D's plan, only without embeddings.
- (L), (M) and section 4 are proved by hand only, in the short form given here.
- Section 2 says why the known kind of proof does not extend to sums. It does not exclude other meanings of x ⊏₁ y₁ + … + y_r.
