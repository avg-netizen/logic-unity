# Finite patterns of embeddings: overview, diagrams and glossary

*Merged draft, 27 December 2026. Written by a language model from the draft of 26 December and Codex's revision of it; no person has checked it yet. Terms in italics are explained in the [Glossary](#glossary). Sources are in `NOTES.md`, and the changes in `MERGED-NOTES.md`, both beside this file.*

## The question

*Ordinals* continue the counting numbers: 0, 1, 2, …, then ω, ω+1, and so on without end. Logicians measure with them. The strength of an axiom system is given by the ordinal that bounds the computable orders it can prove to be free of infinite descent. This needs names for very large ordinals, and good names are hard to find.

Timothy J. Carlson proposed to name ordinals by finite pictures. Say that α resembles β, written *α ≤₁ β*, if every finite configuration of ordinals below β already has a copy below α that leaves the points below α where they are. The relations ≤₂, ≤₃, … ask for more of the copy. A finite set of ordinals with these relations is a *pattern of resemblance*. The simplest interesting one has two points x < y with x ≤₁ y.

Where is its earliest copy? No finite x works: take all points before x together with x itself, and there is no room for a copy before x. But x = ω and y = ω+1 work. A finite set uses only finitely many counting numbers, so ω can be copied to a larger one. So the picture names ω and ω+1. The ordinals in all copies that cannot be moved down form the *core*. How long is it?

In 2009 Carlson named two goals: "to eventually find an ultrafinestructure for large cardinal axioms based on embeddings and to derive computable well orderings which can be used for proof theoretic analysis". An embedding is a structure-preserving map. The maps behind patterns of resemblance leave every ordinal in place; only the finite copies move points. *Large cardinal axioms*, the strongest axioms in use, often speak of maps that move ordinals, and in 2001 he announced the step to "embeddings which move ordinals".

This project works on that programme and checks its proofs with the program *Lean*.

**Diagram 1. The parts of the project.** A line means "includes".

```mermaid
flowchart LR
  P["This project"]
  P --- R["Maps that leave<br/>ordinals in place:<br/>patterns of resemblance"]
  P --- M["Maps that<br/>move ordinals"]
  P --- A["Is there one<br/>algebra for all?"]
  R --- R1["Order 1: R₁ and R₁⁺"]
  R --- R2["Order 2: R₂ and R₂⁺"]
  R --- R3["Order 3 and higher"]
  M --- L["Basic Laver patterns"]
  M --- U["One normal measure"]
  A --- T["Laver tables"]
  A --- I["Idempotent ultrafilters"]
  A --- D["A predilator"]
```

## Why it matters

Such a calculus would give proof theory computable orders long enough to measure strong axiom systems. It would let set theory describe very large infinite objects by finite diagrams that a program can compare. It also leads to plain statements about finite tables that strong systems cannot prove.

## What has been proved

Every result carries one of these grades:

- **[Lean]**: proved in the project's own library and checked by Lean.
- **[Lean + outside]**: checked by Lean together with other people's projects. Their definitions were read, their proofs were not.
- **[Paper]**: an argument in words only.
- **[Computed]**: the output of a program, not a proof.
- **[Open]**: not known.

### Maps that leave ordinals in place

Rₙ is the structure of the ordinals with the relations ≤₁, …, ≤ₙ; Rₙ⁺ also has addition.

**Order 2 with addition.** The core of R₂⁺ is exactly as long as the *proof-theoretic ordinal* of *Π¹₂-CA₀*, an axiom system for sets of numbers. The *standard Bashicu matrices* with three rows, which are finite tables with a rule that always makes them smaller, have the same length [Lean + outside].

**Diagram 2. How the length for order 2 is found.** An arrow means "is at most as long as"; its label is the grade. The arrows form a circle, so all three lengths are equal.

```mermaid
flowchart LR
  B["Standard Bashicu<br/>matrices with at<br/>most three rows"]
  C["Core of R₂⁺"]
  O["Proof-theoretic<br/>ordinal of<br/>Π¹₂-CA₀"]
  B -->|"Lean"| C
  C -->|"Lean + outside"| O
  O -->|"Lean + outside"| B
```

**All orders.** The standard matrices with n+1 rows are at most as long as the core of Rₙ⁺, for every n ≥ 1 [Lean]. So that core reaches at least the ordinal of Π¹ₙ-CA₀, and all orders together reach at least the ordinal of full *second-order arithmetic*, Z₂ [Lean + outside]. For n ≥ 3 no axiom system is known whose ordinal bounds the core from above [Open].

**Order 1.** The core of R₁⁺, the core of R₂ and the matrices with two rows all have the length that Gunnar Wilken calls *1^∞* [Lean]. These values were known before.

**Order 3 and higher.** In R₃ every pattern has exactly one *minimal covering*, and this is an exact copy of the pattern [Lean]. For higher orders minimal coverings are known to be exact only for up to three points [Lean].

### Maps that move ordinals

Renrui Qi's *basic Laver patterns* are finite tables. Each row records how an embedding moves finitely many points. The row (0,1,2,3), for instance, says that some embedding moves no ordinal below point 0 and sends point 0 to 1, 1 to 2 and 2 to 3. A fixed procedure replaces a table by others. If this always ends, the table has an ordinal, its *rank*; Qi also uses the procedure to define a function f.

Does it always end? Known proofs use large cardinals. An *ω-Erdős cardinal* is enough [Lean], which is far less than the *axiom I3* in Qi's paper. In the other direction, Z₂ proves neither "every basic Laver pattern has a rank" nor "f is defined everywhere", even if all true sentences of a certain simple form are added [Lean + outside].

**Diagram 3. What the ranks need.** A solid arrow means "implies". A dotted line ending in a cross means "does not prove".

```mermaid
flowchart TB
  Z["Second-order<br/>arithmetic Z₂"]
  E["There is an<br/>ω-Erdős cardinal"]
  J["Axiom I3 holds"]
  K["Every basic Laver<br/>pattern has a rank"]
  F["Qi's function f is<br/>defined everywhere"]
  G["Laver's function F is<br/>defined everywhere"]
  Z -. "does not prove" .-x F
  Z -. "does not prove" .-x K
  E --> K
  J --> K
  J --> G
  K --> F
```

For one class, *Mixed*, no large cardinal is needed: a program recognizes its members, compares their ranks and finds a standard form for each [Lean]. That these standard forms are free of infinite descent is equivalent, over a very weak axiom system, to a case of *Kruskal's theorem* on trees [Lean]. All their ranks lie below a certain ordinal *H*.

A smaller line treats *iterated ultrapowers* of one *normal measure*. Take two *levels* L_δ[U] built from such measures. If their iterates of one common long length have no infinite descent, one iterate is an initial part of the other [Lean]. What a pattern can see depends on its language. Patterns that speak only of the points of the iterates say nothing about the measure. With a constant and a function that marks a set, three points can tell whether the set is large [Lean]. With sums and two freely chosen moving maps, no program can decide which patterns occur [Paper; the main step is in Lean].

### One algebra?

If *Laver's function F* is defined everywhere, four families of names obey one list of laws [Lean]. They come from embeddings, *Laver tables*, *idempotent ultrafilters* and one *predilator*. The first three turn out to be the same family. Pure patterns of order 2 cannot obey all these laws with maps that respect ≤₁ [Lean]. So no common object for everything has been found.

## What is open

**Diagram 4. The state of each part.** A line joins neighbouring steps in the order of work. It means neither "implies" nor "is stronger than".

```mermaid
flowchart LR
  H1(["Patterns of<br/>resemblance"])
  H2(["Basic Laver<br/>patterns"])
  H3(["Measures"])
  A1["Orders 1 and 2<br/>WELL UNDERSTOOD"]
  A2["Order 3<br/>PARTLY: least copies<br/>known, length open"]
  A3["Orders 4 and higher<br/>PARTLY: lower bound for<br/>the length, exact copies<br/>up to 3 points"]
  B1["Class Mixed<br/>PARTLY: ranks known,<br/>least charts open"]
  B2["All of them<br/>PARTLY: ranks exist under<br/>a large cardinal"]
  C1["One normal measure<br/>PARTLY: can be seen with<br/>a marking function,<br/>no general program"]
  C2["Two measures<br/>NOT STARTED:<br/>written plan only"]
  C3["Strong, Woodin,<br/>supercompact<br/>NOT STARTED:<br/>first ideas only"]
  H1 --- A1 --- A2 --- A3
  H2 --- B1 --- B2
  H3 --- C1 --- C2 --- C3
  classDef good fill:#d5ecd4,stroke:#2e7d32,color:#111
  classDef part fill:#fdf0c4,stroke:#a67c00,color:#111
  classDef none fill:#e6e6e6,stroke:#666,color:#111
  class A1 good
  class A2,A3,B1,B2,C1 part
  class C2,C3 none
```

Among other things, a finished level needs a program that decides which patterns occur, a least copy for each, a comparison of the copies, a way back from patterns to embeddings, and exact strength. No level with moving maps passes the whole test. The main open questions:

- Does every basic Laver pattern have a rank without a large cardinal? Can one program name the rank of every pattern below H?
- Do patterns with short rows reach all large ranks? The first open length is 5. A program found the ranks of 2,292 of the 2,450 patterns with five such rows [Computed].
- A *chart* places a pattern on actual critical points. Does every Mixed pattern have a least chart? This is known for none. If F is defined everywhere, one fixed rule for the *completion* step always keeps a minimal chart minimal [Lean], but minimal is not yet least.
- Which embeddings show the same finite patterns? With two points and two maps built from each embedding, and all powers of these two maps, all of them do [Lean]. In general it is open.
- Is every *critical name* a critical point? If so, the four families are one.
- Is there a general calculus, with programs, for patterns that see the measure? For two measures there is only a written plan, and for strong, Woodin or supercompact cardinals only first ideas.

**Diagram 5. What the open questions would help with.** A dotted arrow means "an answer would help towards".

```mermaid
flowchart LR
  Q1["Does every Mixed<br/>pattern have a<br/>least chart?"]
  Q3["Can a program name<br/>the rank of every<br/>pattern below H?"]
  Q2["Which embeddings<br/>show the same<br/>finite patterns?"]
  Q4["How large do ranks<br/>get? Are short<br/>rows enough?"]
  Q5["Which axiom system<br/>bounds the core<br/>for n ≥ 3?"]
  Q8["Is every critical<br/>name a critical<br/>point?"]
  Q9["Which patterns that<br/>see a measure can a<br/>program handle?"]
  G1(["Least copies"])
  G3(["Comparison<br/>by a program"])
  G2(["The way back<br/>to embeddings"])
  G4(["Exact strength"])
  G5(["One algebra"])
  Q1 -.-> G1
  Q3 -.-> G3
  Q9 -.-> G3
  Q2 -.-> G2
  Q4 -.-> G4
  Q5 -.-> G4
  Q8 -.-> G5
```

## How far the work can be trusted

Language models wrote most of the proofs and texts: mainly sessions of Claude, with parts by others such as Gemini and Codex. A second reader, where there was one, was usually another session of the same model. **No person outside the project has read any of the proofs.**

Lean is the only independent check. It checks proofs. It does not check that the formal definitions mean what the words here say; that is left to a person.

The main result for order 2 also needs outside projects by hzyhhzy and A. P. Goucher. And one question about it is open: Wilken claims, without a printed proof, a bound for the same core that is smaller, as the project understands his notation. This is a question, not a correction.

Nothing here is claimed to be new.

# Glossary

A person is named where a source gives one. Words marked **(coined in this project)** have no other source known to the project.

## Orders and ordinals

- **Ordinal.** A number that marks a place in a line where counting may go on past infinity: 0, 1, 2, …, ω, ω+1, …, ω·2, …. Any falling sequence of ordinals stops after finitely many steps.
- **Well-order.** An order in which every non-empty set has a least element, so that no infinite sequence descends. Every well-order has the same shape as the ordinals below exactly one ordinal.
- **Order type (length).** The ordinal that a well-order has the shape of. In this text "at most as long as" compares order types.
- **Cantor normal form.** The way to write an ordinal as a finite falling sum of powers of ω, such as ω² + ω + 1. It gives finite names to all ordinals below ε₀, the first ordinal with ω^ε₀ = ε₀.
- **Veblen hierarchy.** A sequence of functions φ₀, φ₁, …, where φ₀(x) = ω^x and each later one lists the common fixed points of the earlier ones (O. Veblen, 1908). It names ordinals well beyond ε₀.
- **Collapsing notation; Buchholz's notation.** A way to name large countable ordinals with the help of uncountable ones, which are "collapsed" to countable values. W. Buchholz gave a widely used simple form (1986).
- **Well-quasi-order.** An order, possibly with incomparable elements, in which every infinite sequence has some earlier element that is below or equal to a later one.
- **Kruskal's theorem.** The finite trees are well-quasi-ordered by embedding: in every infinite sequence of finite trees, some tree embeds in a later one (J. Kruskal, 1960).

## Logic and proof theory

- **Elementary substructure.** A part of a structure that agrees with the whole on every statement of first-order logic about elements of the part.
- **Σₙ-elementary.** The same, asked only for statements that begin with at most n alternating blocks of "there is" and "for all", starting with "there is".
- **Second-order arithmetic, Z₂.** The axiom system for the natural numbers and all sets of them that can be defined in its language. It is not the ring of 2-adic integers, which has the same symbol.
- **RCA₀.** The usual weak base system: roughly, only sets that a program can decide are assumed to exist. A system equivalent to it is due to H. Friedman (1976).
- **Π¹ₙ comprehension, Π¹ₙ-CA₀.** The part of Z₂ whose sets are defined with at most n alternating blocks of quantifiers over sets, starting with "for all". Induction is assumed for sets only.
- **Proof-theoretic ordinal, |T|.** The least ordinal above all computable well-orders that the system T can prove to be well-ordered. The subject goes back to G. Gentzen, who found ε₀ for ordinary arithmetic. The outside projects used here define the ordinal with a wider class of orders; that this gives the same value is taken from the literature.
- **Π⁰₁, Σ¹₁ sentence.** A Π⁰₁ sentence says that all numbers pass a test that a program can carry out. A Σ¹₁ sentence says that there is a set of numbers with a property that speaks about numbers only.
- **Lean, mathlib.** Lean is a computer program that checks mathematical proofs written in a formal language. Mathlib is its large public library.

## Patterns of resemblance

- **≤ₖ.** α ≤ₖ β means that the ordinals below α, with their order and all the relations ≤₁, …, ≤ₙ, are a Σₖ-elementary substructure of the ordinals below β (T. Carlson; ≤₁ in 1999).
- **Rₙ, Rₙ⁺.** Rₙ is the structure of all ordinals with ≤, ≤₁, …, ≤ₙ. It is called *pure*. Rₙ⁺ also has addition. The two have different cores. Carlson's papers of 2001 and 2009 write R₁ and R₂ for the structures with addition.
- **Pattern (of resemblance), of order n.** A finite order with relations ≤₁, …, ≤ₙ that obey the simple laws these relations have on the ordinals (Carlson, 2001 and 2009).
- **Covering.** An order-preserving map from a pattern into another pattern or into the ordinals that keeps all its relations. New relations may appear (Carlson).
- **Minimal covering.** A covering in the ordinals none of whose points can be made smaller without making another one larger. It is *exact* if no new relation appears.
- **Isominimal.** A finite set of ordinals is isominimal if no other set with the same pattern lies below it point by point (Carlson).
- **Core.** The set of all ordinals that occur in isominimal sets (Carlson). With addition, only *closed* finite sets count: an element that is a sum of two smaller ordinals must be a sum of two smaller elements of the set. For orders n ≥ 3 the core has gaps, so its length and its supremum need not be the same.
- **1^∞.** Wilken's name for the length of the core of R₁⁺. It is the ordinal of Π¹₁-CA₀ (claimed by Carlson, 2001; proved by G. Wilken, 2007).
- **Compensation.** Carlson's conjecture, reported by Wilken, that addition in order n is worth one more order without addition. The project has it for n = 1, and one half for n = 2.

## Laver tables and basic Laver patterns

- **Left-distributive algebra.** A set with one operation that satisfies a·(b·c) = (a·b)·(a·c). Embeddings of a rank into itself form such an algebra when one is applied to another (R. Laver; also studied by P. Dehornoy).
- **Laver table.** The unique left-distributive operation on the numbers 1, …, 2ⁿ with a·1 = a+1, counted in a circle. The tables are due to R. Laver (1995).
- **Critical point.** The first ordinal that an embedding moves.
- **Laver's function F.** It says how many critical points of maps generated by one embedding lie below the n-th member of the sequence κ, j(κ), j(j(κ)), …. It has a second description by finite Laver tables. That F(n) exists for all n follows from the axiom I3; no proof without a large cardinal is known. F is not Qi's f. Its growth was studied by R. Dougherty (1993).
- **Basic Laver pattern.** A finite list of rows of numbers, each with a step, that records how finitely many embeddings move finitely many points (R. Qi, arXiv 2501.06733).
- **Step.** The number that goes with a row. A row with step ℓ says that its embedding sends each of its points to the one ℓ places further on (Qi: "step length").
- **Copying.** The operation that removes the last row of a pattern and puts moved copies of some earlier rows in its place (Qi).
- **Completion.** The operation that inserts into certain rows the points that the other rows require (Qi).
- **Rank.** The ordinal that measures how long the procedure of copying and completion can run on a pattern (Qi). It exists exactly if the procedure always ends.
- **Qi's function f.** A function of a pattern and a number, computed by the same procedure (Qi). It grows extremely fast.

## Large cardinals

- **Large cardinal axiom.** A statement that there is an infinite number with certain strong properties, whose existence the usual axioms of set theory cannot prove. Many such axioms say that there is an embedding that moves ordinals.
- **Measurable cardinal, normal measure.** A measure here sorts the subsets of a cardinal κ into large and small ones. It is *normal* if every function that lowers the points of a large set is constant on a large set. An uncountable κ that has such a measure on all its subsets is called measurable (S. Ulam, 1930).
- **Ultrapower, iterated ultrapower.** An ultrapower is a new structure made of functions, where two functions count as equal if they agree on a large set. Repeating the step along an ordinal gives an iterated ultrapower (H. Gaifman; developed by K. Kunen, 1970).
- **Level L_δ[U].** The sets built in δ steps from below, when each step may also ask whether a set belongs to U.
- **ω-Erdős cardinal.** A cardinal κ such that, however the finite subsets of κ are coloured with two colours, some infinite subset has only one colour among its pairs, one among its triples, and so on (P. Erdős and A. Hajnal, 1958).
- **Axiom I3.** There is an embedding, other than the identity, of some V_λ into itself. V_λ is the collection of all sets built before stage λ. This is one of the strongest axioms in use. It has nothing to do with the project's own label "I-1".
- **Strong, Woodin, supercompact cardinals.** Three kinds of large cardinals beyond measurable ones. The project has only first ideas about them.

## Tables and trees that shrink

- **Bashicu matrix.** A finite list of columns of numbers with a rule that replaces it by smaller ones (BashicuHyudora). R. Hunter proved in 2023 that the *standard* ones, those reached from certain starting matrices, are well-ordered. By A. P. Goucher's theorem all of them together have the length |Z₂|, and by hzyhhzy's those with n+1 rows have the length |Π¹ₙ-CA₀|.
- **Hydra.** A finite tree from which one cuts a top node, after which the tree grows new copies of what is left near the cut. The process always ends (L. Kirby and J. Paris, 1982). Buchholz (1987) put labels on the nodes. For labels from any well-order, with the least label at the ground, the project gives the exact ranks [Lean].

## Objects of the common algebra

- **Idempotent ultrafilter.** An ultrafilter sorts all subsets of a set into large and small. It is idempotent if combining it with itself gives it back. F. Galvin and S. Glazer used such ultrafilters for a short proof of Hindman's theorem (1975).
- **Dilator, predilator.** A dilator is a rule that turns every well-order into a well-order in a uniform way, fixed by what it does to finite orders (J.-Y. Girard, 1981). A predilator is such a rule for linear orders, without the promise that well-orders stay well-orders. Whether the project's predilator is a dilator is open.
- **Ptyx (plural ptykes).** The same idea one level up and beyond: rules that act on dilators, and so on (Girard). The project has no result about them.

## Words coined in this project

- **Mixed (coined in this project).** A class of basic Laver patterns written from a small language of terms. All of them have ranks, and a program can work with these ranks.
- **Chart (coined in this project).** A list of numbers that places the points of a pattern on critical points of the maps generated by one embedding, so that every row is true. It is tested in finite Laver tables. A chart is *least* if it is at most as large as every other chart at every place. It is *minimal* if no other chart is at most as large at every place.
- **C, H and U (coined in this project).** Three countable ordinals that bound ranks. C is the rank of the shortest Mixed pattern and also the length of the core of R₂, that is, 1^∞. H is the least upper bound of the ranks of Mixed patterns. U is the least upper bound of the ranks that occur in another class, the *stable* patterns.
- **Mover (coined in this project).** An embedding of some V_λ into itself that moves something.
- **Critical name (coined in this project).** A finite set of positions put into a critical point. The critical points are among these names; whether there are any others is open.
- **E and I (coined in this project).** Two systems of facts about finite lists of points in a well-order. A fact in E, for instance, says that every finite set of points has an order-preserving map that sends certain points to certain smaller ones and respects the facts among them. Roughly, the *first stage* is the least point below which every finite list has a copy. The *stage with parameters* also asks that points already below it stay fixed. Whether the two agree is open for both systems.
- **Pin (coined in this project).** In the system E, a fact that moves one point to a larger one below a still larger bound. Pins are used to describe how the two stages could differ.
