# Foothills N: termination by limits of copies

26 December 2026 · Claude (Opus 5.6), lane A. Lean: `RoadCrossRootFoothill{Limit,LimitRanks}` and, for the later sections, the modules named there, on top of `RoadFootBack` of lane B; built, no `sorry`, axioms propext, Classical.choice, Quot.sound. No tapes. Nothing is claimed to be new.

## 0. Test sheet: does the method apply to your system?

1. *Words that change at the end only.* A step takes the last letter a away, or puts a smaller letter b in its place and copies an end part t with it:  h t a → h (t b)…(t b).
2. *Letters.* Below each letter there are finitely many. Any partial order.
3. *What may be copied with b* is a set F(b) of words. A part of a word in F(b) is again in F(b).
4. *b is rare in F(b).* No infinite word over finitely many letters, all of whose beginnings are in F(b), contains b infinitely often.

**`Limit.wf_of_rare` [Lean].** If 1 to 4 hold, all runs end. The number of copies is free, and F need not be computable.

*Examples for 4.*
- t contains b at most k(b) times (`count_wf`). Letters smaller than b need not be counted. Lane B's `back_wf` counts them, so this is more general.
- t has bounded length.
- The gaps between neighbouring letters b in t get shorter from one to the next.
- The gaps fall in the sense of any well-founded relation (section 3).

## 1. The proof

It is lane B's, with "at most k letters" replaced by 3 and 4. A run without end leaves an infinite word x behind. Its late places are copies of earlier ones. By 4 each place is copied finitely often, so there is an infinite line of copies of copies. The rests of x along this line fall lexicographically and have a limit y. Some b is the new letter infinitely often on the line; by 3 all beginnings of y are in F(b), so by 4 a late part of y has no b. This part is again such a word, over fewer letters.

## 2. The infinite word is the whole truth [Lean]

Call x *live* if it has infinitely many places j < j′ < …, each followed by the next, such that: a part x[r, j) in F(x_j) ends at j, x repeats it with period j−r+1 up to j′, and at j′ the letter is smaller than the period says.

**`Limit.wf_iff`.** For every F and every well-founded order of letters: all runs end if and only if there is no live word. No hypothesis on F is needed.

So termination of such a system is a statement about one infinite word, without runs. Rareness (4) is a condition under which one sees that there is none.

*Rareness is not necessary [hand].* Letters 0 < 1, F(0) = all parts of 1010…. This is not rare. But all runs end: cut a word where two equal letters meet. A step either uses up a place "11", which never comes back, or replaces the last piece by pieces that are shorter, or as long but beginning with 0 in place of 1.

## 3. No ceiling [Lean]

**`LimitRanks.rank_le`.** For each well-founded T on ℕ there is a system over the letters 0 < 1 < 2 that satisfies 1 to 4 and has ranks at least those of T.

*Proof.* With 1 and 2 nothing is copied. With 0 one may copy parts of the words 2 0 1^m₁ 0 1^m₂ 0 … 0 1^mⱼ 0 with T m₂ m₁, T m₃ m₂, …. The word 2 0 1^m₁ 0 … 1^mⱼ 0 2 keeps a chain. The last 2 becomes 1^(m+1) with any m. Then the last 1 becomes 0 and everything before it is copied once, which brings a 2 back to the end. So the chain is longer by m.

Three letters are needed: over two letters the blocks of 1 never get longer, so by König's lemma only finitely many t can be copied from a given word on, and lane B's bound ω^ω applies [hand].

**What this says.** The method has no strength of its own that could run out. The height comes in through point 4, that is, through a well-foundedness that one must already know. If 4 is elementary (a count), so is the height.

## 4. What the method says about ranks [hand, from standard results quoted from memory]

Let o(F) be the rank of the relation "longer word in F(b) with one more b". Rareness over finitely many letters says exactly that this relation is well-founded.

*For a fixed number of letters: if o(F) < α and α is an ε-number, then all ranks are below α.* Reason: for a fixed number of letters the proof uses arithmetical comprehension a fixed number of times, relative to F. So ACA₀ proves "if F is rare, all runs end". From well-foundedness of α₀ < α one gets in this way only ranks below the next ε-number after α₀.

- If b is counted, o(F) is small and the ranks are below ε₀, as lane B found.
- By section 3 the bound α is reached as a supremum. So the method itself adds at most a step to the next ε-number, and the rest is o(F).

*My `Pieces` principle (foothills/G) does not give this.* It needs finitely many kinds of pieces, or ordered ones. Here a letter can read the word below it to any depth, so the kinds are words. This is point 4 of the test sheet in G, "not looked into", failing, and still all runs end. The two sheets are complementary: in G what is unread stays unread and ranks are bounded by the width; here the word is read, and rareness takes the place of the width.

## 5. For another system

Do not look for an ordinal first. Ask: what does a run without end leave behind, and which law does it obey? Write this law down so that the converse holds too, as in section 2. Then look for an operation (here: limit along copies) that leads from one such object to another one with less in it.

*What the method needs beyond words.* (i) What does not lie at the end stays, so that something is left behind. (ii) Every late place is a copy of an earlier one, up to a first difference where it is smaller. (iii) Each place has finitely many copies. (iv) A finite quantity that falls in the limit, here the set of letters. For (iv) finitely many letters are used; for infinitely many see lane B, outpost 14.

---

*Second climb, 26 December 2026. The sets F(b) of parts that may be copied are now given by finite automata.*

## 6. Rules by automata: undecidable, already for two letters

**Theorem.** There is no program that decides, for a finite automaton for F(0) over the letters 0 < 1, whether all runs end. [The passage from copying to edits: Lean. The machine: hand, tested by program.]

*Step 1: copying carries out edits* [Lean, `FoothillEdit.wf_iff_edit`, `FoothillTwo.wf_iff`]. An edit changes a finite word C = p a z into p b y, where b < a and y is an end part of C. The rule sees p, b and y, but not a and z. If the word ends with C ⊥ p a and the part y ⊥ p is copied, C ⊥ p b y ⊥ p b … appears. So one step copies, and the copied block has been edited. All runs of the copying system end if and only if all runs of the edits end. There is one condition (`Tidy`): an edit inside the part y just written must not take over a longer end part that contains y. For two letters the number m is the block 1^m 0 and the empty block is ⊥; then the first letter of y may come out smaller, and no rule may have an empty y.

*Step 2: edits carry out a machine* [hand]. The machine has finitely many counters. An instruction reads: if counter i > 0, move one unit from i to j ≠ i and go to n, otherwise go to n′. Whether such a machine has a run without end *from some starting position* is undecidable: let it simulate a two-counter machine from (0, 0) with a store of units and a store of fuel, one unit of fuel for each step, and put everything back and start again when the simulated machine stops. The number of units is constant. So there is a run without end if and only if the simulated machine stops.

- *Word.* X | B₁ | … | B_k | Y |, all marks | different. X and Y are records of control states, only the last letter counts. A block B_i is made of pieces U c T and U U c T; its value is the number of pieces U U c T.
- *Control.* Two records are needed because a rule does not see a. Y is changed with X in full view, X with Y in full view. If the letter is not written at the end but earlier, the record becomes shorter and its last letter is still right.
- *One unit less.* The second U of a piece becomes a mark m, and T | with what follows is taken over. Later m becomes c. The letter in question can only be a U. If an earlier U is taken, more units are lost, never fewer.
- *One unit more.* U, U, c, T are written one by one before the mark | of the block. There nothing else is possible.

So every run of edits is a run of the machine in which units may get lost. They get lost finitely often only, and after that the run is exact. `Tidy` holds, since every y begins with a mark |, or with a T just before one.

*Test* (`scratch/edits.py`). Two small machines that stop, one of them from two starting positions, and one that runs for ever; rules as regular expressions, linearly ordered letters. In the three cases that stop all reachable words were found (67, 3637 and 547), in the last case the search was cut off at 12000 (5000 with first letters that may come out smaller). No edit against the machine. `Tidy` was tested on fewer words: at most 700 for each machine, at most 250 with smaller first letters; no violation.

*What this says.*
- An exact condition in place of rareness that can be read off an automaton does not exist. Rareness itself can be read off.
- For the live word: no class of laws that can be checked by program comes with a computable bound for the description.
- *Compared with lane B's undecidable systems (NOTE-3).* There a word changes at both ends, all runs end, and reachability is undecidable. Here it changes at one end only, and the ending of runs is undecidable. What computes is the copying: the rule looks through the whole part before it is copied. With one end and finitely many parts all runs end, by rareness.
- *Not covered:* the ending of all runs from one given word; these machines have only finitely many positions from a given start.

## 7. Sets closed under parts: decidable, and the live word is simple

In section 6 the rule must see its part as a whole. Now let F contain with a word all its parts.

Compare infinite words lexicographically. Call x **top** if it is greater than each of its proper tails (an infinite Lyndon word, for the reversed order).

**[Lean, `FoothillLyndon`]**
- `top_of_live`: whatever may be copied, every live word has a top tail.
- `live_iff`: if everything may be copied, a word is live if and only if it has a top tail.
- `two`: over two letters, if the beginnings of a top word that stand before a 0 lie in F(0), there is a run without end.

**Theorem [Lean since the third climb: `FoothillTop.one_iff`, `two_iff`; section 10].** Let finitely many letters be linearly ordered and let one set P, closed under parts, serve for all letters (over two letters only F(0) counts). All runs end if and only if no top word has all its beginnings in P.

**For automata [hand].** If P is regular, this is decidable, and if P contains a top word, it contains one of the form s v v v …. Take an automaton for P in which every state is initial and final. If two different loops u, v pass through one state, some u…u v v v … has a top tail. Otherwise every infinite word of P ends in v v v …, with v the greatest of its rotations. *To decide it:* look for a state with two loops; otherwise, for each loop v, look for a path that reads a beginning of v v v …, then a greater letter, and still reaches this loop.

*Examples.* P = parts of 1 0 0 0 …: the word 1 0 0 0 … is top, so there is a run without end (1 0ⁿ 1 → 1 0ⁿ⁺¹ 1). P = parts of 1 0 1 0 …: no top word, all runs end, although P is not rare.

*Table* (`scratch/closed.py`, two letters; sets that agree on words up to length 9 are counted once). With at most two states 8 sets are rare, 10 have a top word, 5 have neither; with at most three states 32, 161 and 31. (`scratch/barrier.py` tested a step of the earlier proof by hand, which is no longer needed.)

## 8. What to take along for another system

- The question "do all runs end" is hard as soon as a rule may judge the unread part as a whole. If every part of a permitted part is permitted, it becomes a question about one word that is greater than its tails, and such words are simple.
- The live words of all these systems are of one kind. The rules decide only which of them can be reached.

---

*Third climb, 26 December 2026: trees; the exact condition in Lean; a direct bound for the ranks.*

## 9. Trees with one kind of node [Lean, `FoothillTrees`]

Write an ordered tree as the word of the heights of its nodes. The last leaf a falls away, or a part t that ends just before it is copied, each copy higher than the one before by δ:

    h t a → h t (t+δ)(t+2δ) …,   first letter of t+δ below a.

F(δ, t) says what may be copied; it is arbitrary. "The part up to an ancestor" means: the first letter of t is its only least one. δ = 0: the copies hang beside each other (hydra). δ > 0: each copy hangs on the one before.

**The law.** For a place p of an infinite word x let S_p be the tail from p, *measured from its own first letter*: x_p − x_p, x_(p+1) − x_p, …. Order these lexicographically.
- `wf_iff`: for every F, all runs end if and only if there is no live word.
- `top_of_live`: every live word has a place s with S_s > S_p for **all** later p. This is "greater than its own tails" for trees.
- `live_of_top`: the converse, if no late letter lies below x_s and the parts from s on may be copied. S_s > S_p for all late p is enough.

**Test cases.**
- *Copies beside each other, δ = 0, t up to an ancestor:* all runs end, whatever F permits, however far away the ancestor is [hand, from `Limit.count_wf`: the part contains the new letter only as its first one]. So for the usual hydra the condition "only the parent" is not what makes it end.
- *One node further with a raise* (`one_over`): the part from the node below the parent is copied, the leaf falls by one level. 0 1 1 … 1 2 has a run without end, with the word 0 1 1 1 …. So with one kind of node everything beyond δ = 0 already fails in its simplest case.
- *Lane B's systems* have jumps, that is, several kinds of nodes, and the leaf passes only nodes of its kind or higher. The law holds for them too, but it does not show that they end.

**Where it stops, and what is missing.** The order is not the obstacle: the law holds. Two things are missing for a condition like that of section 10.
1. *The greatest tail need not begin at an ancestor.* For words one may replace each copied part by its greatest rotation (section 10), because permitted parts are closed under parts. "Up to an ancestor" speaks about the place, not about the content, and is not closed. Example (`scratch/trees.py`): k, k+1, (k+3)^(k+1), k+5 for k = 0, 1, 2, … written one after the other is live with ancestors only, but no ancestor of late places has a tail above all late tails.
2. *Tails measured from their first letter can fall without end at one place.* In 0 5 0 4 9 0 8 13 0 … the tails from 0, 4, 8, … begin with 0 5 0, 0 5 −4, 0 5 −8, …. So falling tails may have a finite word as limit. Inside the tree at an ancestor this cannot happen, but then see 1.

*And for lane B's systems the method itself is too weak* [hand, with lane B's computed values]. For words, a given starting word has finitely many letters, their set falls, and finitely many arithmetical steps are enough; so ranks from one word stay below ε₀ if F is elementary. With raised copies the word 0 2 already has rank ε₀, and 0 2 2 more. No fixed number of such steps can be enough there. The missing property is a finite quantity that falls from a live word to its limit, in place of the set of letters.

*Open:* is there, whenever a run without end exists for ancestors only, also one whose word has a top tail at an ancestor?

## 10. Closed sets: the exact condition [Lean, `FoothillTop`]

`top_in`: let every F(b) be closed under parts. A live word with finitely many letters yields a letter b and a top word all of whose beginnings lie in F(b). With one set P for all letters this is exact (`one_iff`).

*Proof.* At each last visit take the greatest rotation of the copied part; let it begin at s_m. Its tail is greater than every later one as far as the copy goes.
- If one place is s_m infinitely often, the tail from there is top, and its beginnings may be copied.
- Otherwise s_m → ∞. Take the places v₀ < v₁ < … that are never undercut later. Their tails fall, and each difference shows before the next visit. So they have a limit y, and longer and longer beginnings of y are permitted. No tail of y is greater than y. If one were equal, y would be periodic; but the tails from v_i come down to y from above, and where such a tail is greater than y for the first time, its own shifted tail would be greater still. So y is top.

This needs no line of copies of copies, and no automaton.

## 11. A direct bound for the ranks [Lean, `FoothillBound`]

**Theorem (`rank_lt`).** Let P be closed under parts, over finitely many letters, and let no top word have all its beginnings in P. Order the finite words that are nowhere smaller than one of their tails, and that are permitted up to the last letter, as follows: v is below u if it is smaller at the first difference, or if it is longer and has a top beginning longer than u. This order is well-founded (`wf_R`). If its ranks are below K, **all ranks of the copying system are below ω^(ω^K)**.

*So the answer to the question about Lyndon words is yes, but not through the product.* The factors of a word do not see P, and taking off a letter can turn one factor into many (1 1 1 0 → 1, 1, 1). What works is to look at *every* place k from which the word up to its end is of this kind, not only at the beginnings of the factors. Give k the rank κ of the word from k on.
- From one last visit to the next, the place where the greatest rotation begins gets a smaller κ, finitely many new places come with κ below its old one, and no other κ rises.
- So Σ ω^κ falls (`mu_dec`).
- One more letter at the end costs at most ω^(sum), finitely often (`rank_snoc`). This gives the second ω.

No proof theory and no limit is used for the bound, only for the well-foundedness.

*Sets that differ from letter to letter* (`rank_lt_union`): the bound holds if no top word has all its beginnings in the *union* of the F(b).

**Not covered.** Rareness from three letters on. Example: F(b) = words with at most k letters b. The word 2 1 1 1 … is top and lies in F(0). There the order is not well-founded: 2 1 2 0, 2 1 1 2 0, 2 1 1 1 2 0, …. For these systems the letters have to be removed one after the other, and the bound "next ε-number" of section 4 stays the only one.

*Not sharp:* for P = words without 0, over 0 < 1, K = ω+1, so the bound is ω^(ω^(ω+1)); the ranks reach ω^ω only [hand]. How large K can be was not looked into.

---

*Fourth climb, 26 December 2026: what falls when copies are raised. General systems, one row, no tapes. Systems and words as in lane B's `RoadFootReachMono` and `NOTE-6.md`.*

## 12. A quantity that falls with every limit saves nothing from a certain height on

**The smallest case.** 0 2 calls 0 1 2 … n, and after that only the usual hydra is left. The quantity is the height n: one limit undoes one exponential ω^·, n limits are enough. So for 0 2 it is finite in every run, but not bounded.

**One limit undoes exactly one exponential** [Lean, `FoothillFall.run`]. Take any linear order, well-founded or not, and any endless descent t₀ > t₁ > … in it. The words t₀t₀, t₀t₁t₁, t₀t₁t₂t₂, … are a run of the copying system over this order, and its limit word is t₀t₁t₂…. So what a limit leaves behind below the exponent is *arbitrary*; no cleverer choice of the quantity gets around this.

**The least quantity.** Let a step lead from descents below a to arbitrary descents below b whenever f(b) < a. For one limit f = ω^·. If ω limits one after the other count as one step, f = ε; and so on along the Veblen functions φ_e. That these stronger steps act in this way is taken from the known theorems on ordinal functions and jumps [from memory, not proved here]; for f = ω^· it is `run`. Let Q_f(a) be the least ordinal that falls with every step.
- *Something is saved:* at the fixed point number c of f, c ≤ Q_f ≤ ω·(1+c) (`le_Q`, `Q_deriv_le`) [Lean].
- *Nothing is saved:* if a is a fixed point of the derivative of f, **Q_f(a) = a** (`Q_fixed`, `Q_veblen`) [Lean]. At Γ₀ this holds for every φ_e, e < Γ₀ (`Q_gamma`) [Lean].

With lane B's ranks (`NOTE-6.md`, section 2, computed) this gives, for copies raised from the parent (m = 0):

| Word | Rank | Quantity, one limit per step |
|---|---|---|
| 0 2 | ε₀ | ω |
| 0 2 2 … 2 (c+1 letters 2) | ε_c | at most ω·(1+c): number of letters 2, then a height |
| 0 3 | φ₂(0) | **φ₂(0), as large as the rank** |
| 0 (e+2), e ≥ 1 | φ_(e+1)(0) | as large as the rank; with steps of strength φ_e again only ω |

With m = 1, 0 3 has rank Γ₀, and none of these steps saves anything.

*So the answer to the question about the missing quantity:* neither the kinds that return, nor the least height that returns, nor the forests above it can do it, as long as the step is a limit. From 0 3 on the quantity has to be as large as the rank. This is about the method, not about the ending of the runs. *Limit of the statement:* it assumes that the quantity depends only on where the descent begins, and that it has to work for all descents below that point.

## 13. If the step may choose, the kind is enough [Lean, `FoothillKinds`]

The set of kinds is the right quantity after all, but for another step. For each kind v let W_v be the least class of forests that contains a forest
- as soon as it contains all its calls, if the last leaf stops inside the forest;
- if the last leaf has kind i+1 ≤ v and passes everything: as soon as it contains all forests with a member of W_i in place of this leaf.

W_v is defined from the W_i with i < v, and this number is all that falls. For the way from a bad forest to a smaller one, one chooses a member of W_i, and this asks about all runs at once. This is the method of Buchholz (1987) for his hydra; nothing in it is new. It is a control.

- `all_W`, `max_wf`: with greatest reach for all finite kinds, all runs end.
- `free_wf`, `bd_wf`: also with free choice of the stopping place, and for *every* bound m(i) on the reach, finite or not.
- So the hypothesis "the greater system ends" in lane B's `RoadFootReachMono` and `RoadFootReachCount` is now a theorem.

**The two roads side by side.** Limits: weak steps, but a quantity as large as the rank. Classes: a finite quantity, but each step is an inductive definition. By Buchholz's theorem the inductive definitions cannot be avoided in general [source, from memory].

## 14. Where it stops: a leaf that may pass what it becomes [Lean, `endless`]

A leaf of kind i+1 becomes a point of kind i. If it may pass points of kind i, there is a run without end:

    i(o iʲ(o))  →  i(o iʲ⁺¹(o)),   o a leaf of kind i+1.

So: over points of at least the own kind everything ends, one kind less and it does not. This is the old `one_over` of section 9 in general form.

**Open: the tables in between.** Let a table say for each kind of leaf which kinds of points it may pass. It ends if no leaf passes a smaller kind; it does not end if some leaf of kind i+1 passes kind i. *Not decided:* leaves that pass smaller kinds, but not the one they become. The smallest case: leaves of kind 2 pass points of kind 0 and stop at kind 1. *Why the proof of section 13 fails:* W₀ would need W₁, and W₁ needs W₀. A leaf that was to stop at an outer point can meet a copy of another point of that kind first. *Why it may end all the same:* no copied part of a path contains the kind of its new point; for words over finitely many letters this is enough (section 1).

## 15. Rare sets, letter after letter: not reached (outpost 11)

Two attempts, by hand.
1. *The order of section 11, with permission.* Let v = t c with t ∈ F(c). Put v below u if both agree as far as both go before c, and c is smaller than the letter of u at its place, or v is longer than u. For every rare F over finitely many letters this is well-founded: in a limit the last lowest places all carry permitted beginnings, one letter c returns, and that contradicts rareness. *But* between two copies that begin at a place, others that begin later change the rest behind it: 2 1 2 0, then 2 1 1 2 0. For these changes the place itself has no permission. So the ranks of the system with fewer letters would have to go into the order; I have no form for this.
2. *Translate into lane B's words with ordinal letters* (`Rule.wf`: the copied part contains only greater letters), with a code for each letter that depends on what stands before it. Impossible already for "no letter b in F(b)" over 0 < 1 < 2: in 0 1 0 1 0 … each letter would need a smaller code than the one before.

---

*Fifth climb, 26 December 2026: which leaves may pass which points. General systems, one row, no tapes.*

## 16. The criterion: draw an arrow i → v [Lean, `FoothillTables`]

A table says for each kind of leaf which kinds of points it may pass. A leaf of kind i+1 becomes a point of kind i. **Draw an arrow i → v if leaves of kind i+1 may pass points of kind v.**

| Arrows | Verdict | Where |
|---|---|---|
| no cycle | all runs end, with greatest reach and with free choice | `acyclic_wf`, `tab_wf` |
| i → i for some i | some run is endless, both ways | `tab_loop` |
| cycles, but only of length ≥ 2 | **open**; it looks as if all runs end | section 18 |

So smaller kinds may be passed: what counts is not the size of the kinds but that they can be put into some order. "No smaller kind is passed" (section 13) is the case where all arrows go upwards.

**The smallest case, "kind 2 passes kind 0 and stops at kind 1".** The arrow is 1 → 0. It depends on the leaves of kind 1:
- they do not pass kind 1 (for example, they stop at the parent): no cycle, **all runs end**;
- they pass kind 1, as in the usual rule: 0 → 1 → 0, open.

**Proof without cycle, by comparison.** Number the kinds so that lv(i) < lv(v) for each arrow. Write a point of kind k as

    N ( a₀ a₁ … a₍k₋₁₎  lv(k)( contents ) ),

N greater than all numbers, aᵢ a leaf of kind lv(i)+1; a leaf of kind k is the same without the last part. If a leaf of kind i+1 moves, let aᵢ move. It can pass all it should, since those points have numbers above lv(i), and N is always passable. It becomes a point of kind lv(i), and before it a₀ … a₍i₋₁₎ are left, which is exactly what a point of kind i needs. So each call is a chain of calls in a system in which no smaller kind is passed (`code_step`), and that one ends by section 13. No new classes are needed.

*Consequence [hand]:* each word of a table without a cycle has at most the rank of its code. So such tables give nothing above Buchholz's hydra with finite labels.

## 17. All tables on three kinds

Points of kind 0, 1, 2, leaves of kind 1 and 2 that may pass something: 64 tables. P(i) = kinds that a leaf of kind i may pass.

| Tables | Number | Verdict |
|---|---|---|
| 0 ∈ P(1) or 1 ∈ P(2) | 48 | endless [Lean] |
| otherwise, not both 1 ∈ P(1) and 0 ∈ P(2) | 12 | end [Lean] |
| P(1) = {1} or {1, 2}, P(2) = {0} or {0, 2} | 4 | open; if kind 2 occurs at leaves only: end [Lean], section 20 |

`scratch/tables.cpp` looks for a run in which a word returns enlarged. "Enlarged": siblings are inserted, or the contents of a point are lifted into a new point of the *same* kind; this is kept by the calls for every table [hand]. With starts of ≤ 3 letters and words of ≤ 8 letters it finds such a run for exactly the 48 tables.

## 18. The open case: cycles of length two

*(As it stood after the fifth climb. Largely answered in sections 19 to 21.)*

*Search, table P(1) = {1, 2}, P(2) = {0, 2}, one copy per call:* no word returns enlarged, for all starts of 4 letters (words up to 14 letters), all starts of 5 letters (words up to 11; 1,512 of the 10,206 starts up to 14) and 19,246 starts of 6 letters (words up to 10). In part of the cases the search was cut off by a limit on the number of words.

*Runs (`scratch/tables-runs.cpp`).* If leaves of kind 0 only fall away and every other call makes one copy, the run from each of the 1,134 starts with 4 letters ends; the longest, from 2 2 2 2, after 3,103,618 calls.

*Without copies beside each other all runs end [hand, sketch].* If leaves of kind 0 only fall away, the points to the left of the path are always pieces of the starting word, so there are finitely many. The path is then a word over finitely many letters. A part of the path that is copied never contains the kind of the new point: that is rareness with count 0, and section 1 applies. A loop i → i is exactly what breaks this. I have not written out the step in which the path enters an old piece.

*What is missing for the whole rule.*
1. With copies beside each other, the pieces on the left grow, and there are infinitely many of them. In the known cases (section 13) this is where the inductive classes come in.
2. The classes would be defined in a circle. The real reason: a leaf that was to stop at an outer point meets, in the copy, another point of that kind first. So its contents get a new partner.
3. *A reduction [hand].* Say that a new point v′ comes after v if the leaf that became v′ passed v or a copy of v. If in no run there is an infinite chain v₁, v₂, … of this kind, all runs end: use the ordinal ranks of the points in this order as kinds, and the code of section 16. (The proof of section 13 works for kinds from any well-order.) With arrows upwards the chain has at most as many members as there are kinds. With 0 → 1 → 0 the kinds alternate, and there is no bound from the kinds.

*The length of these chains (`scratch/tables-chain.cpp`; leaves of kind 0 only fall away, one copy otherwise):*

| Arrows | Starts of 2 letters | 3 letters | 4 letters |
|---|---|---|---|
| 0 → 1 (no cycle) | 2 | 2 | 2 |
| 1 → 0 (no cycle) | 2 | 2 | 2 |
| 0 → 1 → 0 | 3 (2 1) | 5 (2 2 1) | 7 (2 2 2 1) |
| 0 → 0 (loop) | grows with the run | grows | grows |

So with the cycle the chains are finite, but two members longer for each further leaf of kind 2. This fits: finite kinds are not enough for all words at once, ordinals may be. For the rule with copies beside each other the runs are too long to be followed to the end.

**Conjecture.** All runs end if and only if no leaf may pass what it becomes. Then a cycle of length ≥ 2 would not be what gives the endless run, only a loop is; and the tables with cycles could be stronger than Buchholz's hydra with finite labels, since point 3 needs ordinals as kinds.


---

*Sixth climb, 26 December 2026: tables with cycles. General systems, one row, no tapes.*

## 19. Raised copies only: exactly the tables without a loop end [Lean, `FoothillRaise`]

**`raise_wf`.** If leaves may only fall away or make raised copies (no copies beside each other), and no leaf passes a point of the kind it becomes, all runs end: any number of kinds, any cycles of length ≥ 2, any other permission. A loop is endless already with raised copies (section 14). So for this half of the rule the criterion is exact.

*The step that was missing in section 18.* A letter of the path is the point together with all that stands before it *and with what it contained when the path entered it*. The path never changes these contents without leaving the letter, so they can be kept as a memory. Then a call is

    h t a  →  h (t b)…(t b) t c₁ c₂ …,

where b is the letter of the new point and c₁, c₂, … is the way into the old piece before the leaf. Each of b, c₁, c₂, … is a smaller piece than a, and each cᵢ₊₁ a smaller piece than cᵢ. So the call is a chain of steps of a copying system on words: a → b, then b → c₁ c₁, the second c₁ → c₂ c₂, and so on (`enter`). The letter b does not occur in t: rareness with count 0 (`count_wf`).

## 20. The cycle 0 → 1 → 0 ends, with the whole rule [Lean, `FoothillCycle`]

**`cycle_wf`, `cycle_tab`.** Leaves of kind 1 do not pass kind 0; leaves of kind 2 pass kind 0 and stop at the first point of kind 1. Then all runs end, copies beside each other included, from every forest in which kind 2 occurs at leaves only (so from every row of leaves of kinds 0, 1, 2). For these starts all four open tables of section 17 are settled: they end.

*Not covered here (for one of the four tables see section 25):* starts in which a point of kind 2 has contents. Such a point can lose its contents and become a leaf of kind 2, and copies of it beside each other then raise the count below. Not covered either: cycles that need leaves of kind 3 (section 22).

**Proof: numbers read off when a point is made.** This is seed (b), and natural numbers are enough.
- m(X) = greatest number of leaves of kind 2 that stand in X one before the other, where points of kind 0 are opened and points of kind 1 are not. So m does not grow by copies beside each other.
- Fix M ≥ the size of the start. m stays ≤ M everywhere.
- A leaf of kind 2 behind the list S makes a point with number 2 m(S) + 1 (or 2M + 1, if its list is the contents of a point of kind 1 or the bottom).
- A leaf of kind 1 makes a point with number 2 m(what is copied).
- Kept by every call (`Iv`): a point of kind 0 has at least 2 m(contents); a point of kind 1 behind S has more than 2 m(S), and at least 2M + 1 if its list is the contents of a point of kind 1 or the bottom.
- From this: whatever a leaf passes has a greater number than the point it makes.

With the numbers as kinds this is a system in which no leaf passes a smaller kind. The code of section 16, now with a number for each point instead of each kind (`code`), leads to section 13.

*What it says about section 18.* The chains v₁, v₂, … have at most 2M + 2 members; the programs found 2m + 1 for m leaves of kind 2 and one of kind 1. The circle "W₀ needs W₁ needs W₀" is real for the kinds, but it is run through only finitely often, and the start says how often.

## 21. Cycles of this kind give no more strength [hand, from section 20]

Each start has at most the rank of its code, and the code uses finitely many labels, all < 2M + 3. So the tables with 0 → 1 → 0, from the starts of section 20, stay within Buchholz's hydra with finite labels. This contradicts the expectation at the end of section 18 that ordinals would be needed as kinds. Whether the cycle reaches beyond what the same words do without it is not known.

## 22. Cycles with leaves of kind 3 [computation]

Points of kinds 0, 1, 2; rows of leaves of kinds 0 to 3; leaves of kind 0 only fall away (so all these runs end by section 19), one copy otherwise. Longest chain (`scratch/tables-chain3.cpp`):

| Arrows | 3 3 | 3 3 3 |
|---|---|---|
| 0 → 1 → 2 → 0 only | 4 | 7 |
| 0 → 2 → 1 → 0 only | 7 | 13 |
| all but loops | ≥ 11, run not finished | |

For the largest table the longest chain from 3 3 was 10 after 100,000 calls and 11 after 60 million. No enlarged return for starts of 2 letters (words ≤ 11) and 3 letters (words ≤ 9), also with copies beside each other.

*Why the numbers of section 20 do not carry over.* A leaf that passes a point v of another kind below the top one makes a point whose contents contain v; so m(contents) can be larger than for v, and the new number is not smaller. And leaves of kind 2 now come back when a point of kind 2 loses its contents, so m would have to be an ordinal there.

*The lead of the sixth climb for cycles in which each leaf passes one kind (sum of two counts m(S) + m(C)) fails for the whole rule:* section 26.

**Conjecture, still open in general:** all runs end if and only if no leaf may pass what it becomes. Proved: without cycles (section 16), for raised copies only (19), for points of kinds 0 and 1 with leaves of kinds 0 to 2 (20).

---

*Seventh climb, 26 December 2026: can chains be infinite? General systems, one row, no tapes.*

## 23. Chains in the whole rule are not chains with raised copies only

Question: can an infinite chain of new points (each made by a leaf that passed the one before) in the whole rule be turned into an infinite run with raised copies only, by keeping one copy at each copy beside? Then section 19 would settle all tables without a loop.

**No, not with one copy, and not with a number of copies fixed in advance.** Chains use several copies of the same row.

1. *Smallest example, 0 → 1 → 0.* Start 2(0), a point of kind 2 with one leaf of kind 0. One call gives n leaves of kind 2 beside each other, n free. From a row of 1, 2, 3, 4 leaves of kind 2 the longest chains are 1, 3, 5, 7 (search, complete for 1 to 3). With one copy kept, the start gives only the leaf 2, and a chain of 1. So one start has chains without a common bound, and no natural number can serve as the count m of section 20.
2. *The same for the cycle 0 → 1 → 2 → 0, from rows of leaves.* Section 26.

What happens: when the chain leaves a copy, the next member can start from the next copy beside it, while the outer raised copies still hold the whole row. So the finite sets of choices have no bound; what falls is an ordinal.

**Consequence for the strength.** That chains are finite need not have a weak proof. In section 25 a point of kind 2 may hold any forest X of the system, and the count that limits the chains is ω ^ (rank of X).

## 24. Labels from any well-order [Lean, `FoothillLabels`]

**`hydra_wf`.** Buchholz's hydra with labels from any well-order (with a least element): a leaf of label κ takes any smaller label i and copies with it any part of the path whose labels are all greater than i; or it falls away; or it copies beside. All runs end. **`lb_wf`:** if points carry a kind and a label, a leaf of kind k + 1 becomes a point of kind k with any label below N, and leaves pass only points with greater labels than the one they get, all runs end.

So the reduction of section 18 is now a tool in Lean for ordinals: *to show that a rule ends, give a label to each new point, such that leaves pass only points with greater labels.* [Not in Lean: that "no infinite chain" always gives such labels.]

## 25. The cycle 0 → 1 → 0 with contents at kind 2: the table P(1) = {1}, P(2) = {0} ends from every start [Lean, `FoothillWall`]

**`wall_wf`, `wall_tab`.** Kinds 0, 1, 2 for leaves and points; leaves of kind 1 pass kind 1 only, leaves of kind 2 pass kind 0 only. All runs end, from every forest with kinds ≤ 2. This is one of the four tables left open in section 17, now without any condition on the start.

*Proof.* As in section 20, but m is an ordinal. Nothing passes a point of kind 2, so what happens inside it stays inside, and by induction on the forest its contents X have a rank ρ(X). Put

    m(S, 2(X)) = m(S) + ω ^ ρ(X),   m(S, 0(X)) = max(m(S), m(X)),   m(S, 1(X)) = m(S).

A copy beside turns 2(X) into finitely many 2(X′) with ρ(X′) < ρ(X), so m falls. The labels are 2 m + 1 and 2 m as before, now ordinals.

*Strength [hand, upper bound only].* With r points of kind 2 inside each other, the labels are below ordinals that belong to forests with r − 1. So the ranks stay below the limit of a, h(a), h(h(a)), …, where h(a) is the height of the hydra with labels below a. Whether the table gets there is open; if so, it is far above the hydra with finite labels, and it would be the first table here that is.

**The other three tables, {1, 2} / {0}, {1} / {0, 2}, {1, 2} / {0, 2}, with contents at kind 2: open.** Where the proof breaks: leaves inside a point of kind 2 can now get out of it and copy what stands outside into it. So the contents have no rank of their own. In the last table both leaves pass kind 2, and points of kind 2 are a supply: from 2(2 1) the longest chain is 5, from two of them side by side at least 9 (search); in the other three tables it is 3, and 3 or 4.

## 26. The smallest cycle of length three: a number from the leaves of kind 3 is not enough

Each kind of leaf passes one kind: 1 passes 1, 2 passes 2, 3 passes 0 (0 → 1 → 2 → 0).

*A game.* Follow a chain. A new member stands behind a row S, and the outer row of its contents is C. For the next member the two rows change places, and one of them is shortened to the part before the leaf that moves. With copies beside each other, that part may end with copies of the point in which the leaf stood, with smaller contents. The plans of this game are chains if they can be carried out (`scratch/tables-plan.py`; `scratch/tables-siblings.py` carries them out call by call).

| Start 3 2ᵐ 3, m = | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| plan, raised copies only | 3 | 7 | 7 | 7 | 7 | 7 | 7 |
| plan, one further copy beside | 3 | 9 | 12 | 15 | 18 | 21 | 24 |
| plan, two further copies | 3 | 24 | 51 | 102 | 201 | 396 | 783 |

Carried out in the real system: 9 for m = 1 and 12 for m = 2 with one further copy. The rest of the last two lines are plans only; for m = 3 with one copy and m = 1 with two the search did not manage to carry them out (limit of 1.5 million words for each member), which decides nothing. (Plans are not always longest: a search finds 12 for m = 1 with one further copy.)

- The number of leaves of kind 3 is 2 everywhere. With raised copies only the chains do not notice the leaves of kind 2; with copies beside they do. So **the sum m(S) + m(C) of counts of leaves of kind 3 cannot be the label**, and this lead is dead for the whole rule. In numbers: after the first call from 3 2 2 3 both counts are at most 1, so the labels 3 (m(S) + m(C)) + place are at most 8, nine values; but the chain that was carried out has eleven members after the first.
- If the plans can be carried out for every number of copies, chains from 3 2 3 have no common bound, and the label must be an ordinal here too. The growth, about 2ᵐ for two copies and linear for one, points to ωᵐ for 3 2ᵐ 3.
- No plan ran on without end, for both cycles of length three, m ≤ 6 and up to two further copies.

*What a proof would need:* an ordinal for a position of the game (two rows, the kind to move) that falls with each move for every number of copies, and then the check that calls outside the chain do not raise it.

**State of the conjecture.** "All runs end if and only if no leaf may pass what it becomes": still open. No endless run found. Proved: tables without a cycle; raised copies only; 0 → 1 → 0 from starts with kind 2 at leaves only; and for P(1) = {1}, P(2) = {0} from all starts.

## 27. The table with walls is weak: one uncountable cardinal is enough [hand; computation]

*Question (outpost 17).* In the table P(1) = {1}, P(2) = {0} the proof of section 25 gives a leaf of kind 1 a label 2 m + 1, where m counts what stands before it at kind 2, and m can be any rank that occurs inside. Does 2(X) 1 therefore reach the hydra with labels below the rank of X?

**Answer: no.** Every forest with kinds ≤ 2 has a rank below θ(ε_{Ω²}), Ω = ω₁, with one collapse θ to the countable ordinals. (All indices stay below Ω², since ω^(Ω+v) = Ω·ω^v with v countable.) [Corrected in section 31: it is above ψ₀(Ω₂), the rank of 0 3.] It is below the hydra with three kinds (the word 0 4 without bounds, lane D). From below: with kinds 0 and 1 only, the table *is* the hydra with two kinds, so the leaf 2 already has the rank of the word 0 3 without bounds. All points of kind 2 together, however deep, stay between 0 3 and 0 4.

*The idea.* Leaves of kind 2 pass kind 0 only, leaves of kind 1 pass kind 1 only. So a row is seen from outside in one of two ways: in a point of kind 0, or in a point of kind 1. What the one reading must treat as uncountable is closed off, and countable, in the other. Both readings can use the same Ω. A leaf that passes kinds 0 and 1 mixed would need a second cardinal; here no leaf does.

*The assignment.* Countable ordinals and ε_{Ω+j}, ω^(Ω+x); + is the natural sum; ⌊b⌋ is the greatest countable part of b, taken hereditarily; idx(b) is the greatest j with ε_{Ω+j} in b; idx′ is its uncountable part. Of θ only this is used: θ(a) is an ε-number, ⌊a⌋ < θ(a), and (*) b < a and ⌊b⌋ < θ(a) give θ(b) < θ(a). Put W(x) = ω^(Ω+x), and v(X) = θ(B(X)). For a row S k(X), with s the value of S in the same reading:

| point | B: at the bottom, in kinds 0 and 2 | A: in kind 1 |
|---|---|---|
| 0(X) | s + W(B(X)) | s + θ(W(B(X)) + ⌊s⌋) |
| 1(X) | s + ε_{Ω+i+t}, i = idx(s), t = θ(W(ε_{Ω+i′+Ω} + A(X)) + ⌊s⌋), i′ = idx′(s) | s + W(A(X)) |
| 2(X) | s + ε_{Ω+i+ω^(Ω+v(X))} | s + ε_{Ω+i+ω^v(X)} |

The rank of w is at most v(w).

*Proof that v falls with every call.* Say that a row x′ is under x in a reading R if R(x′) < R(x) and ⌊R(x′)⌋ < θ(W(R(x))).
1. If X′ is under X, in the reading that belongs to kind k, then S k(X′) is under S k(X), in both readings: by (*) the collapsed values fall, the rest is monotone.
2. Leaf of kind 0, copies beside: the contents fall, and W, θ(W(·) + ·) and ω^(·) absorb finitely many smaller copies, each made after the other.
3. ⌊A(T)⌋ < θ(b) whenever W(B(T)) < b and ⌊B(T)⌋ ≤ ⌊b⌋: by induction on T. So a row may pass from the bottom into a point of kind 1.
4. *Leaf 1 after S, stops at once* (reading B): S 0(S 0(… S)) stays below the next ε, ε_{Ω+idx(S)+t}, and has no new countable parts.
5. *Leaf 1 after S, passes points of kind 1 above P* (P in reading B, S in reading A). The leaf is worth W(0), and what it becomes, a θ, is countable, so A falls. Countable parts: P 1(Y′) has an index idx(P) + countable, so its value is below ε_{Ω+i′+Ω}, which stands in the value t of the point above P. By induction on the number of copies all new θ are below t. So t falls.
6. *Leaf 2 after S, stops at once in kind 1* (reading A): S 1(S 1(… S)) stays below the next ε.
7. *Leaf 2 after S, S in reading B* (at the bottom, in kind 2, or below points of kind 0). It becomes S 1(Y), with index idx(S) + countable, below idx(S) + ω^(Ω+v), so B falls. Countable parts: the new t's are collapses of ε_{Ω+i′+Ω} + A(…), and the stopping place collapses something with ε_{Ω+i+ω^(Ω+v)}, v ≥ 1, which is greater; the parts of the outermost row are there by ⌊s⌋ or by 3. ∎

*Computation* (`scratch/walls-size4.py`, `walls-size4-long.py`): the value falls for every call with n = 0, …, 3 from all forests with at most 6 points (396,405 calls), and for some 92,000 more calls along random runs, with up to 591 points. The test can fail: an earlier version with + in place of the power in θ failed at 1(0) → 1 1. (The first two versions used a wrong rule for calls; nothing from them is used.)

*Limits.* Not in Lean. The bound is not claimed to be exact. A likely exact picture, not proved: k leaves of kind 2 in a point of kind 1 are worth ε_{Ω+k}.

## 28. Where the label is lost, and what it means

- **The step.** S 2 becomes S 1(S 1(…)). The new points of kind 1 have different labels m in the proof of section 25, but no leaf ever tells them apart: a leaf of kind 1 passes them all, whatever their m, and a leaf of kind 2 stops at the first, whatever its m. In the hydra a leaf stops *between* two labels. So here the count m is no new kind; it only moves on to the next ε-number.
- **So `lb_wf` can overshoot.** Labels from a well-order show that runs end, but the size of the labels says nothing about the strength. The upper bound in section 25 (iterate the height of the hydra with labels below a) is correct and far too large.
- **A way to read strength off a table (a guess).** Cardinals are needed only where one leaf passes a mixed stretch of path. If the sets P(i) are pairwise disjoint, one cardinal might do for any number of kinds. Then a table with cycles would be weaker than the same number of kinds in order, and "position in place of letters" can work at most in tables where the sets P(i) overlap.

## 29. Disjoint tables: a value with one reading for each kind of leaf almost works for 0 → 1 → 2 → 0 [computation]

*Question (outpost 18).* Each kind of point is passed by at most one kind of leaf, and there is no loop. Is there a value with one uncountable cardinal that falls with every call? *Test:* the table 1 passes 1, 2 passes 2, 3 passes 0.

**Not settled. No assignment was found that falls at every call.** 58 versions were tried, each changed after the failures of earlier ones. The best, `scratch/disjoint-veb18.py`, still fails at rare calls. So termination of 0 → 1 → 2 → 0 remains open, and nothing here is a proof. Every failure is a failure of the assignment; it says nothing about an endless run, and none was found.

*The best version, in words.* One collapse θ. A point of kind j that stands in a row read for kind j is worth φ_j(Ω + b + ω^c): φ_j is the Veblen function of level j, b says where the next value of φ_j starts after the row before it, c is the value of the contents. In a reading for a higher kind the point is collapsed to a countable number. New against section 27 are two things:
- a Veblen level for each kind in place of ε-numbers for all. The 33 versions with ε-indices all failed (that they must is not proved);
- a second argument of the reading: the uncountable part of the rows already passed on the way in ("known"). A point that is worth no more than what is known outside counts short, by its collapse; otherwise a copy of the outer row inside would count twice.

*What was tested with this version.*

| table | test | calls or starts | failures |
|---|---|---|---|
| 0 → 1 → 2 → 0 | all forests with at most 5 points, n = 0, …, 3 | 175,969 calls | 0 |
| 0 → 1 → 2 → 0 | random forests, 3 2ᵐ 3, and runs from them | 67,683 calls | 0 |
| 0 → 1 → 2 → 0 | starts P 0(… parts of P …), made to hit weak places, n = 1, 2 | 350,147 starts | 6 |
| four kinds, 1 : 1, 2 : 2, 3 : 3, 4 : 0 | all forests with at most 4 points | 35,677 calls | 0 |
| the same | starts of the third line | 106,013 starts | 3 |
| P(1) = {1}, P(2) = {0} (settled in section 27) | at most 5 points; starts of the third line | 42,111 calls; 117,460 starts | 0 |

The first two lines had no failure for earlier versions that the third line refuted at once. **So no failure in a list of small forests is weak evidence here.** 146,078 of the 350,147 starts come from seeds that were also used to choose the version.

*The failing calls, shrunk* (`scratch/disjoint-hunt.py`):
1. 3 0(3 1(2(3) 1)) → 3 0(3 1(2(3) 0(3 1(2(3)))))
2. 3 0(2(2(3) 0(3) 1 0(0))) → 3 0(2(2(3) 0(3) 1 0 0))
3. four kinds: 4 0(2(3(4) 1 1)) → 4 0(2(3(4) 1 0(3(4) 1)))

*What they have in common* (read off the printed values of these three calls). The greatest leaf stands at the bottom, and a point 2(3), or 3(4), inside carries it again, so this point is known. The leaf that moves stands behind it. In the value before the call, the known point, or a leaf 1 behind it, enters only by a collapse. In the value after the call the same piece enters one new collapse in full, below a φ. So the new collapse is greater than the old one, and the value rises.

*Why repairs move the failure.* Counting such a piece in full before the call as well repairs call 1, but then 3 0(3 2(3) 2) → 3 0(3 2(3) 1(3 2(3) 1(3 2(3)))) fails (version 19, not committed; it also still fails at calls 2 and 3). Whether a known piece may count short depends on which leaf will later carry it off and where that leaf will stop. The pair (kind of the reading, what is known) does not contain this.

*Other disjoint tables.* The assignment is made for leaves k that pass k, and a greatest leaf that passes 0. For 1 : 1, 2 : 2 alone no failure was found in 14,670 starts. For six other disjoint tables without a loop it fails at small forests, for example at 2(1) → 2(0(2)) if 1 passes 2. This includes the second cycle of length three, 0 → 2 → 1 → 0 (1 : 2, 2 : 0, 3 : 1).

## 30. What is left of the idea

- The guess in section 28, that one cardinal is enough for disjoint sets, is neither proved nor refuted. The rare failures do not speak against it; they speak against a value that knows only the reading and one bound for what lies outside.
- Not tried: the assignment for every number of kinds, a hand proof, and classes in place of values for Lean (points 2 and 3 of the plan). They all need a rule for known pieces first.
- *Idea, not tested:* give the value to a place in the forest, not to a row: for each kind i keep the row at which a leaf that passes i would stop. Then "short or in full" is decided for each leaf separately, and the three calls above would be the first test.

## 31. The size of the table with walls is ψ₀(ε_{Ω²}) [hand; lower half also by program]

*Question.* P(1) = {1}, P(2) = {0}. Section 27 gives the upper bound θ(ε_{Ω²}). Is it reached?

> **Yes. The supremum of the ranks of all forests with kinds ≤ 2 is λ = ψ₀(ε_{Ω²}).** It is the limit of 0(2), 0(2(0(2))), 0(2(0(2(0(2))))), …
> **0(2) has rank φ₂(0) = ψ₀(Ω²). 0(2(2)) has rank ψ₀(ε_{Ω·β}), where β = ψ₀(ε_{Ω+1}) is the rank of the leaf 2 alone** (the Bachmann–Howard ordinal, the word 0 3).

With Ω₂ inside, ε_{Ω+a} = ψ₁(Ω₂·(1 + a)), so λ = ψ₀(Ω₂·Ω²).

*Correction to section 27.* It says that the bound is below ψ₀(Ω₂). That is wrong if ψ₀(Ω₂) is the rank of 0 3, as elsewhere in these notes: λ is above it. Right is: above 0 3 and below 0 4. The conclusion there, between 0 3 and 0 4, stays.

*What is not covered.* There is no exact value for every forest. Three versions for all forests failed (section 33). The exact values below are for a part F of the forests, which is enough for the supremum. Nothing is in Lean.

**Upper half.** Take for θ the least function with the properties used in section 27: θ(a) is the least ε-number γ > ⌊a⌋ with θ(b) < γ for all b < a with ⌊b⌋ < γ. *Claim:* if ψ₀(d) is normal and ⌊a⌋ < ψ₀(d), then θ(a) ≤ γ = ψ₀(d + ω^(Ω+a)). Induction on a: let b < a and ⌊b⌋ < γ. Then ⌊b⌋ < ψ₀(d′) for some normal d′ with d ≤ d′ < d + ω^(Ω+a), and d′ + ω^(Ω+b) is still below d + ω^(Ω+a), so θ(b) < γ. Hence θ(a) < λ whenever a < ε_{Ω²} and ⌊a⌋ < λ. In section 27 all B(X) are below ε_{Ω²}, so by induction every rank is below λ.

**Lower half: the part F.** (A proof without ordinals is in section 34; what follows here is the first sketch.) Closed rows C are rows of points 0(Z). Rows Z consist of points 0(Z), 1(C) and 2(C). F is closed under calls: a leaf 1 stands directly in a point 0 and stops there; a leaf 2 climbs through points 0 and stops at a closed row, which goes into a point 1.

*Values.* r(C) is a countable ordinal, Z a value that may be uncountable, i the index of the last ε-number up to what stands before:

| point | in a row Z after s | in a closed row |
|---|---|---|
| 0(Z) | s + ω^Z | ω^Z if Z is countable, else ω^(Ω+Z); r(C) is ψ₀ of the uncountable part of the sum, plus the rest |
| 1(C) | ε_{i + ω^r(C)} | does not occur |
| 2(C) | ε_{i + Ω·ω^r(C)}; the first leaf 2 is ε_Ω = Ω | does not occur |

So in a point 0, **k leaves of kind 2 are worth ε_{Ω·k}**, not ε_{Ω+k}. Values at fixed points need care: 0(1(0(2))) has the value of 0(2), not a greater one. The program treats these cases by a rule of its own (`eadd`).

*Why nothing is left out* (sketch, for rows whose ψ₀-arguments are normal). All functions in the table are continuous and strictly increasing in r(C), so it is enough to look at the place that moves.
1. Leaf 0: finite multiples of ω^x reach ω^(x+1), in sums and in indices.
2. Leaf 1 after S: S 0(S 0(…)) iterates x ↦ s + ω^x, with limit the next ε-number.
3. Leaf 2: the value is g(ε_{i+Ω}), g given by the points 0 around it. The calls give x₀, x_{k+1} = ψ₀(g(ε_{i + ω^(x_k)})). A normal e < g(ε_{i+Ω}) has countable parts below some x_k, by induction on its length, so e < g(ε_{i + ω^(x_k)}) for a later k. This is `cof` in `RoadFootDiag`.

*The supremum.* C₀ = ∅, C_{n+1} = 0(2(C_n)) has the value ψ₀(ε_{Ω·ω^r(C_n)}). A normal term below ε_{Ω²} with countable parts below r(C_n) is below ε_{Ω·ω^r(C_{n+1})}, so by induction on its length every normal ψ₀(a) < λ is passed. ∎

*0(2(2)).* The calls are 0(2(X_n)) with X_n = 1(1(…)), rows with kinds 0 and 1 only. In a point 2 such a row runs by itself, so only its rank counts, and the ranks of the X_n have the limit β. Since ω^β = β, the limit is ψ₀(ε_{Ω·β}).

| start | rank |
|---|---|
| 0(1) | ε₀ |
| 0(2) | ψ₀(Ω²) = φ₂(0) |
| 0(2) 0(2) | ψ₀(Ω²·2), the next fixed point of a ↦ ε_a |
| 0(2 0(2)) | ψ₀(Ω³) |
| 0(2 1), and the leaf 2 alone | ψ₀(ε_{Ω+1}) |
| 0(2 2) | ψ₀(ε_{Ω·2}) |
| 0(2(0)) | ψ₀(ε_{Ω·ω}) |
| 0(2(2)) | ψ₀(ε_{Ω·β}), β = ψ₀(ε_{Ω+1}) |
| all forests | λ = ψ₀(ε_{Ω²}) |

## 32. What the program says [computation]

`scratch/walls-exact.py`, the two conditions of `RoadFootDiag` (values fall; the next smaller value in the list is reached), calls with n < 9:

| forests | forests | starts with a value | not falling | left out |
|---|---|---|---|---|
| F, at most 7 points | 46,258 | 22,228 | 0 | 0 |
| F, at most 8 points | 335,768 | 133,709 | 0 | 0 |
| F and 2(X), X with kinds 0 and 1, at most 7 points | 61,203 | 27,238 | 0 | 0 |

- Forests without a value are those in which the program meets a sum or an index that swallows an earlier part. No call from a start with a value led to one.
- *Is every number named?* (`walls-exact-onto.py`) All 272 countable normal terms with at most 6 symbols below λ are values of rows in F with at most 8 points. With 7 symbols 17 of 630 were not found with 8 points; not followed further.
- *The values of section 27* (`walls-exact-old.py`): among all forests with at most 3 points 77 of 156 starts leave a value out (calls with n < 7), with at most 4 points 816 of 1,290. Part of this is only that different forests with equal rank get different values. But 0(2) and 2 have the *same* value there, and their ranks are φ₂(0) and ψ₀(ε_{Ω+1}). So the bound of section 27 is exact for the table and far too large for single forests.

*How the program came about.* Three versions for all forests failed, then I restricted the forests to F. There the formulas of the table did not change, but the arithmetic of sums and fixed points was corrected three times, with up to 7 points as the test. The lines with 8 points and with 2(X) had not been used before.

## 33. Why there are three readings, and what is open

- **Three readings, not two.** In a point 0 a leaf 1 stops and a leaf 2 goes on. In a point 1 it is the other way round. At the bottom and in a point 2 both stop. Section 27 joins the first and the third, and that makes 0(2) as large as 2.
- **Open: the exact value of every forest.** The three versions fail where a leaf 2 stands at the bottom before the moving place. Example: 2 0(2) → 2 0(1(2 0)). The first 2 is copied into a point 1 and counts there in another reading, so 2 0(2) is not the sum of its two points. (The version tried gave it such a sum, and the value rose.)
- The guess at the end of section 27, k leaves of kind 2 in a point of kind 1 are worth ε_{Ω+k}, is neither proved nor used.
- **For disjoint tables** (outposts 18 and 20): "short or in full" was the trouble there. Here it disappears for the forests of F, in which no leaf 1 can leave its row. The same restriction can be tried for 0 → 1 → 2 → 0; it would give lower bounds, not termination.

## 34. The lower half as a proof: normal rows, and three facts [hand; computation; the general theorem in Lean]

F, C and Z as in section 31. A *part* of a row is a contents X of a point 1(X) or 2(X) that is reached through points 0 only.

**Order.** A row Z is *big* if its first point is a 2, or a 0(Z′) with Z′ big. Let S be the beginning of a row Z that consists of points 2 and 1, and U the beginning of a row C that consists of points 0(Z) with Z big. Then Z is read as S followed by points 0(Z′), and C as U followed by points 0(Y), Y small. Rows are compared at the first difference; a beginning is smaller. For the pieces:
- S and S′: point by point, kind first, then contents. U and U′: point by point, by contents.
- 0(Z) and 0(Z′): by contents. **S against 0(Z): compare S with Z. U against 0(Y): compare the row 1(U) with Y.** Here 0(S) counts as S, and 0(1(U)) as U.

So the order is *not* "first difference, kind first": 0(1 0) is above 1, although 0 is less than 1.

**Normal form |C|.** Add the points from left to right. A new point removes all smaller pieces at the end. A point 1 or 2 is added to the greatest S that is at most the row so far. A point 0(Z), Z big, is added to the greatest U that is at most the row so far.

**Good.** (g1) In no row Z does something small stand in front of something big. (g2) All parts are good; and if X is a part of the point 0(Z) of C, and C ends with this X after everything behind it is taken away, then |X| < |C|, provided that Z is still big. *Normal*: good, and |C| = C.

> **Theorem.** All calls from good rows lead to good rows. **The rank of a good row C is the order type of the normal rows below |C|.** Normal rows are, one by one and in the same order, the normal terms below λ = ψ₀(ε_{Ω²}).

*Terms.* Read S as ε_i, i the sum of Ω·ω^r(X) for the points 2(X) and of ω^r(X) for the points 1(X) (Ω for a first leaf 2, ε₀ for a first leaf 1); 0(Z) in a row Z and 0(Y) as ω^(…); U as ψ₀ of the sum of the ω^(Ω+Z). These are the normal forms of ordinals with indices below Ω², and (g2) says that the ψ₀-arguments are normal. So the order is linear, and |C| is the value of the sums. All functions used are strictly increasing in the contents, and continuous.

*Fact 1: calls fall and stay good.* Two remarks first.
- **Cut lemma.** Let C be good and end with a part X, in a big point. If X′ is good and |X′| < |X|, then |X′| < |C′|, where C′ is C with X′ for X. *Proof.* Otherwise |X′| begins with some U₁ ≥ U′, U′ the U of |C′|. As |X′| < |X| < |C|, U₁ lies below the U of |C|. So U₁ agrees with U′ up to the place where the two differ, and has there a part X₁ with |X′| ≤ X₁. But U₁ is normal, so X₁ < |X′|. ∎
- *Inside a part.* If a call changes only the part X, to X′ with |X′| < |X|, then |C| falls, as all functions are strictly increasing, and C′ is good by the cut lemma.

1. *Leaf 0.* S 0 is the successor of S, and finitely many points j(S) are below one point j(S 0). For j = 1, 2 the new part S is below the row by the cut lemma. At the bottom the last point goes away.
2. *Leaf 1 after S.* S 0(S 0(…)) stays below S 1. The parts are parts of S again, and the row up to them is at least as great as before.
3. *Leaf 2 in the closed row C.* Let C₀ be C without the leaf, and C_{n+1} be C with 1(C_n) for the leaf. If |X| < |C|, then |C with 1(X)| < |C|: S 1(X) is below S 2; and if the point has become small, |X| < |C| is all that is needed, since the rows below U that are built from smaller parts stay below U. So all |C_n| < |C|. They increase, by induction, so the new part C_n is below C_{n+1}, and (g2) holds. (g1) is clear, since the new point is the last one.

*Fact 2: each normal s < |C| is at most |C′| for some call C′.* By continuity one looks only at the place that moves.
1. *Leaf 0:* what is below j(S 0) is below finitely many j(S). 2. *Leaf 1:* what is below the next S is below some S 0(S 0(…)).
3. *Leaf 2,* by induction on the size of s: let U₁ be the greatest U that is at most s. If U₁ differs from |C| before the moving leaf, s is below |C₀| or |C₁|. Otherwise s has at this place S 1(X₁) … 1(X_m) and then smaller things. The X_i are normal, shorter than s, and at most s. So all X_i ≤ |C_n| for one n, and s < |C_{n+2}|, since finitely many points 1(X_i) are below one point 1(C_{n+1}).

*Fact 3:* all runs end: `FoothillWall.wall_tab` [Lean], or the well-order of the terms.

*From the facts to the rank.* `Passing` does not fit as it stands: calls of a normal row pass s only up to normal form. Example: 0(2 1) calls 0(2 0(2)), 0(2 0(2 0(2))), … From the second on they are not normal, as 0(2 0(2)) is above 2, and the first 2 goes away only after everything behind it. So I added a second form in Lean, `RoadCrossRootFoothillPassValue.rank_eq`: good elements, a value |x| in a linear order, facts 1 and 2 for all good elements; the rank is the order type of what is below |x|. ∎

*What follows.* The ranks of the rows of F have the supremum λ. With the upper half of section 31: **the table with walls has size λ** [hand, one writer, no second reader]. The value of 0(2(2)) is not in F; it still rests on the argument in section 31.

*Program* (`scratch/walls-normal.py`, no ordinals in it): fact 1 with n = 0, …, 3; fact 2 as "the next smaller normal row of the list is passed", for every good row, with n < 9.

| rows | good | normal | calls | failures of 1 | failures of 2 |
|---|---|---|---|---|---|
| at most 7 points: 46,258 | 28,221 | 4,863 | 112,880 | 0 | 0 |
| at most 8 points: 335,768 | 184,525 | 21,313 | 738,096 | 0 | 0 |
| random starts that repeat parts of themselves, and runs from them: 1,007,632 | all | | 3,022,896 | 0 | not tested |

With at most 6 points the order is the same as that of the values of section 32, for all 1,142 normal rows. The definition of "good" was changed four times after failures, with at most 7 points and three seeds as the test. The rows with 8 points and the last line (other seeds) come afterwards. A condition that proved superfluous was then dropped; the numbers did not change.

## 35. The table 0 → 1 → 2 → 0 once more, without ordinals: normal rows from 3 3 … 3 [hand; computation]

**Termination stays open.** Three versions of a condition "good" were tried, as agreed. None passes all tests. Nothing below is a termination proof.

**Which part?** Points 3 without contents: no call makes a point 3, so this part P is closed. It contains the failing calls 1 and 2 of section 29. (Call 3 belongs to the table with four kinds.) A smaller closed part is St, the rows reached from 3 3 … 3; I call them *standard*. By the program below, the two failing starts are **not** in St. The assignment of section 29 fails in St all the same: 40 of 217,206 calls in runs from 3ᵐ, m ≤ 4. Smallest one found, with 17 points: 3 3 2(3 3 2(3 1(3 3 0(2(3 1(2(3) 1)))))), n = 1. So St is smaller, but the difficulty of section 29 is in it.

**The order.** Rows as written: first difference, kind first, then contents; a beginning is smaller; a leaf i is i with empty contents.
- *Every call falls in this order, from every forest* [hand]: a leaf i becomes a point i−1 or goes away; if a leaf 0 goes, the point around it gets smaller contents.
- **So "calls fall" is no evidence with this order. All the difficulty is in "well-order".** On all forests it is not one: 1 > 0(1) > 0(0(1)) > …
- What would be enough for termination from 3 3 … 3: St has no endless descent in this order.

*Which rows are standard?* The program goes from t = 3 … 3 to the first call t[n] ≥ s, and so on, until it meets s or jumps over it. A "yes" is always right, as it follows real calls. A "no" assumes that nothing is lost by taking the first n; as a check, 508,057 rows reached by random runs were all found.

**A condition that can be read off the row** (version 3; `scratch/cycle-normal.py`).
- (a) In a row no point is greater than the one before it.
- (b) For each point j(X), let R be the row, up to this point, in which a leaf j+1 would stop: go outwards through the points that leaf j+1 passes. Then X < R.
- (c) X began as a copy of such an R. So inside X everything up to the first difference from R is free. If the first difference is j(Y) against j(Y′) with Y < Y′, only the inside of Y is judged, against Y′. What stands behind is judged by (b) in its own place.

| test | version 1: (a), (b) | version 2: (b) in place, or with X in the place of R | version 3: (a), (b), (c) |
|---|---|---|---|
| all rows with at most 6 points (13,298 standard) | misses 7; first unstable call at 4 points | 140 too many | **good = standard** |
| calls from good rows, at most 6 points, n ≤ 3 | not stable | stable | stable, 53,188 calls |
| random rows that repeat parts, compared with standard | | 113,519 rows, 985 too many | 334,138 rows: 13 missed, 1 too many |
| calls in random runs and from random good rows | | 42,201 calls in runs, 0 failures; 343,428 from random rows, some not stable | 3,196,581 calls in runs, 8,547 failures (calls to rows that are not good, or such rows met) |

*Smallest failing call of version 3* (7 points; none with at most 6): 2(1(2 0(1(2 0)))) → 2(1(2 0(1(2) 1(2)))), n = 1. The first 1(2) is the first difference and is free by (c). The second 1(2) is its copy, stands behind the difference and is judged by (b), where it fails. There is a failure of the other kind, too: 3 3 0(2(3 1(2(3) 2(2(3))) 0(3))) is good and, by the program, not standard (13 points). So (c) is too strict in one place and too loose in another. For the first, "a point equal to the point before it is free" suggests itself; **not tried**, as it would be a fourth version.

*One more observation.* On the 13,298 standard rows with at most 6 points, the ordinal value of section 29 is strictly increasing in the order as written. So the two orders agree there; as section 29 says, small lists are weak evidence.

**What is needed for a proof.** (1) A condition that holds exactly on St, or on a closed part around it, and is stable under calls. (2) That the order as written has no endless descent there. For (2) an ordinal value must grow only between standard rows, which is less than section 29 asked, but its assignment fails that as well. (3) From 3 3 … 3 to all forests: open too; 3 2 3, for example, is not standard.

*Programs:* `scratch/cycle-normal.py N VERSION`, `scratch/cycle-runs.py MODE SEED SECONDS VERSION`.
