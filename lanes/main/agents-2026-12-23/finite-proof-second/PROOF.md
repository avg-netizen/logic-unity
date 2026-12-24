# From KT(Σ) to "no descending sequence in the canonical order": the paper proof in one text

23 December 2026 · Claude (Opus 5.6), subagent · Grade **[hand]**. Lean names are given so that each lemma can be compared with a checked proof about the standard numbers; they are not proofs in RCA₀.

**Not claimed.** No derivation in a formal system exists, for RCA₀ or any other theory. Nothing is said about independence, about the exact strength of KT(Σ) or of the conclusion, about tightness (no arrow is reversed), or about consistency strength. "RCA₀ proves" means below: an ordinary argument whose inductions and comprehensions are named and stay within RCA₀.

**Theorem.** RCA₀ proves: if KT(Σ), then the canonical codes have no infinite descending sequence; and their order is a strict linear order (this part without KT(Σ)).

**Marks.** The proof was put together from the notes `agents-2026-12-22/finite-proof-comparator/{NOTE,UPPER,CLOSE}.md`, the parts filled by the first auditor, and the Lean modules. **[2]** marks what is new in this text; it has *no second reader*. Everything without this mark was written by somebody else and reconstructed here. The list of the [2] parts is in section 11.
**[3]** marks what was added after the third reading (`finite-proof-third/NOTE.md`, gaps G1 to G5); each addition is one paragraph or list item that starts with [3], and all are listed at the end of section 11.

Module abbreviations: L1, L2, S2, W = `GeminiFiniteProof{L1,L2,S2,Wired}`; Sc, Or, No = `RoadFiniteProofAud{Scope,Order,Nota}`; Sec = `RoadFiniteProofSec`; Re, Up = `RoadFiniteProof{Reduce,UpChain}`.

## 1. The base theory and three tools

RCA₀ has Δ⁰₁-comprehension and Σ⁰₁-induction. Used freely: finite sequences have number codes; each primitive recursive (p.r.) function is total, its graph is a set, and its defining equations hold for all arguments, standard or not.

**Π-induction.** Σ⁰₁-induction gives induction for Π⁰₁ formulas. If a size |x| is p.r., then "∀x (|x| ≤ n → φ(x))" is Π⁰₁ when φ is, so there is also induction on the size, and strong induction. Every induction below is of this kind: the formula is "for all codes, a p.r. test". Number and set parameters are allowed; so inside the step from "below M" to "M" one may start a second induction with M fixed.

**Lemma R (recursion with changing arguments) [2].** Let g, h, S be p.r., S(n,x) the code of a finite set. Then the function with F(0,x) = g(x) and F(n+1,x) = h(n, x, F(n,·)↾S(n,x)) is p.r.; the finite function F(n,·)↾S(n,x) is given to h by its code.
*Proof.* Fix (n,x). Let D₀ = {x} and D_{j+1} = ⋃_{y∈D_j} S(n−j−1, y) for j < n: a primitive recursion whose values are codes of finite sets. Let t₀ = g↾D_n and, for k < n, let t_{k+1} be the finite function on D_{n−k−1} with t_{k+1}(y) = h(k, y, t_k↾S(k,y)). This is a primitive recursion on k, since S(k,y) ⊆ D_{n−k} for y ∈ D_{n−k−1}. Put F(n,x) = t_n(x). The equations hold because the tables for two starting points (n,x), (n′,x′) agree at each level k on their common arguments (induction on k, bounded formula, the starting points fixed). ∎
Two remarks. No bound on the values of F is needed. S must not depend on values of F; if the true arguments do, a larger set that can be computed beforehand serves.

[3] **Lemma R′ (no fuel).** Let h, S and a size |x| be p.r., S(x) the code of a finite set, and |y| < |x| for all y ∈ S(x). Then there is a p.r. function F with F(x) = h(x, F↾S(x)) for all x, and only one.
*Proof.* By Lemma R let G(0,x) = 0, G(n+1,x) = h(x, G(n,·)↾S(x)). Claim: |x| < n and |x| < n′ imply G(n,x) = G(n′,x). Induction on n; formula: for all x, n′ (Π⁰₁). n = 0: nothing to show. n+1: n′ = n″+1, and each y ∈ S(x) has |y| < |x|, so |y| < n and |y| < n″, and G(n,y) = G(n″,y) by the hypothesis. Now put F(x) = G(|x|+1,x). Then F(x) = h(x, G(|x|,·)↾S(x)), and for y ∈ S(x) both |x| and |y|+1 are above |y|, so G(|x|,y) = F(y). Uniqueness: two such functions agree at x, by strong induction on |x| (for all x, a p.r. test in the two functions). ∎ (`scratch/Gaps.lean`: `fuel_eq`, `fuel_free`.)

**KT(Σ).** Σ has constants a₀, …, a₃ and ternary symbols b₀, …, b₃. s ⊴ t is the p.r. test: aᵢ ⊴ aᵢ; s ⊴ bᵢ(t₁,t₂,t₃) if s ⊴ t_k for some k, or if s = bᵢ(s₁,s₂,s₃) with s_k ⊴ t_k for k = 1, 2, 3. KT(Σ): for each sequence (t_n) of closed terms there are i < j with tᵢ ⊴ t_j. (`Four.check`. The relation is the test itself, so derivations of s ⊴ t do not occur; `Four.check_iff` compares the two.)

## 2. Objects and functions

All objects are finite and coded by numbers; a family with index i < d is a finite sequence of length d.

**Notations** (below ε₀): 0 or ω^e·n + r with n ≥ 1 (n in binary). Operations in section 4. Below, e, f, g are notations in normal form.

**Sources**: seed | raise t | move p q K w; K = (K₀,…,K_{d−1}) is a sequence of sources, w a word (list of numbers). A letter i < d names the kid K_i, a letter d+l links to position l. *Scoped at d*: w[k] < d+k for all k < |w|. *Pure*: w[k] = 0 or 3 ≤ w[k] < 3+k. A source is *legal* if every word in it is scoped at its d. (Library: `Allowed (lower d w)`; the same by `scoped_iff`.)

**Scripts**: nil | say p | s;t (seq) | s^a (loop, a a script). *Base letters* of a script: the p of `say p` outside exponents. live(nil) = false, live(say p) = true, live(s;t) = live s or live t, live(s^a) = live s. cnf(nil) = 0, cnf(say p) = 1, cnf(s;t) = cnf s + cnf t, cnf(s^a) = cnf s ⊙ cnf a, where x ⊙ f is x·ω^f.
sel_i(s) keeps the base letters equal to i and replaces the others by nil; sel_{≠i}(s) does the opposite; exponents are not touched.
process i x t eliminates the letter i: process i x nil = x; process i x (say p) = x^(say 0) if p = i, else x;say p; process i x (s;t) = process i (process i x s) t; process i x (s^a), a dead: process i x s; a live, with b = sel_i s, c = sel_{≠i} s: (x;c)^(b^a) if b is live, else x;c^a.
read d [] = nil, read d (p::w) = process d (say p) (read (d+1) w).

**Expressions and sums.** Expression: seed | ⟨n; p, q; c⟩ with a stage n, expressions p, q and a sum c. Sum: a finite list of terms (o,e), o = none or an expression (*atom*), e a notation. Weight: wt seed = 1, wt⟨n;p,q;c⟩ = 1 + wt p + wt q + wt c; a term counts 1 plus the weight of its atom. The head expression hd(c) of a sum is the atom of its first term, or seed if c is empty or its first term has no atom.

**Comparator** cmp, with values <, ≡, >. −r is the reversed value. Terms: none is below each atom; (none,e), (none,f) compare as e, f; (a,e), (b,f) compare as a, b, and if a ≡ b as e, f. Sums: lexicographic, [] least. Seed is below each move. For u = ⟨n;p,q;c⟩ and any x define the scans
- s₃(u;x) = cmp(c, [(x,0)]);
- s₂(u;x) = > if q > x; s₃(u;x) if q < x; if q ≡ x: ≡ when c = [], else >;
- s₁(u;x) = s₂(u;x) if p < x, else >.

For u = ⟨n;p,q;c⟩, v = ⟨n′;p′,q′;c′⟩: cmp(u,v) = s₁(u;v) if n < n′; −s₁(v;u) if n > n′; for n = n′: s₂(u;v) if p < p′; −s₂(v;u) if p > p′; and if p ≡ p′: s₃(u;v) if q < q′, −s₃(v;u) if q > q′, cmp(c,c′) if q ≡ q′.
Note: s₃ looks only at the first term (a,e) of c: a < x gives <, a > x gives >, a ≡ x gives ≡ if e = 0 and c has no other term, else >. If c = [] or its first atom is none, s₃ is <.

**Operations on sums.** x ⊕ [] = x; for y with first term t: x ⊕ y cuts x before its first term below t and appends y. [] ⊙ f = []; for x ≠ [], x ⊙ 0 = x and x ⊙ f = [(o, e+f)] for f > 0, (o,e) the first term of x. x is *sorted* if no term is below the next one.
sum_K(s) for a script s and K₀,…,K_{d−1} expressions: sum(nil) = []; sum(say p) = [(K_p,0)] if p < d, else [(none,0)]; sum(s;t) = sum s ⊕ sum t; sum(s^a) = sum s ⊙ cnf a.
**Compile** p⟨n⟩: seed⟨n⟩ = seed; (raise t)⟨n⟩ = t⟨n+1⟩; (move p q K w)⟨n⟩ = ⟨n; p⟨n⟩, q⟨n⟩; sum_{K⟨n⟩}(read d w)⟩. (`toExpr`, `scriptToCnf`.) Sources are compared by cmp(p⟨0⟩, q⟨0⟩).

**Shape** (tree of a source): sh(seed) = a₂; sh(raise t) = b₃(a₀,a₀,sh t); sh(move p q K w) = b₂(sh p, sh q, A(read d w)) where A(nil) = a₀, A(say i) = sh K_i for i < d and a₁ otherwise, A(s;t) = b₀(A s, A t, a₀), A(s^t) = b₁(A s, E t, a₀) if s is live, else a₀; E is defined like A, with E(say i) = a₁ for all i.

**Tidy, print.** tidy(seed) = seed; tidy⟨i;a,b;c⟩: let w = ⟨i; tidy a, tidy b; tidy c⟩ (tidy of a sum: atom by atom); the result is tidy b if w ≡ tidy b, else hd(tidy c) if w ≡ hd(tidy c), else w.
Words: sh^a_n adds n to letters ≥ a. join(w,z) = w ++ sh³_{|w|} z; w^{(k)} = k copies joined, starting from []. pw(0) = []; pw(ω^a·k + b) = join((0 :: high(pw a))^{(k)}, pw b), where high sends 0 to 3 and 3+m to 4+m. dig_d(k,f) = k :: tg(pw f), tg sends letters < 3 to d and 3+m to d+1+m. digits_d(i,[]) = []; digits_d(i,(o,f)::s) = dig_d(i,f) ++ sh^d_{|dig|}(digits_d(i+1,s)).
real_i(seed) = seed; real_i⟨j;a,b;s⟩ = raise^{j−i}(move (real_j a) (real_j b) K (digits_{|s|}(0,s))) with K_k = real_j of the atom of s[k] (seed if none).
canon(p) = real₀(tidy(p⟨0⟩)).

**Tapes.** A tape is a list of rows (xs; m); a map on entries acts on xs only. |U| is the number of rows, slot U = |U|+4. node(j,k) = ((0,1,2,j,k,k+1); 3).
Stem (3 rows) = (0,1,2;1), (0,1,2,3;1), (0,1,2,3,4;2). F (5 rows) = (0,1,2,3,4,5;3), (3,4,5,6;1), (3,4,5,6,7;2), (5,6,7,8;1), (0,1,2,6,8,9;3).
rel^c_d: entry x ↦ x for x < 3, 3 ↦ 3+min(c,d), x ↦ x+d for x > 3. ⟦V⟧_j^A = A ++ rel^{j−3}_{j−4+|A|} V (tape A at j, then V).
Bl_P(j,k) = (3,4,j,k,k+1;2), node(j,k+1), (3,4,j,k,k+2,k+3;3), node(j,k+3), then rel^{k−1}_k P.
*Bases.* T₀(j) = (3,4,5,6;1), node(5,6) with entries ≥ 5 raised by j−5. T_{k+1}(j) is T_k(j) =: A, then Bl_[](j,j+|A|), then (3,4,j,j+|A|+2,j+|A|+4,j+|A|+5;3), then node(j,j+|A|+5).
*Rows.* R_k(seed) = F; R_k(raise t) = R_{k+1}(t); for a move let P = R_k(p), Q = R_k(q), L(j) = ⟦Q⟧_{j+|T_k(j)|} with A = Bl_P(j,j+|T_k(j)|), preceded by T_k(j); U = P ++ L(slot P), o = slot U; then append to U, for the letters of w from left to right with W the number of rows appended so far: for i < d the rows ⟦R_k(K_i)⟧_o^{L(o)} with entries ≥ o raised by W; for i = d+l the one row node(o+W_l, o+W), W_l the value of W before letter l.
print(p) = Stem ++ R₀(canon p).
[The clauses of this paragraph were compared with the library by `scratch/Defs.lean`.]

*Parser.* parse(U) = none unless U starts with Stem; else D(|P|−20, 0, P) for the rest P. D(m,k,P) = seed if P = F. Otherwise it is none if m = 0, or if P does not start with F, or if |P| < |T_k(5)|+19; else, with m = m′+1, it is M(P) if this is defined, else raise D(m′,k+1,P). M(P): for i = 0, 1, … < |P| take P₁ = P↾i, check that P begins with P₁ ++ T_k(slot P₁) ++ Bl_{P₁}(…,…), and that p = D(m′,k,P₁) is defined; then try the lengths of the next piece; undo its renaming, check that redoing gives the piece back, parse it by D(m′,k,·) as q; then read the remaining rows as a stream of events. An event is a *link* l (one row, as printed for d+l, l below the number of events before it) or a *kid* (a piece that starts with the fixed rows of a kid at the present place, followed by a renamed tape which D(m′,k,·) parses). The search goes on until some choice reads the tape to its end. The answer for events s₀,…,s_{d−1} is move p q K w with K_i the kid of s_i (seed for a link), and w[i] = i for a kid, d+l for a link l. (`Parse.descend`, `readMove`, `readStream`, `pack`; 20 = |T₀(5)|+18.)
[3] *Order of the choices.* The answer is always the first success in the following order; a choice succeeds only if everything after it succeeds too.
 (M) i = 0, 1, …, |P|−1. For i with P₁ = P↾i: if P begins with the fixed rows A = P₁ ++ T_k(slot P₁) ++ Bl_{P₁}(…,…) and p = D(m′,k,P₁) is defined, let Z be the rest of P after A and try the lengths n = 0, 1, …, |Z| of the next piece: if Z↾n passes the check of its renaming, q is defined, and the stream (below) for the rows V₀ of Z after the first n is defined, the answer is move p q K w from this stream. If no n succeeds, go to i+1.
 (St) The stream St(xs,V) has as arguments the list xs of the numbers of rows used by the events so far and the rows V still to be read; it starts with St([],V₀). If V = [], the answer is the empty list of events. Else let W be the sum of xs. First the links l = 0, 1, …, |xs|−1: l is possible if the first row of V is node(o+W_l, o+W), W_l the sum of the first l entries of xs; it leaves V′ = V without its first row. Then, if V begins with the rows L(o) with entries ≥ o raised by W, the kids: the lengths n = 0, 1, …, up to the number of remaining rows; n is possible if the next n rows pass the check of their renaming and D(m′,k,·) is defined on the piece with the renaming undone; it leaves the rows V′ after them. The first possible choice for which St(xs⌢(|V|−|V′|), V′) is defined gives the answer: its event, followed by the events of that stream. If there is none, St(xs,V) is undefined.
 M(P) comes before raise D(m′,k+1,P), as said above. (`readMove`, `Placement.read`, `readLine`, `readStream`; compared in Lean by the third reader, `Third.parse_t`.)
The proof uses only two things about the parser: it is a p.r. function, and what it returns is legal.

**Codes.** U is *recognized* if parse(U) is defined; src(U) = parse(U), or seed if undefined; tree(U) = sh(src U); Cov(U,V): both recognized and tree U ⊴ tree V. U is a *canonical code* if parse(U) is defined and print(parse U) = U. For canonical codes U ≺ V :⇔ canon(src U)⟨0⟩ < canon(src V)⟨0⟩. (`QiCode`, `before`.)

## 3. All these functions are total and p.r.

1. *Plain recursion on the code* (list, script, notation, tree, source): live, sel, cnf, sum_K, wt, hd, A, E, sh, ⊕, ⊙, tidy, copies, pw, digits, the operations on notations, the test ⊴ (on both terms; Lemma R with the pairs of subterms).
2. **process [2].** The clause for s;t feeds a value back as an argument, so Lemma R does not apply as it stands. But process i x t is a fold: let items(t) be the list of the `say p` and of the s^a with a live, from left to right, a loop with a dead exponent replaced by the items of its body. Then process i x t = foldl(step_i, x, items t), where step_i(x,say p), step_i(x,s^a) are the clauses above, without recursion (`Sec.process_fold`). So process, hence read, is p.r.
3. *Comparator.* Fuelled: at fuel 0 the answer is ≡; at fuel k+1 the clauses with fuel k. Lemma R with S = the at most nine pairs in the clause. cmp uses the fuel "sum of the weights + 1". Induction on the fuel (formula: for all pairs with weight below both fuels the two answers agree) gives the clauses of section 2 without fuel, (E0). (`L1.fuel_indep`, `cmpExpr_move_move`, `cmpCnf_cons_cons`.)
4. *A stage or place that changes*: p⟨n⟩, real_i u, T_k(j), R_k(p) [2 for the last two]. Lemma R with the size of the object, or k, as fuel; S = {(n+1,t)}, or the parts with the new stage. Here T is a function of the numbers (k,j), not a variable for a function; T_{k+1}(j) uses T_k only at j.
5. *Parser* [filled by the first auditor; the details here are 2]. For a tape U let C(U) be the finite set of tapes with at most |U| rows whose row lengths, second components and entries are at most the largest ones in U. C(U) is closed under initial and final parts and under undoing a renaming, because undoing sends an entry i to i, to 3 (only if i ≥ 3), or to i−n (`Sec.unjump_le`, `unshift_le`). So in D(m+1,k,P) the parser is called only at (m,k,V) and (m,k+1,P) with V ∈ C(P): Lemma R with this S; the true arguments depend on values already found, S does not. The stream inside a move is again Lemma R: fuel the number of rows left, argument (lengths xs of the events so far, rest V), S = all pairs with V a final part and xs a list of at most |U| numbers ≤ |U|; its parameters are p, q, k, P₁ and the finite table of D(m,k,·) on C(P). The library passes "what to do with the rest" as a function; here this is the search over the finitely many (xs,V).
6. The printer is then p.r. [2: the first auditor's list had `canonical` but not `print`, which the definition of a canonical code needs]. The word of a notation can be exponentially long, |pw f| + 1 ≤ (c+1)^s with c the largest coefficient and s the number of terms, hereditarily (`Sec.powerWord_length`); the bound is not needed, since pw is p.r. anyway.
7. [3] *The clauses without fuel for p⟨n⟩, real_i, R_k, printable.* These functions satisfy the clauses of section 2 as written, by Lemma R′. For p⟨n⟩ the argument is x = (n,p), its size the number of nodes of p plus the lengths of its words, S(n, raise t) = {(n+1,t)}, S(n, move p q K w) = {(n,p), (n,q), (n,K₀), …}. For R_k(p) the same with (k,p). For real_i(u) the argument is (i,u), the size wt u, S(i,⟨j;a,b;s⟩) = the pairs (j,v) with v = a, b or an atom of s; the same for the test "u is printable at i" of section 8. In all of them the first number changes, but the size of the second component goes down. T_k(j) needs no lemma: it is a primitive recursion on k with j fixed.
8. [3] *Values of trees.* val_n(x), defined in section 7, is p.r. as a function of (n,x), and its clauses hold as written there: Lemma R′ with the argument (n,x), the size "number of nodes of x", S(n,b₃(x₁,x₂,x₃)) = {(n+1,x₃)}, S(n,b_i(x₁,x₂,x₃)) = {(n,x₁),(n,x₂),(n,x₃)} for i < 3, S = ∅ for constants; h is made of ⊕, ⊙, hd and ord, which are p.r. (ord is a plain recursion on the tree). So "val_n x ≤ val_n y" and the like are p.r. tests, and the inductions of section 7 are Π-inductions.
9. [3] *The stream.* In item 5 the set S for the stream is too small when xs already has |U| entries. Take instead Lemma R′ for St (section 2) with the argument (xs,V), the size |V| and S(xs,V) = {(xs⌢(|V|−|V′|), V′) : V′ a proper final part of V}. This set is computed from the argument alone and has |V| elements. It contains every argument that is called: a link uses one row, a kid at least the |L(o)| ≥ 4 rows L(o), so V′ is a proper final part of V. A bound on the length of xs is not needed. (If one prefers the finite set of item 5: along the calls from St([],V₀) the sum of xs plus |V| stays |V₀| and all entries of xs are ≥ 1; so |xs| < |V₀| whenever V ≠ [], and a full list is reached only with V = [], where nothing is called.) The pieces given to D(m′,k,·) are parts of P with a renaming undone, so they are in C(P). The library uses the fuel |V₀|; since each call shortens V, fuel 0 is reached only with V = [], and the answer there is the same.
10. [3] *app* (section 8) is nested like process: app x (s;t) = app (app x s) t. With items(t) from item 2, app x t = foldl(σ, x, items t), σ(x,u) = x;u; induction on t, for all x. So app is p.r. (`scratch/Gaps.lean`: `app_fold`.) sk is a plain recursion on the script.

So recognized, canonical, Cov, ≺ are p.r. relations, and the canonical codes form a set by Δ⁰₁-comprehension.

## 4. Notations

Order: 0 is least; ω^e·n + r and ω^f·m + s are compared by e, f, then n, m, then r, s. *Normal form*, hereditarily: the leading exponent of r is below e. ins(e,n,x) = ω^e·n if x = 0; for x = ω^g·m + r it is x if e < g, ω^e·(n+m) + r if e = g, ω^e·n + x if e > g. 0+b = b, (ω^e·n + r)+b = ins(e,n,r+b). 0⊙f = 0, x⊙0 = x, (ω^e·n + r)⊙f = ω^{e+f} for f ≠ 0. [First auditor; reread: right.]

All laws are inductions on the notation with the others universally quantified (Π⁰₁).
- (N1) The order is linear, and ≡ is equality. (`No.cmp_refl`, `eq_of`, `cmp_swap`, `lt_trans`.) Trans: on a, by the cases of the first difference.
- (N2) (a+b)+c = a+(b+c): from ins(e,n,x)+c = ins(e,n,x+c), which follows by cases from ins(e,n,ins(f,m,x)) = ins(f,m,x) for e < f and ins(e,n,ins(e,m,x)) = ins(e,n+m,x). 0+a = a; a+0 = a for normal a. Normal forms are closed under +, ⊙. (`add_assoc'`, `add_zero`, `nf_add`, `nf_mul_pw`.)
- (N3) a ≤ a+b, b ≤ a+b, a < a+b if b > 0; a ≤ b ⇒ c+a ≤ c+b (ins is monotone in x); a ≤ b ⇒ a+c ≤ b+c for a normal. For the last: if the leading exponent of a is below that of b, then a+c is c or still has a smaller leading exponent than b; the case of equal exponents by induction and monotonicity of ins. (`le_add_right`, `le_add_left`, `lt_add_of_pos`, `add_le_add_left`, `add_le_add_right`.)
- (N4) (a⊙e)⊙f = a⊙(e+f) for normal e; ω^{e+f} = ω^e⊙f; 1⊙f = ω^f; a⊙f > 0 iff a > 0; a ≤ a⊙f; ω^f ≤ a⊙f if a > 0; a ≤ b, e ≤ f ⇒ a⊙e ≤ b⊙f for a normal; a < ω^a. (`mul_pw_assoc`, `pw_add`, `one_mul`, `mul_pw_pos`, `le_mul_pw`, `pw_le_mul_pw`, `mul_pw_mono`, `lt_pw`.) The last: e < ω^e·n + r by induction on e.
- (N5) ω^a·k + b in normal form is the k-fold sum of ω^a, plus b. (`oadd_eq`.)
- (N6) s is live iff cnf s > 0. On the script, from N3, N4. (`S2.live_iff_cnf_pos`.)

The Lean modules L1, L2, S2 take these laws from ordinals; each use there is one of N1–N5 (`No.laws_add`, `laws_pow`, `oadd_eq`). [Checked in this reading.] Two inductions there, `L2.nonote_lt_pow` and `S2.repr_addCopies`, even have a formula about ordinals; in their places stand a < ω^a of N4 and N5.

## 5. L1: the comparator is a total preorder

**(E1)** cmp(u,v) = −cmp(v,u), for expressions and sums; hence cmp(u,u) = ≡. *Induction* on wt u + wt v: the clauses are mirror images. (`L1.cmpExpr_swap`.) From now on u ≤ v means cmp(u,v) ≠ >, and "not u < v" is "v ≤ u".

**(P)** s₁ ≠ > ⇒ s₂ = s₁ ≠ > ⇒ s₃ ≠ >; s₁ = < ⇒ s₂ = < ⇒ s₃ = <. From the definition; if q ≡ x and s₂ ≠ >, then c = [] and s₃ is <.

**(A) Scan lemma.** For a move u and any x: s₁(u;x) = > ⇒ u > x; s₁(u;x) = ≡ ⇒ not u < x. (`L1.scan_aux`.)
*Induction* on wt u + wt x (formula: for all u, x of weight at most m). Only (E0), (E1) are used, no transitivity. For x = seed: u > x. Let x = v = ⟨n′;p′,q′;c′⟩, u = ⟨n;p,q;c⟩; a, a′ are the first atoms of c, c′ if they exist. The hypothesis is used at (u,z), z ∈ {p′,q′,a′}, at (v,y), y ∈ {p,q,a}, and also in the reverse form: v ≤ y ⇒ s₁(v;y) ≠ >, and v < y ⇒ s₁(v;y) = <.

*(D1) If s₁(u;v) = > then s₁(v;u) = <.* There is y ∈ {p,q,a} with one of:
 (i) v < y, and s₁(u;z) = > for all z < y [y = q > v; or y = a > v];
 (ii) v ≤ y, and s₁(u;z) = > for all z ≤ y [y = p, not p < v; y = q ≡ v and c ≠ []; y = a ≡ v, and the exponent of a is positive or c has a second term].
 In (i), v < y gives s₁(v;y) = < by the hypothesis, so p′, q′, a′ < y. In (ii), s₁(v;y) ≠ >, so p′, q′, a′ ≤ y. In both cases s₁(u;z) = > for z = p′, q′, a′, and the hypothesis at (u,z) gives z < u. So s₁(v;u) = <.
*(D2) If s₁(u;v) = ≡ then s₁(v;u) ≠ >.* Now y = q ≡ v with c = [], or y = a ≡ v with c = [(a,0)]; and s₁(u;z) = > for z < y, s₁(u;z) ≠ < for z ≡ y. The hypothesis at (v,y) gives s₁(v;y) ≠ >: p′ < y; q′ < y, or q′ ≡ y and c′ = []; and in the first case a′ < y, or a′ ≡ y and c′ = [(a′,0)]. A part z < y is below u, a part z ≡ y is ≤ u, by the hypothesis at (u,z). So s₁(v;u) is < or ≡.
*Conclusion.* n < n′: cmp(u,v) is the scan. n > n′: D1, D2. n = n′, p > p′: cmp(u,v) = −s₂(v;u); D1, D2, (P). p < p′: s₁(v;p) = > since not p′ < p, so p < v and cmp(u,v) = s₂(u;v) = s₁(u;v). p ≡ p′: again p < v. If q > q′: −s₃(v;u), with D1, D2, (P). If q < q′: s₁(v;q) = >, so q < v, and cmp(u,v) = s₃(u;v) = s₁(u;v).
If q ≡ q′: s₁(v;q) is > unless c′ = [], and then it is ≡ or >; so q ≤ v, and q ≡ v only if c′ = []. Now cmp(u,v) = cmp(c,c′).
 — q ≡ v: c′ = []. If the scan is >, c ≠ [], so c > c′. If it is ≡, c is not below [].
 — q < v: the scan is s₃(u;v), and it is not <, so c starts with an atom a ≥ v. If c′ = [] or c′ starts with none, c > c′. Let c′ = (a′,e′)::r′. If a > v, then v < a, so a′ < a by the hypothesis at (v,a), and c > c′. If a ≡ v, then s₁(v;a) ≠ >, so a′ < a and c > c′; or a′ ≡ a, e′ = 0, r′ = []. In this last case: if the scan is >, the exponent of a is positive or c has a second term, so c > c′; if it is ≡, c = [(a,0)] ≡ c′. ∎

**(Parts)** For u = ⟨n;p,q;c⟩: p < u; q ≤ u; q ≡ u only if c = []; c ≤ [(u,0)]. By (A) at x = u, since not u > u. (`L1.parts_*`.)

**(Tr) Transitivity.** u ≤ v ≤ w ⇒ u ≤ w. (`L1.trans_aux`.)
*Induction* on M = wt u + wt v + wt w. Below M also: a < b ≤ c ⇒ a < c, and a ≤ b < c ⇒ a < c (else c ≤ a, and b ≤ c ≤ a or c ≤ a ≤ b contradicts the strict premise; the same weight). Seeds are trivial. Order the keys (n;p,q) lexicographically.
 1. key(v) < key(u). u ≤ v says that some s_i(v;u) is not <, so s₁(v;u) ≠ < by (P): some part y ∈ {p′,q′,a′} of v has u ≤ y. By (A) for (v,w), y ≤ w. Hypothesis at (u,y,w).
 2. key(w) < key(v). In the same way a part y of w has v ≤ y; the hypothesis at (u,v,y) gives u ≤ y; so s₁(w;u) ≠ <, and by (A) not w < u.
 3. Else n ≤ n′ ≤ n″. *(M)* s₁(u;w) ≠ >: s₁(u;v) ≠ > by (A). p < v ≤ w gives p < w. If q ≡ v then c = [] and q ≤ w. If q < v then q < w, and a < v gives a < w, while a ≡ v means c = [(a,0)] and gives a ≤ w. If n < n″, cmp(u,w) is s₁(u;w). If n = n″, all stages are equal and p ≤ p′ ≤ p″. p < p″: s₂(u;w) ≠ >. p ≡ p″: then p ≡ p′ ≡ p″ and q ≤ q′ ≤ q″. q < q″: s₃(u;w) ≠ >. q ≡ q″: then all q are equivalent and c ≤ c′ ≤ c″; the lexicographic order on sums is transitive when it is transitive on the atoms, whose weights are below M (second induction, on the length of c, M fixed; N1 for the exponents). ∎

**L1.** U ≺ V ≺ W ⇒ U ≺ W: (Tr) in the strict form for the three expressions canon(src ·)⟨0⟩. (`Sc.before_trans_free`.)

So ≤ is a total preorder on expressions, on terms and on sums; u ≡ v iff u ≤ v ≤ u; and ≡ may be replaced on either side.

**(Mono)** n ≤ n′, p ≤ p′, q ≤ q′, c ≤ c′ ⇒ u = ⟨n;p,q;c⟩ ≤ v = ⟨n′;p′,q′;c′⟩. By (Parts) for v: p < v, q ≤ v, c ≤ [(v,0)]; and if q ≡ v then q′ ≡ v, so c′ = [] and c = []. So s₁, s₂, s₃(u;v) are not >, and the clauses that can occur give ≤. No induction. (`L2.CmpPreorder.cmpExpr_move_mono`.)

## 6. (5) and (6): the operations on sums

x, y, z are sums; the inductions are on a list, all other sums universally quantified. t is the first term of y.
- (5a) x sorted, x = h::x′ ⇒ x′ < x. (`ChainSorted.tail_lt`.)
- (5b) x, y sorted ⇒ x⊕y, x⊙f sorted; so sum_K(s) is sorted, on the script. (`cnfAdd_sorted`, `cnfMulPow_sorted`, `scriptToCnf_sorted`.)
- (5c) x ≤ x⊕y. On x: if x = [] or its first term is below t, then x ≤ y = x⊕y; else the first terms agree. (`cnfAdd_le_left`.)
- (5d) y sorted ⇒ y ≤ x⊕y. On x: first term h of x below t: equal. h > t: clear. h ≡ t: compare the tails: y′ < y by (5a), y ≤ x′⊕y by hypothesis. (`cnfAdd_le_right`.)
- (5e) x ≤ x′, y ≤ y′, y sorted ⇒ x⊕y ≤ x′⊕y′. *Left:* on x. x = []: (5d). First terms h ≤ h′. h < t: x⊕y = y ≤ x′⊕y. h ≥ t: then h′ ≥ t; h < h′ is clear, h ≡ h′ by hypothesis. *Right:* on x, first terms t ≤ t′ of y, y′ (y = []: (5c)). h < t: then h < t′. h ≥ t and h < t′: clear. h ≥ t′: hypothesis. (`cnfAdd_mono`.)
- (5f) x ≤ x⊙f; x ≤ y, f ≤ g ⇒ x⊙f ≤ y⊙g. By cases; for equivalent atoms with exponents e ≤ e′ use e+f ≤ e′+g (N3), and e < e′+g if f = 0 < g. (`cnfMulPow_le`, `cnfMulPow_mono`.)
- (5g) sum_K(s) ≠ [] iff s is live; K_i ≤ K′_i for all i ⇒ sum_K(s) ≤ sum_{K′}(s). On the script. (`scriptToCnf_ne_nil_iff`, `scriptToCnf_mono_kids`.)

**(6) Pure sums.** PB(x,a): x = [] iff a = 0; and if x ≠ [] its first term is (none,e) with ω^e ≤ a. Then PB(x,a), PB(y,b) ⇒ PB(x⊕y, a+b) (the first term is that of x or of y; N3), and PB(x⊙f, a⊙f) (ω^{e+f} = ω^e⊙f ≤ a⊙f; N4). If x ≠ [] and PB(y,b), then y ≤ x⊙b: if y ≠ [], then b > 0, x⊙b = [(o,e₁+b)], and either o is an atom, or e < ω^e ≤ b ≤ e₁+b by N4, N3. (`pureBound_cnfAdd`, `pureBound_cnfMulPow`, `pureBound_le_cnfMulPow`.) This replaces (C3) of the older notes, a claim that was only tested; it is not used.

## 7. (C0), (7), (b*): the embedding of trees does not lower the value

**Values.** For trees x and stages n: ord a₁ = 1, ord b₀(x,y,·) = ord x + ord y, ord b₁(x,y,·) = ord x ⊙ ord y, ord = 0 otherwise. val_n(a₀) = val_n(a₃) = [], val_n(a₁) = [(none,0)], val_n(a₂) = [(seed,0)]; val_n b₀(x,y,·) = val_n x ⊕ val_n y; val_n b₁(x,y,·) = val_n x ⊙ ord y; val_n b₂(x,y,z) = [(⟨n; hd val_n x, hd val_n y; val_n z⟩, 0)]; val_n b₃(·,·,z) = val_{n+1} z.

**Three tests [2]**, p.r. by recursion on the tree. In L2 two inductively defined relations stand here; one, `ShapeSubterm`, has a premise "for all n", and its clause for b₂ says "there is a source with this shape", so it is not visibly decidable, and a formula that asserts it is not visibly Π⁰₁.
- lv(x), "live": a₁, a₂ yes, a₀, a₃ no; b₀: lv x or lv y; b₁: lv x; b₂: yes; b₃(·,·,z): lv z.
- Ex(x), exponent: a₀, a₁; b₀(x,y,a₀) with Ex x, Ex y; b₁(x,y,a₀) with Ex x, Ex y, lv x.
- Am(x), amount, and Src(x), tree of a source. Src: a₂; b₂(x,y,z) with Src x, Src y, Am z; b₃(a₀,a₀,z) with Src z. Am: the trees in Src; a₀, a₁; b₀(x,y,a₀) with Am x, Am y; b₁(x,y,a₀) with Am x, Ex y, lv x.

(V1) lv x iff val_n x ≠ [], for each n. (V2) Src x ⇒ val_n x is one term (e,0), e an expression. (V3) Ex x ⇒ Am x and PB(val_n x, ord x); so for lv x, ord x > 0. (V4) Am x ⇒ val_n x is sorted. *Inductions* on x, all n. (`Sec.lv_iff`, `tree_value`, `ex_am`, `L2.expSubterm_pureBound`, `Sec.am_sorted`.)

**(C0)** For each source p: Src(sh p), and val_n(sh p) = [(p⟨n⟩,0)] for all n. *Induction* on p. For a move, a second induction on the scripts s inside read d w: Ex(E s), ord(E s) = cnf s; Am(A s), val_n(A s) = sum_{K⟨n⟩}(s). The loop s^t with s live: ord(A or E of the exponent) = cnf t; with s dead: both sides are [] or 0 by (5g), N6, N4. (`L2.plug_expand_exp`, `plug_expand_symbols`, `shape_correspondence`; `Sec.shape_am`.)

**(7)** Am x ⇒ val_n x ≤ val_{n+1} x. *Induction* on x, all n: b₀: (5e), V4; b₁: (5f); b₂: (Mono) with n ≤ n+1, V2; b₃: the hypothesis at n+1. (`Sec.stage_mono`; for sources `L2.stage_step_rankfree`.)

**(Ord)** Ex x, Ex y, x ⊴ y ⇒ ord x ≤ ord y. *Induction* on y (all x). x ⊴ a component of y: ord x ≤ that of the component, and a component is ≤ the whole: N3 for sums; a ≤ a⊙f; and f < ω^f ≤ a⊙f with a > 0 by V3. Third component a₀: only a₀ embeds. Equal symbols: N3, N4. (`L2.ordFour_mono`.)

**(b\*)** Am x, Am y, x ⊴ y ⇒ val_n x ≤ val_n y for all n. *Induction* on y; formula: for all x and n. (`Sec.emb_mono`; `L2.emb_valN_mono`.) If y is a constant, x = y.
 *Equal symbols.* b₀: (5e), V4. b₁: (5f), with (Ord) for the exponents. b₂: (Mono), V2. b₃: the hypothesis at n+1.
 *x embeds in a component of y;* then val_n x ≤ value of the component by the hypothesis, and:
 b₀(y₁,y₂,a₀): (5c); (5d) with V4. b₁(y₁,y₂,a₀): (5f); for y₂: PB(val_n y₂, ord y₂) by V3 and val_n y₁ ≠ [] by V1, so (6) gives val_n y₂ ≤ val_n y₁ ⊙ ord y₂. b₂: (Parts). b₃(a₀,a₀,z): for z, (7). Where the component is a₀, x = a₀ and val_n x = []. ∎

**(b)** sh p ⊴ sh q ⇒ p⟨n⟩ ≤ q⟨n⟩. (C0) and (b*). (`Sec.cover_mono`, `L2.cover_mono_rankfree`.)

## 8. L2: Cov(U,V) ⇒ not V ≺ U

**(8a)** tidy(e) ≡ e, for expressions and sums. *Induction* on the weight. The hypothesis and (Mono) both ways give w ≡ e for w = ⟨i;tidy a,tidy b;tidy c⟩; tidy(e) is w, or a part that the comparator found ≡ w. (`L2.tidy_eq`.)

**(8b)** real₀(e)⟨0⟩ = e if e is printable and hereditarily sorted. *Printable at i*: e = seed, or e = ⟨j;a,b;s⟩ with i ≤ j, every term of s has an atom, and a, b, the atoms are printable at j. *Hereditarily sorted*: every sum in e is sorted. Both are p.r. tests.

*Skeleton* sk(s): the script with every exponent a replaced by cnf a. live, cnf, sum_K, the base letters depend only on sk(s), and sk(process i x t) depends only on sk x, sk t (N6: a is dead iff cnf a = 0). (`S2.sk_*`.) If Z has only base letters i then sel_i Z = Z, and sel_{≠i} Z is dead, so its cnf is 0 and its sum []. In the following the induction is on Z, or on the word, the rest universally quantified.
- (BL) The base letters of process i x Z are base letters of x, or of Z and different from i, provided i is not a base letter of x. So for w scoped at d the base letters of read d w are < d. They are letters of w; so for a pure w and d = 3 they are 0. (`bound_free`, `S2.bl_pure`.)
- (REN) Let each letter p of w satisfy: p < d and f(p) < j, or p ≥ d and f(p) = j+(p−d). Then sk(read j (f w)) is sk(read d w) with f applied to the base letters; so the two have the same cnf. Step: if f(q) = j ⇔ q = d for the base letters q of Z, then process j and process d correspond; sel and the test p = i commute with f. (`S2.ren_read`. The hypothesis in Lean has the quantifier "for all m: f(p) = j+m iff p = d+m"; the form here is equivalent and quantifier-free [2].)
- (PROC) Z has only base letters i, sum(x) = [(o,e)] ⇒ sum(process i x Z) = [(o, e+cnf Z)]. nil: e+0. say i: x^(say 0) gives e+1. s;t: associativity. s^a, a dead: cnf Z = cnf s⊙0. a live, s live: (x;c)^(s^a) with c dead gives e + cnf s⊙cnf a. s dead: x;c^a gives [(o,e)], and cnf Z = 0. (`S2.proc_scriptToCnf`.)
- (PROC-N) The same for cnf: cnf(process i x Z) = cnf x ⊙ cnf Z, by the same cases and N4. (`S2.proc_cnf`.)
- (APP) app x Z: like process, but no letter is eliminated: app x nil = x, app x (say p) = x;say p, app x (s;t) = app (app x s) t, app x (s^a) = x;s^a if a is live, else app x s. If i is no base letter of Z: process i x Z = app x Z and process i x (app Y Z) = app (process i x Y) Z. app x (app y z) = app (app x y) z. cnf(app x Z) = cnf x + cnf Z. If Z has only base letters i, sum(y) = [(o,e)] and sum(app x y) = sum(x) ⊕ [(o,e)], then sum(app x (process i y Z)) = sum(x) ⊕ [(o, e+cnf Z)]: cases as in (PROC). (`S2.process_eq_app_of_not_occurs`, `process_app_of_not_occurs`, `app_assoc`, `app_cnf`, `app_proc_scriptToCnf`.)
- [3] (SK-APP) sk x = sk x′ and sk Z = sk Z′ ⇒ sk(app x Z) = sk(app x′ Z′). *Induction* on Z; formula: for all x, x′, Z′. Z and Z′ have the same outermost form. nil: clear. say p: x;say p and x′;say p. s;t and s′;t′: the hypothesis for s, then for t. s^a and s′^{a′}: cnf a = cnf a′, so by N6 both a, a′ are live or both are dead; live: sk(x;s^a) = sk(x′;s′^{a′}); dead: the hypothesis for s. So sum_K(app x Z) depends only on K, sk x and sk Z; this is what (DIG) uses when it replaces the reading of the shifted word. (`S2.sk_app`; `scratch/Gaps.lean`: `sk_app_congr`.)
- (S3) w ≠ [] and all base letters of read (d+|w|) z are < d ⇒ read d (w ++ z) = app (read d w) (read (d+|w|) z). On w, d universally quantified. (`S2.read_append_of_bound`.)
- (JOIN) u, v pure ⇒ join(u,v) pure and cnf(read 3 join(u,v)) = cnf(read 3 u) + cnf(read 3 v). (S3) with (BL), (REN) for sh³, (APP). (RAISE) u pure ⇒ 0::high(u) pure and cnf(read 3 (0::high u)) = ω^{cnf(read 3 u)}: it is process 3 (say 0) (read 4 (high u)), where by (REN), (BL) all base letters are high(0) = 3; (PROC-N) and 1⊙f = ω^f. (`S2.cnf_read_join`, `cnf_read_raise`.)
- (PW) pw(f) is pure and cnf(read 3 pw(f)) = f, for normal f. On f; for the copies on their number; N5. (`S2.powerWord_spec`.)
- (S2) For k < d: sum_K(read d dig_d(k,f)) = [(K_k, f)], and sum_K(app x (read d dig_d(k,f))) = sum_K(x) ⊕ [(K_k, f)]. read d dig = process d (say k) Z with Z = read (d+1) tg(pw f); by (REN), (BL), (PW) cnf Z = f and all base letters are tg(0) = d; now (PROC), (APP). (`S2.scriptToCnf_read_digit`, `scriptToCnf_app_read_digit`.)
- (DIG) If i+|s| ≤ d and s[k] has the atom K_{i+k} for all k, then sum_K(app x (read d digits_d(i,s))) = (…(sum_K(x) ⊕ [s[0]]) ⊕ …) ⊕ [s[|s|−1]], and the same with sum_K(x) = [] when app x is left out. On s, with x and i universally quantified: digits_d(i+1,s′) is scoped at d (directly from the definition and (PW)), so shifting it does not change the skeleton of its reading, by (REN), (BL); then (S3), associativity of app, (S2). (`Sc.digits_scope_free`, `scriptToCnf_read_digits_free`.)
- (S4) s sorted ⇒ (…([] ⊕ [s[0]]) ⊕ …) = s, since by (Tr) no earlier term is below a later one. (`S2.foldl_cnfAdd_singleton_eq`, `W.chainSorted_to_pairwiseSorted`.)
- (R0) (raise^k m)⟨i⟩ = m⟨i+k⟩.

*Proof of (8b)*: for all i and e printable at i, real_i(e)⟨i⟩ = e. *Induction* on the weight. e = ⟨j;a,b;s⟩: by (R0) real_i(e)⟨i⟩ = (move …)⟨j⟩, since i ≤ j; its stage is j; its operands are a, b and its kids the atoms of s by the hypothesis; its sum is s by (DIG), (S4). (`Sc.realize_toExpr_free`.)

**Legality.** If D(m,k,P) = p then p is legal. *Induction* on m; formula: for all numbers k and all P. A value raise t: the hypothesis. A value move: p, q and the kids are values of D(m−1,k,·), or seed; the event number i is a kid, letter i < d, or a link l < i, letter d+l < d+i; so w is scoped at d. Only this half of the soundness of the parser is used; not that the parser finds every printed tape. (`Parse.descend_sound`, `pack_legal`; `Sc.source_legal_free`.)
[3] *The induction over the stream.* In the step from m′ to m′+1 fix k, P, P₁, p, q, and with them o and L(o); the hypothesis is that all defined values D(m′,k,Q) are legal. Claim: if St(xs,V) = (s₀,…,s_{r−1}) is defined, then each s_i is a legal kid or a link l with l < |xs|+i. *Induction* on |V|; formula: for all xs and V (a p.r. test, so Π⁰₁). V = []: r = 0. Else the answer is an event e, followed by the events of St(xs⌢c, V′) with |V′| < |V|. s₀ = e is a value of D(m′,k,·), so legal, or a link l < |xs|. For i ≥ 1, s_i is event i−1 of the shorter stream: a legal kid, or a link l < (|xs|+1)+(i−1) = |xs|+i. ∎ With xs = [] and d = r: K_i is s_i or seed, so legal; w[i] is i < d, or d+l with l < i; in both cases w[i] < d+i. So w is scoped at d, and since p, q are legal, move p q K w is legal. (`readStream_sound`, `proper_iff`.)

**(8)** p legal ⇒ canon(p)⟨0⟩ ≡ p⟨0⟩. p⟨0⟩ is printable at 0: every base letter of read d w is < d by (BL), so sum_K never gives none; stages do not go down (`toExpr_printable`). It is hereditarily sorted by (5b). tidy keeps both (inductions on the weight; for sortedness by (8a), which lets one replace atoms by equivalent ones). So (8b) applies to tidy(p⟨0⟩), and (8a) gives the claim. (`Sc.canonical_eq_free`.)
[3] *The two inductions on the source used in (8).*
 (a) p legal ⇒ p⟨n⟩ is printable at n, for all n. *Induction* on p; formula: for all n (Π⁰₁; for all p of size at most a given number). seed: clear. raise t: t⟨n+1⟩ is printable at n+1, hence at n, since "printable at i" uses i only in i ≤ j at the outermost stage j. move p q K w: the stage is n; p⟨n⟩, q⟨n⟩ and all K_i⟨n⟩ are printable at n by the hypothesis. For the sum, a second induction on the script s, K and n fixed: if all base letters of s are < d, then each term of sum_{K⟨n⟩}(s) has one of the K_i⟨n⟩ as its atom. nil: no term. say i: i < d. s;t: the terms of x ⊕ y are terms of x or of y. s^a: x ⊙ f is x, or [], or one term with the first atom of x. By (BL) this applies to read d w, as w is scoped at d. (`toExpr_printable`, `script_printable`.)
 (b) p⟨n⟩ is hereditarily sorted, for all sources p and all n. *Induction* on p; formula as in (a). seed: clear. raise t: the hypothesis at n+1. move: p⟨n⟩, q⟨n⟩, K_i⟨n⟩ by the hypothesis; the sum is sorted by (5b), and by the same second induction each of its terms has the atom none or one of the K_i⟨n⟩. (`toExpr_hsorted`.)

**L2.** Let Cov(U,V), p = src U, q = src V. sh p ⊴ sh q, so p⟨0⟩ ≤ q⟨0⟩ by (b). p, q are legal, so by (8) canon(p)⟨0⟩ ≤ canon(q)⟨0⟩: not V ≺ U. (`Sc.covers_clash_free`.)

## 9. The order is linear

[First auditor; reread: right.] An expression is *reduced* if in each part ⟨i;a,b;s⟩ =: w of it w is ≡ neither to b nor to hd(s). (p.r.) tidy(e) is reduced: by the definition of tidy, on the expression. (`Or.tidy_red`.)

**(U)** u, v reduced and u ≡ v ⇒ u = v; for sums s ≡ t ⇒ s = t. (`Or.red_pair`.) *Induction* on the sum of the weights. A scan s_i(u;v) = ≡ means q ≡ v, or that c is one term (a,0) with a ≡ v. For moves u ≡ v this is impossible, since it would make u ≡ q or u ≡ hd(c); likewise for v. So u ≡ v was decided by the last clause: n = n′, p ≡ p′, q ≡ q′, c ≡ c′, and the hypothesis applies. For sums: ≡ of the first terms gives equal exponents (N1), and equal atoms by the hypothesis.

So p⟨0⟩ ≡ q⟨0⟩ ⇒ tidy p⟨0⟩ ≡ tidy q⟨0⟩ by (8a), so they are equal and canon(p) = canon(q). If neither U ≺ V nor V ≺ U for canonical codes, then src U⟨0⟩ ≡ src V⟨0⟩ by (8), so canon(src U) = canon(src V), and U = print(src U) = print(src V) = V. With L1 and (E1): ≺ is a strict linear order. (`Or.before_linear`.)

## 10. The chain

**KT(Σ) ⇒ covering of sources ⇒ covering of tapes.** Let (U_n) be a sequence of recognized tapes. h(n) = tree(U_n) is a sequence by Δ⁰₁-comprehension, since tree is p.r. KT(Σ) gives i < j with h(i) ⊴ h(j), that is sh(src U_i) ⊴ sh(src U_j) and Cov(U_i,U_j). No induction. (`Up.source_wqo_of_tree_wqo`, `tape_wqo_of_tree_wqo`, `covers_iff_emb`.)

**Conclusion.** Let (U_n) be a sequence of canonical codes with U_{n+1} ≺ U_n for all n. Canonical codes are recognized; take i < j with Cov(U_i,U_j). By induction on m ≤ j−i−1, with a formula that is Δ⁰₁ in the sequence, L1 gives U_{i+m+1} ≺ U_i, so U_j ≺ U_i. This contradicts L2. ∎ (`Sc.wo_of_tree_wqo_free`.)

*Finite form* (`Sc.break_of_tree_pair`): if tree U_i ⊴ tree U_j, i < j, then U_{n+1} ≺ U_n fails for some n with i ≤ n < j.

[3] **Remark: KT(Σ) and Kruskal's theorem for branching ≤ 3.** Not used in the theorem of this text. The trees are finite and ordered, with labels from a quasi-order Q. Embedding s ≤ t: s ≤ a child of t; or the root labels compare and the children of s embed, in order, into different children of t (for two leaves: only the labels compare); this is not literally Definition 1.5 of the cited paper, where a leaf goes below an inner node only through a child, but the two agree on closed terms of Σ and for one label, the only cases used here. By Lemma R′ this is p.r. for a finite Q. *Wqo* means: every infinite sequence is good, that is, has i < j with x_i ≤ x_j. KT_ℓ(3): if Q is wqo, so are the trees with labels in Q and at most three children at each node.
 (i) *A finite antichain is wqo.* Let Q have c elements, only equal ones comparable, and let f be an infinite sequence in Q. If f(0), …, f(c) were pairwise different, there would be a one-to-one sequence of length c+1 of numbers < c. There is none, by induction on c; formula: for all codes of sequences (Π⁰₁). (c = 0: clear. From c to c+1: given a one-to-one sequence of length c+2 of numbers < c+1, delete the place where the value c occurs, or the last place if it does not occur; this leaves a one-to-one sequence of length c+1 of numbers < c.) So f(i) = f(j) for some i < j ≤ c.
 (ii) *KT_ℓ(3) ⇒ KT(Σ).* Q = the antichain {a₀,…,a₃,b₀,…,b₃}; a closed term is a tree, with leaves aᵢ and nodes bᵢ with exactly three children. For closed terms s, t: s ≤ t iff s ⊴ t. *Induction* on the size of s plus the size of t; formula: for all s, t (Π⁰₁). t = aⱼ: both say s = aⱼ. t = bⱼ(t₁,t₂,t₃): "s ≤ a child" agrees with "s ⊴ some t_k" by the hypothesis. The root labels compare only if s = bⱼ(s₁,s₂,s₃); then an order-preserving choice of three different children among three is s_k to t_k, and the hypothesis applies to each pair. So a sequence of closed terms, good by KT_ℓ(3) with (i), is good for ⊴.
 (iii) *KT(Σ) ⇒ the case of KT_ℓ(3) with one label.* Put enc(leaf) = a₀, enc(x) = b₀(enc x,a₁,a₁), enc(x,y) = b₁(enc x,enc y,a₁), enc(x,y,z) = b₂(enc x,enc y,enc z). Claim: enc s ⊴ enc t ⇒ s ≤ t. *Induction* on the size of t; formula: for all s and all t of at most this size (Π⁰₁). t a leaf: enc s = a₀, so s is a leaf. t with r ≥ 1 children t₁,…,t_r: if enc s ⊴ a component of enc t, the component is not a₁, since only a₁ ⊴ a₁ and a₁ is no code; so it is some enc t_k; then s ≤ t_k by the hypothesis, and s ≤ t by the first clause. Else the symbols are equal, so s has r children too, enc s_k ⊴ enc t_k for k ≤ r, so s_k ≤ t_k, and s ≤ t by the second clause. For a sequence (s_n) of trees, n ↦ enc s_n exists by Δ⁰₁-comprehension; KT(Σ) gives a good pair.

## 11. What still has no second reader

The [2] parts, all of them small:
1. Lemma R (section 1) and its uses: the parser with its stream, T_k(j), R_k(p), `print` (section 3, items 4 to 6). Hand only; Lean cannot check it, since its functions are total by definition.
2. process as a fold (section 3, item 2). The identity is checked by Lean; that a fold of p.r. steps is p.r. is standard.
3. The tests lv, Ex, Am, Src and (V1) to (V4), (7), (b*) in this form. Checked by Lean (`Sec.emb_mono`, `shape_am`, `cover_mono`); that they are p.r. is visible from the clauses.
4. The quantifier-free hypothesis of (REN).
5. This text as a whole, as a transcription: definitions in section 2 against the library. The tape clauses were compared by `scratch/Defs.lean`; the others by reading.

[3] **Added after the third reading**, each to be read by itself. The third reader has read all of them, and the parts above: all right (`finite-proof-third/NOTE.md`, second round).
- G1: val_n is p.r. (section 3, item 8).
- G2: Lemma R′ (section 1); the clauses without fuel (section 3, item 7); the stream (section 3, item 9; it replaces the set S for the stream in item 5).
- G3: the induction over the stream (section 8, after Legality); the two inductions on the source (section 8, after (8)).
- G4: the order of the choices of the parser (section 2, after the parser).
- G5: (SK-APP) (section 8, after (APP)).
- Not in the third reader's list: app is a nested recursion, not a plain one, and is p.r. as a fold (section 3, item 10).
- The upper side: remark at the end of section 10, with the finite antichain (i) and the two inductions (ii), (iii).
In Lean (`scratch/Gaps.lean`, a single-file check): Lemma R′ as an identity of functions, the fold for app, (SK-APP).
