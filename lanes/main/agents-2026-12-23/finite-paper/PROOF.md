# A case of Kruskal's theorem implies that the canonical codes are well-ordered: a proof over RCA₀

24 December 2026, with small repairs of 25 December (section 17, point 12) · Claude (Opus 5.6), subagent · Grade of this text: **[hand]**. It is complete in itself: every definition, every recursion and every induction is written out. No step rests on a computer proof. A formal version exists; its names are kept in another file (section 16).

**Theorem.** RCA₀ proves:
 (a) the canonical codes (section 5) with the relation ≺ are a strict linear order;
 (b) if KT(c,g,f), then no infinite sequence of canonical codes descends in ≺; so with KT(c,g,f) they are a well-order.

KT(c,g,f) is Kruskal's theorem for the finite trees that are built from one constant c, a symbol g with one place and a symbol f with three places (1.4).

**What is claimed, and what is not.**
1. "RCA₀ proves" means: an ordinary proof in which each function is primitive recursive, each induction is for a Π⁰₁ formula, and each set is given by Δ⁰₁-comprehension. All of them are listed.
2. KT(c,g,f) is a hypothesis. Nothing is said about its strength, and no implication is reversed: it is not shown that it is needed.
3. Nothing is said about independence, consistency strength, or novelty.
4. The theorem is about the definitions in sections 2 to 5. It does not show that they are the intended ones (section 15, point 1).
5. It is not shown here that print(p) is a canonical code for every legal source p, and this is not used. A proof, also over RCA₀ and without ranks: `../unique-reading/PROOF.md` [hand].

**Plan.** Sections 2 to 5: definitions, with a page in words before section 5. Section 6: all functions are total. Sections 7 to 10: notations, the comparator, sums, the tree of an expression. Section 11: part (b); it needs nothing after section 10. Sections 12 and 13: part (a). Section 14: two facts that are not part of the theorem. Sections 15 to 18: points of care, where the formal names are, differences from the older text, instructions for a reader.

## 1. The base theory

RCA₀ has Δ⁰₁-comprehension and Σ⁰₁-induction. Standard facts, used freely: each primitive recursive (p.r.) function is total, its graph is a set, and its defining equations hold for all numbers, standard or not; finite sequences and finite sets of numbers have codes. "Test" means: p.r. relation.

**1.1 Codes.** Let ⟨x,y⟩ be a p.r. pairing function that is increasing in x and in y and has values ≥ x, y. The empty list is 0, the list with first entry a and rest l is ⟨a,l⟩+1. So a list has a larger code than its entries and its proper final parts, and *replacing entries by smaller or equal ones, or cutting the list at its end, does not raise the code*. The other objects below (notations, expressions, sums, scripts, sources, trees, rows, tapes) are built from numbers, lists and parts by finitely many constructors, and are coded in the same way, so that
 * different constructors or different parts give different codes; to be a code of an object of a given kind is a test;
 * each part of an object has a smaller code than the object.
We do not distinguish an object from its code. **The size of an object is its code.** A family with index i < d is a list of length d. |l| is the length of a list l, l[k] its entry number k (counted from 0), l↾n the list of its first n entries, ++ is concatenation. x ∸ y is x−y if x ≥ y, else 0.

**1.2 Induction.** Σ⁰₁-induction gives induction, and strong induction, for Π⁰₁ formulas. "Induction on x, for all y: φ(x,y)" means strong induction on the code x for the formula "for all y: φ(x,y)", where φ is a test; this formula is Π⁰₁. Number and set parameters are allowed; so in the step for x one may start a second induction with x fixed. Every induction below has this form. A set parameter G enters only by the question whether a number is in G. An infinite sequence is given by its graph G; a statement on its value at n is written "for all x: if (n,x) ∈ G, then …".

**1.3 Lemma (recursion on a size).** Let h, S and |·| be p.r., S(x) the code of a finite set, and |y| < |x| for all y ∈ S(x). Then there is exactly one function F with F(x) = h(x, F↾S(x)) for all x, and it is p.r. (F↾S(x) is a finite function, given to h by its code.)
*Proof.* Fix x. Let D₀ = {x} and D_{j+1} = ⋃{S(y) : y ∈ D_j}: a primitive recursion whose values are codes of finite sets. By induction on j all y ∈ D_j have |y| + j ≤ |x|, so D_{|x|+1} = ∅. Put N = |x|+1 and define tables t₀ = ∅, and for j < N let t_{j+1} be the function on D_{N−j−1} with t_{j+1}(y) = h(y, t_j↾S(y)); this makes sense, since S(y) ⊆ D_{N−j}, the domain of t_j. Let F(x) = t_N(x). This is p.r.
Two tables, for starting points x and x′, agree wherever both are defined: strong induction on the size z, for the formula "for all y with |y| = z that occur in the two constructions, and for all levels, both tables agree at y if they are defined there"; it is a test with parameters x, x′, because only finitely many y and levels occur. So for y ∈ S(x) the table t_{N−1} of x has the value F(y), and F(x) = h(x, F↾S(x)). If a function with the graph G satisfies the equation too, it is F: strong induction on the size r, for the formula "for all z and b: if |z| = r and (z,b) ∈ G, then b = F(z)"; by the hypothesis both functions agree on S(z). ∎
The values of F may be as large as they like. The set S(x) must be computed from x alone; it may contain more arguments than h uses.

**1.4 KT(c,g,f).** *Trees* are the closed terms over a constant c, a symbol g with one place and a symbol f with three places. s ⊴ t ("s is embedded in t") is the test
 * c ⊴ c; no other tree is ⊴ c;
 * s ⊴ g(t₁) iff s ⊴ t₁, or s = g(s₁) with s₁ ⊴ t₁;
 * s ⊴ f(t₁,t₂,t₃) iff s ⊴ t_k for some k ("s goes into a component"), or s = f(s₁,s₂,s₃) with s_k ⊴ t_k for k = 1, 2, 3 ("componentwise").
**KT(c,g,f):** for each infinite sequence (t_n) of trees there are i < j with tᵢ ⊴ t_j.
 Two facts. g^a(X) is X with a symbols g in front; what occurs in X occurs in g^a(X) (induction on a).
 (1) *If s ⊴ t and g occurs in s, then g occurs in t; the same for f.* Induction on t, for all s.
 (2) *Let X and Y begin with f. If g^a(X) ⊴ g^b(Y), then there is a′ ≤ a with a ≤ a′+b and g^{a′}(X) ⊴ Y.* Induction on b, for all a. b = 0: a′ = a. b+1: if g^a(X) ⊴ g^b(Y), the hypothesis. Else a ≥ 1 and g^{a−1}(X) ⊴ g^b(Y); the hypothesis gives a′ ≤ a−1 with a−1 ≤ a′+b.

## 2. Notations, expressions, the comparator

**2.1 Notations.** 0, or ω^e·n + r with notations e, r and a number n ≥ 1. *Order:* 0 is least; ω^e·n + r and ω^f·m + s are compared by e, f, then n, m, then r, s. *Normal form,* hereditarily: r = 0 or the leading exponent of r is below e. **From here on, "notation" means notation in normal form.** 1 = ω⁰·1 + 0; ω^e = ω^e·1 + 0.
 ins(e,n,0) = ω^e·n; for x = ω^g·m + r: ins(e,n,x) = x if e < g; ω^e·(n+m) + r if e = g; ω^e·n + x if e > g.
 0 + b = b; (ω^e·n + r) + b = ins(e, n, r+b).
 0 ⊙ f = 0; a ⊙ 0 = a; (ω^e·n + r) ⊙ f = ω^{e+f} for f ≠ 0. (This is a·ω^f.)

**2.2 Expressions and sums.** An *expression* is the seed, or a move ⟨n; p, q; c⟩ with a number n (its *stage*), expressions p, q and a sum c. A *sum* is a finite list of *terms* (o,e); o is none or an expression, the *atom* of the term; e is a notation. **hd(c)** is the atom of the first term of c, and it is the seed if c = [] or if the first term has no atom. By *the first atom of c* we always mean the atom of the first term; if the first term has none, c has no first atom, even if a later term has one.

**2.3 The comparator.** cmp(u,v), for two expressions, two terms or two sums, has one of the values <, ≡, >. −r is the reversed value.
 *Terms.* (none,e), (none,f): compare e, f. (none,e) against (b,f): <; (a,e) against (none,f): >. (a,e), (b,f): compare a, b; if a ≡ b, compare e, f.
 *Sums.* Lexicographic: [] is least; compare the first terms, and if they are ≡, the rests.
 *Scans.* For a move u = ⟨n;p,q;c⟩ and any expression x:
 * s₃(u;x) = < if c = [] or the first term of c has no atom. Else let (a,e) be the first term of c: < if a < x; > if a > x; if a ≡ x: ≡ when c = [(a,0)], else >.
 * s₂(u;x) = > if q > x; s₃(u;x) if q < x; if q ≡ x: ≡ when c = [], else >.
 * s₁(u;x) = s₂(u;x) if p < x, else >.

 *Expressions.* The seed is ≡ the seed and < each move. For u = ⟨n;p,q;c⟩ and v = ⟨n′;p′,q′;c′⟩:
 * n < n′: cmp(u,v) = s₁(u;v). n > n′: cmp(u,v) = −s₁(v;u).
 * n = n′: p < p′: s₂(u;v). p > p′: −s₂(v;u). p ≡ p′: q < q′: s₃(u;v). q > q′: −s₃(v;u). q ≡ q′: cmp(c,c′).

 By the clauses for sums, **s₃(u;x) = cmp(c, [(x,0)])**. u ≤ v means cmp(u,v) ≠ >.

**2.4 Operations on sums.** x is *sorted* if no term of x is below the next one.
 x ⊕ [] = x. For y ≠ [] with first term t: [] ⊕ y = y; (h::x′) ⊕ y = y if h < t, and h::(x′ ⊕ y) if not h < t.
 [] ⊙ f = []; x ⊙ 0 = x; for x ≠ [] with first term (o,e) and f ≠ 0: x ⊙ f = [(o, e+f)].

## 3. Scripts and sources

**3.1 Scripts.** nil | say p | s;t | s^a, with p a number and a a script, the *exponent*. *Base letters* of a script: nil has none, say p has p, s;t those of s and of t, s^a those of s. A script is *live* if it has a base letter, else *dead*.
 cnf(nil) = 0, cnf(say p) = 1, cnf(s;t) = cnf s + cnf t, cnf(s^a) = cnf s ⊙ cnf a.
 sel_i(s) replaces the base letters different from i by nil, sel_{≠i}(s) those equal to i; exponents are not changed: sel_i(s^a) = (sel_i s)^a, and the same for sel_{≠i}.
 *process i x t* (i a number, x and t scripts):
 * process i x nil = x;
 * process i x (say p) = x^(say 0) if p = i, else x;say p;
 * process i x (s;t) = process i (process i x s) t;
 * process i x (s^a) = process i x s if a is dead. If a is live, let b = sel_i s, c = sel_{≠i} s: it is (x;c)^(b^a) if b is live, and x;(c^a) if b is dead.

 *read* (d a number, w a *word*, that is a list of numbers): read d [] = nil, read d (p::w) = process d (say p) (read (d+1) w).

**3.2 Sources.** seed | raise t | move p q K w, with sources t, p, q, a list K of sources (the *kids*) and a word w. A word w is *scoped at d* if w[k] < d+k for all k < |w|. A source is *legal* if in each move in it w is scoped at |K|. (So a letter i < d = |K| names the kid K_i, and a letter d+l at the place k names an earlier place l < k.)

**3.3 The expression p⟨n⟩.** For a list E of expressions and a script s:
 sum_E(nil) = []; sum_E(say p) = [(E[p],0)] if p < |E|, else [(none,0)]; sum_E(s;t) = sum_E s ⊕ sum_E t; sum_E(s^a) = sum_E s ⊙ cnf a.
 seed⟨n⟩ = seed; (raise t)⟨n⟩ = t⟨n+1⟩; (move p q K w)⟨n⟩ = ⟨n; p⟨n⟩, q⟨n⟩; sum_{K⟨n⟩}(read |K| w)⟩, where K⟨n⟩ is the list of the K_i⟨n⟩.

## 4. The canonical source

**4.1 tidy.** tidy(seed) = seed. For a sum, tidy(c) replaces each atom a by tidy(a); terms without atom and exponents stay. For a move let w = ⟨n; tidy p, tidy q; tidy c⟩; then tidy⟨n;p,q;c⟩ is: tidy q, if w ≡ tidy q; else hd(tidy c), if w ≡ hd(tidy c); else w.

**4.2 Words.** For numbers a, n let sh^a_n(w) be w with each letter p ≥ a replaced by p+n. For numbers d let
 **join_d(w,z) = w ++ sh^d_{|w|}(z)**, and tg_d(w) = w with each letter p < 3 replaced by d, and each p ≥ 3 by d+1+(p−3).
 *The word of a notation:* pw(0) = []; pw(ω^e·k + r) = join₃(v^{(k)}, pw r), where v = 0::tg₃(pw e), v^{(0)} = [], v^{(k+1)} = join₃(v^{(k)}, v).
 *The word of a sum:* digits_d(i,[]) = []; digits_d(i,(o,f)::s) = join_d(i::tg_d(pw f), digits_d(i+1,s)).

**4.3 real and canon.** real_i(seed) = seed. For u = ⟨j;a,b;s⟩ let K be the list of length |s| with K_k = real_j(the atom of s[k]), and K_k = seed if s[k] has no atom; then
 real_i(u) = raise^{j∸i}(move (real_j a) (real_j b) K digits_{|s|}(0,s)), where raise^m is raise, m times.
 **canon(p) = real₀(tidy(p⟨0⟩)).**

## Before section 5: the tapes in words

This page explains the definitions of section 5. Nothing in it is used in the proof. Where it and section 5 differ, section 5 counts.

**Row numbers.** Number the rows of print(p) from 1; the stem has the rows 1, 2, 3. Row r always ends with the entries r, r+1. So the entries are names of rows. slot U = |U|+4 is the number of the row that comes next after Stem ++ U. The tape R_k(p) is written so that it can stand directly behind row 3: the entries 0, 1, 2 belong to the stem and never change, the entry 3 names the row on which the tape hangs, and an entry x ≥ 4 names the row x.

**Why entries are renamed.** The tape of a move contains copies of the tapes of its parts, and each copy must follow the new row numbers.
 * ⟦V⟧_j^A puts V behind the rows A, where A begins in row j. The first row of V had the number 4 and now has the number j+|A| = 4+n with n = (j∸4)+|A|. So an entry x ≥ 4 becomes x+n. The copy is to hang on row j, so 3 becomes 3+(j∸3) = j. This is the map rel^{j∸3}_n.
 * In Bl_P(j,k) the copy of P stands behind four rows that begin in row k. Its first row has the number 4+k, so n = k; it hangs on the third of the four rows, so 3 becomes 3+(k∸1) = k+2.
 * The block of a letter is written as if it began in row o, directly behind U. If W rows of earlier blocks stand before it, the entries ≥ o are raised by W; smaller entries name rows of U and stay. This is up^o_W.

 For the undoing it is enough to know n and W: dn^o_W and unr_n give the piece back with its old numbers. In a copy no entry lies in 3, …, 3+n except the one that 3 has become; for other rows unr_n makes a mistake, and so the parser renames again and compares.

**The rows of R_k(move p q K w)**, with P = R_k(p) and Q = R_k(q):
 1. P, unchanged.
 2. The rows L at j = slot P: the base step T_k(j) with 2+6k rows; the block Bl, that is four rows and a copy of P; a copy of Q. (So the level k, which *raise* increases, is seen in the length of T_k.)
 3. For each letter of w one block. A letter i < d that names the kid K_i has the rows L again, now at o, and then a copy of R_k(K_i). A letter d+l has one row, which names the first row of the block of the letter number l.

So P and Q belong to the move as wholes and are repeated in front of each kid, and a kid that is named twice is written twice.

**Example:** p = move s s [s] [0,1], with s the seed and k = 0. The tape print(p) has 46 rows [computation].

| Rows | What | Renaming |
|---|---|---|
| 1–3 | Stem | |
| 4–8 | P = F | none |
| 9–10 | T₀(9): (3,4,9,10;1), (0,1,2,9,10,11;3) | |
| 11–14 | four rows of Bl: (3,4,9,11,12;2), (0,1,2,9,12,13;3), (3,4,9,11,13,14;3), (0,1,2,9,14,15;3) | |
| 15–19 | copy of P: (0,1,2,13,15,16;3), (13,15,16,17;1), (13,15,16,17,18;2), (16,17,18,19;1), (0,1,2,17,19,20;3) | 3 ↦ 13, x ↦ x+11 |
| 20–24 | copy of Q: (0,1,2,11,20,21;3), (11,20,21,22;1), (11,20,21,22,23;2), (21,22,23,24;1), (0,1,2,22,24,25;3) | 3 ↦ 11, x ↦ x+16 |
| 25–40 | letter 0, the rows L at o = 25: like the rows 9–24. They begin (3,4,25,26;1), (0,1,2,25,26,27;3), (3,4,25,27,28;2) | |
| 41–45 | letter 0, the copy of the kid s: (0,1,2,25,41,42;3), (25,41,42,43;1), (25,41,42,43,44;2), (42,43,44,45;1), (0,1,2,43,45,46;3) | 3 ↦ 25, x ↦ x+37 |
| 46 | letter 1 = d+0, the row node(25,46) = (0,1,2,25,46,47;3): 25 is the first row of the block of the letter 0 | |

**The parser on this tape.** It is given the 43 rows P* after the stem, as D(23,0,P*). P* is not F, but it begins with F and is long enough, so M(22,0,P*) looks for a move.
 1. *Where does p end?* For i = 0, …, 4 the tape P* does not begin with H. For i = 5: P₁ = F, j = 9, j′ = 11, |B| = 9, and P* begins with the 16 rows H (rows 4 to 19). D(22,0,F) = seed, so p = seed.
 2. *Where does q end?* δ = (11∸4)+9 = 16. For n = 0, …, 4 the first n rows of the rest can be renamed back, but D is undefined on them. For n = 5 the rows 20 to 24 become F, so q = seed.
 3. *The stream* gets the rows 25 to 46, with o = 25 and λ = 16. No link is possible, since no block stands before. The rows begin with L, and with n = 5 the rows 41 to 45 become F, with (25∸4)+16 = 37. The first event is the kid seed; it uses 21 rows. Then one row is left; it is node(25+0, 25+21), the link 0. Nothing is left, so the stream has succeeded with the events seed, link 0.
 4. *pack* makes one letter of each event: the value is move s s [s,s] [0,2]. The second kid is not named by any letter. So this is another source than p, but it has the same canonical source and the same tape (5.6, third line).

If a later step fails, the parser goes back to the next n, then to the next i. If no move is found, it tries the level k+1; so a raise is found last.

## 5. Tapes, print, the parser, canonical codes

**5.1 Tapes.** A *row* is (xs; m), xs a list of numbers (its *entries*) and m a number; a *tape* is a list of rows. |U| is the number of rows of U, slot U = |U|+4. A map on numbers acts on a tape by acting on all entries; the numbers m and the lengths stay. The maps:
 * up^o_W: x ↦ x if x < o, x+W if x ≥ o. Its undoing dn^o_W: x ↦ x if x < o, x∸W if x ≥ o.
 * rel^c_n: x ↦ x if x < 3; 3 ↦ 3+min(c,n); x ↦ x+n if x > 3. Its undoing unr_n: x ↦ x if x < 3; 3 if 3 ≤ x < 4+n; x∸n if x ≥ 4+n.

 dn and unr never raise an entry.

**5.2 Fixed rows.** node(j,k) = (0,1,2,j,k,k+1; 3).
 Stem (3 rows): (0,1,2;1), (0,1,2,3;1), (0,1,2,3,4;2).
 F (5 rows): (0,1,2,3,4,5;3), (3,4,5,6;1), (3,4,5,6,7;2), (5,6,7,8;1), (0,1,2,6,8,9;3).
 Bl_P(j,k), for a tape P: the rows (3,4,j,k,k+1;2), node(j,k+1), (3,4,j,k,k+2,k+3;3), node(j,k+3), then rel^{k∸1}_k P.
 ⟦V⟧_j^A = A ++ rel^{j∸3}_{(j∸4)+|A|} V, for tapes A, V.
 *Bases.* T₀(j) = up^5_{j∸5} of the two rows (3,4,5,6;1), node(5,6). T_{k+1}(j) = A ++ Bl_[](j,g) ++ [(3,4,j,g+2,g+4,g+5;3), node(j,g+5)], with A = T_k(j) and g = j+|A|.
 *The rows L.* For tapes P, Q: L_{k,P,Q}(j) = T_k(j) ++ ⟦Q⟧_{j′}^{B}, with j′ = j+|T_k(j)| and B = Bl_P(j,j′).

**5.3 The rows of a source.** R_k(seed) = F; R_k(raise t) = R_{k+1}(t). For move p q K w with d = |K| let P = R_k(p), Q = R_k(q), U = P ++ L_{k,P,Q}(slot P), o = slot U, L = L_{k,P,Q}(o). R_k(move p q K w) is U followed by one block of rows for each letter of w, from left to right. For the letter w[r] let W be the total number of rows in the blocks of w[0], …, w[r−1]. The block is
 * for a letter i < d: up^o_W ⟦R_k(K_i)⟧_o^L;
 * for a letter d+l: the one row node(o+W_l, o+W), where W_l is the total number of rows in the blocks of the first l letters (of all r letters before it, if l > r).

 **print(p) = Stem ++ R₀(canon p).**

**5.4 The parser.** Its values are sources, or "undefined". parse(U) is undefined if U does not begin with Stem; if U = Stem ++ P, then parse(U) = D(|P|∸20, 0, P).

 *D(m,k,P)*, for numbers m, k and a tape P:
 1. If P = F, the value is seed.
 2. Else it is undefined if m = 0, or if P does not begin with F, or if |P| < |T_k(5)|+19.
 3. Else let m = m′+1. If M(m′,k,P) is defined, that is the value.
 4. Else, if D(m′,k+1,P) = t is defined, the value is raise t. Else it is undefined.

 *M(m′,k,P)* is the first success among the choices i = 0, 1, …, |P|−1, and for each i among n = 0, 1, …. For i let P₁ = P↾i, j = slot P₁, j′ = j+|T_k(j)|, B = Bl_{P₁}(j,j′), H = P₁ ++ T_k(j) ++ B, δ = (j′∸4)+|B|. The choice i is possible if P begins with H and D(m′,k,P₁) = p is defined. Let Z be the rest of P after H. For n ≤ |Z| let Y = Z↾n and Y′ = unr_δ Y. The choice n succeeds if rel^{j′∸3}_δ Y′ = Y, D(m′,k,Y′) = q is defined, and the stream St([],V₀) for p, q is defined, V₀ being the rest of Z after Y. The value is then pack(p, q, St([],V₀)).

 *The stream.* Its data are m′, k, p, q; let P* = R_k(p), Q* = R_k(q), o = slot(P* ++ L_{k,P*,Q*}(slot P*)), L = L_{k,P*,Q*}(o), λ = |L|. St(xs,V), for a list xs of numbers and a tape V, is a list of *events* or undefined. An event is a link l (a number) or a kid (a source).
 1. St(xs,[]) is the empty list.
 2. For V ≠ [] let W be the sum of xs, and W_l the sum of xs↾l. The choices are, in this order:
  * the links l = 0, 1, …, |xs|−1; l is possible if the first row of V is node(o+W_l, o+W); it uses 1 row;
  * the kids n = 0, 1, …, |V|∸λ; n is possible if V begins with up^o_W L and, with Y the next n rows of V and Y′ = unr_{(o∸4)+λ}(dn^o_W Y), one has up^o_W(rel^{o∸3}_{(o∸4)+λ} Y′) = Y and D(m′,k,Y′) = e is defined; the event is the kid e; it uses λ+n rows.
 3. A choice that uses c rows succeeds if it is possible and St(xs++[c], V′) is defined, V′ being V without its first c rows. St(xs,V) is the event of the first success, followed by the list St(xs++[c],V′). If no choice succeeds, St(xs,V) is undefined.

 *pack(p,q,(e₀,…,e_{d−1}))* = move p q K w, with K_i = e_i if e_i is a kid and K_i = seed if it is a link; w[i] = i if e_i is a kid, and w[i] = d+l if e_i is the link l.

**5.5 Codes.** src(U) = parse(U) if this is defined, else seed. U is a **canonical code** if parse(U) is defined and print(parse(U)) = U. For canonical codes:
 **U ≺ V :⇔ canon(src U)⟨0⟩ < canon(src V)⟨0⟩.**

**5.6 Examples,** for a reader who programs the definitions [computation]. s is the seed, M(K;w) is move s s K w.

| p | read, with its sum in p⟨0⟩ | canon(p) | rows of print(p) | parse(print p) |
|---|---|---|---|---|
| M([];[]) | nil, [] | p | 24 | p |
| M([s];[0]) | say 0, [(s,0)] | p | 45 | p |
| M([s];[0,1]) | (say 0)^(say 0), [(s,1)] | p | 46 | M([s,s];[0,2]) |
| M([s];[0,0]) | say 0;say 0, [(s,0),(s,0)] | M([s,s];[0,1]) | 66 | M([s,s];[0,1]) |
| M([s,s];[0,1,2]) | (say 0;say 1)^(say 0), [(s,1)] | M([s];[0,1]) | 46 | M([s,s];[0,2]) |
| move s (raise M([s];[0])) [] [] | nil, [] | raise M([s];[0]) | 57 | raise M([s];[0]) |

In the last line tidy changes the expression: ⟨0; s, e; []⟩ ≡ e for e = ⟨1; s, s; [(s,0)]⟩. The third line shows that parse(print p) can be another source than canon(p), because pack gives one kid to each event. Such a tape is still a canonical code: only print(parse(U)) = U is asked.
print(M([];[])), after Stem and F, has the 16 rows
(3,4,9,10;1), (0,1,2,9,10,11;3), (3,4,9,11,12;2), (0,1,2,9,12,13;3), (3,4,9,11,13,14;3), (0,1,2,9,14,15;3), (0,1,2,13,15,16;3), (13,15,16,17;1), (13,15,16,17,18;2), (16,17,18,19;1), (0,1,2,17,19,20;3), (0,1,2,11,20,21;3), (11,20,21,22;1), (11,20,21,22,23;2), (21,22,23,24;1), (0,1,2,22,24,25;3).

## 6. All these functions are total

All functions of sections 2 to 5 are p.r., and so are their graphs as tests. The table gives for each recursion the arguments, the size that goes down, and the arguments that are called (a finite set computed from the arguments, as Lemma 1.3 needs). Functions that are not in the table are explicit.

| Function | Arguments | Size | Calls |
|---|---|---|---|
| "x is an object of a given kind"; "a is in normal form"; "x is sorted" | the object | its code | its parts; the first two terms are compared by the order of notations or by cmp, which do not need these tests |
| order of notations | (a,b) | a+b | (e,f), (r,s) |
| a+b | a, for fixed b | a | r |
| cmp on expressions and sums, together | a pair (u,v) of the same kind | u+v | moves: (y,y′), (y,v), (y′,u) for each part y of u and y′ of v (p, q, the atom of the first term of c), and (c,c′); sums: (atom, atom) of the first terms, (rest, rest) |
| x ⊕ y | x, for fixed y | x | rest of x |
| live, cnf, sel, items, sum_E, base letters | the script | its code | its parts |
| process | see 6.1 | | |
| app x t (12.8) | as process, see 6.1 | | |
| read d w | (d,w) | w | (d+1, rest of w) |
| p⟨n⟩ | (n,p) | p | (n+1,t); (n,p), (n,q), (n,K_i) |
| s ⊴ t | (s,t) | s+t | (s,t_k), (s_k,t_k) for the components |
| tidy | expression or sum | its code | its parts |
| v^{(k)} | k | k | k−1 |
| pw | the notation | its code | e, r |
| digits_d(i,s) | (i,s) | s | (i+1, rest of s) |
| real_i(u) | (i,u) | u | (j,a), (j,b), (j, atoms of s) |
| T_k(j) | (k,j) | k | (k−1,j) |
| raise^m(p) (4.3); g^a(X) (1.4) | m, for fixed p; a, for fixed X | m; a | m−1; a−1 |
| "g occurs in t", "f occurs in t" (1.4) | the tree t | its code | its components |
| R_k(p) | (k,p) | p | (k+1,t); (k,p), (k,q), (k,K_i) |
| the blocks of 5.3 | the word | its length | from left to right, with the list of the lengths so far |
| D(m,k,P) | (m,k,P) | m | see 6.2 |
| St(xs,V) | (xs,V) | V | see 6.3 |
| ν(k); ε(x) (section 10) | k; the notation x | k; x | k−1; e, r |
| τ_i(u), σ_i(s) (section 10), together | (i,u), (i,s) | u, s | (n,p), (n,q), (n,c); (i,o), (i, rest of s) |
| legal; sk, f·k (12.6) | the source; the script; the skeleton | its code | its parts |
| orderly at i (10.3); printable at i, reduced (section 12) | (i,u), or u | u | parts, with the new stage j |

**6.1 process.** The clause for s;t uses a value of the function as an argument, so 1.3 does not apply as it stands. Let items(nil) = [], items(say p) = [say p], items(s;t) = items(s) ++ items(t), items(s^a) = items(s) if a is dead and [s^a] if a is live. For x and an item u let step_i(x,u) be the clause of process for u; here u is some say p, or s^a with a live, and these clauses do not call process. *Define* process i x t as the result of applying step_i(·,u) to x for the items u of t, from left to right. This is a primitive recursion on the list. The clauses hold: for s;t because the items of s come first, then those of t; for a dead a because the items are those of s.

**6.2 D.** In D(m′+1,k,P) the parser is called at (m′,k+1,P) and at (m′,k,Q) for tapes Q which are computed during the run and depend on values already found. All these Q are P↾i, or Y′ with Y a piece of P: a final part of P, cut at its end, on which unr, or dn and then unr, acts. By 1.1 and 5.1 neither cutting nor undoing raises the code. So **Q ≤ P** always, and Lemma 1.3 applies with the size m and S(m′+1,k,P) = {(m′,k,Q) : Q ≤ P a tape} ∪ {(m′,k+1,P)}, S(0,k,P) = ∅. All searches in M are over bounded ranges: the first success among finitely many choices.

**6.3 The stream.** Given the finite table of the values D(m′,k,Q), Q ≤ P, Lemma 1.3 applies with the size V and S(xs,V) = {(xs++[c], V without its first c rows) : 1 ≤ c ≤ |V|}. A link uses 1 row. A kid uses λ+n rows, and λ ≥ 1 because L contains T_k(o), which has at least two rows. A possible choice uses at most |V| rows, since V begins with λ rows and n ≤ |V|∸λ. So V′ is a proper final part of V, with a smaller code. No bound on the length of xs and no fuel is needed.

**6.4** So "U is a canonical code" and "U ≺ V" are tests; the set of canonical codes and the order exist by Δ⁰₁-comprehension.

## 7. Laws of notations

Inductions on the notation a, for all other notations, unless something else is said.

**7.1** The order is linear, and only equal notations are ≡. *Antisymmetry and transitivity:* induction on the sum of the codes; the first difference decides. ≡ means equal in all parts.

**7.2** (a+b)+c = a+(b+c); 0+a = a = a+0; normal forms are closed under + and ⊙.
 *Normal form:* for x in normal form so is ins(e,n,x), by its three cases (in the third the leading exponent of x is below e); so a+b is, by induction on a; and ω^{e+f} is.
 From the definition, by the cases for the leading exponent of x: ins(e,n,ins(f,m,x)) = ins(f,m,x) for e < f; ins(e,n,ins(e,m,x)) = ins(e,n+m,x). *Then* ins(e,n,x)+c = ins(e,n,x+c): for x = 0 this is the clause of +. For x = ω^g·m + r: if e < g, both sides are ins(g,m,r+c), by the first identity; if e = g, both are ins(e,n+m,r+c), by the second; if e > g, it is the clause of +. Associativity by induction on a: ((ω^e·n + r)+b)+c = ins(e,n,r+b)+c = ins(e,n,(r+b)+c). And a+0 = ins(e,n,r+0) = ins(e,n,r) = a, since r has a smaller leading exponent.

**7.3** For x = ω^e·n + r in normal form: r < x and e < x. And a+b ≠ 0 iff a ≠ 0 or b ≠ 0.
 r = 0, or the leading exponent of r is below e. *e < ω^e·n + r for all n, r:* induction on e. For e = ω^g·m + s the hypothesis for g gives g < e; and g is the leading exponent of the left side, e that of the right side. The last claim: ins(e,n,x) is never 0.

**7.4** (a⊙e)⊙f = a⊙(e+f); 1⊙f = ω^f; ω^{e+f} = ω^e⊙f; a⊙f ≠ 0 iff a ≠ 0. These are the clauses, with 7.2 and the last claim of 7.3.

**7.5** ω^e·k + ω^e = ω^e·(k+1) (from ins), and ω^e·k + r in normal form is the sum of ω^e·k and r.

**7.6** cnf(s) ≠ 0 iff s is live. Induction on the script; 7.3, 7.4.

## 8. The comparator is a total preorder

**8.1** cmp(u,v) = −cmp(v,u). *Induction* on u+v, for expressions, terms and sums; the clauses are mirror images. So cmp(u,u) = ≡, and not u < v is the same as v ≤ u.

**8.2** For a move u: if s₁(u;x) ≠ >, then s₂(u;x) = s₁(u;x); if s₂(u;x) ≠ >, then s₃(u;x) ≠ >. And if s₁ = <, then s₂ = <; if s₂ = <, then s₃ = <. *Proof.* If s₁ ≠ >, then p < x and s₁ = s₂. If s₂ ≠ >, then q < x and s₃ = s₂, or q ≡ x and c = [], and then s₃ = <. If s₂ = <, then q < x (for q ≡ x the value is ≡ or >), and s₃ = s₂.
 The *parts* of a move ⟨n;p,q;c⟩ are p, q and a, if c has the first term (a,e) with an atom a. From the definition:
 (i) s₁(v;y) = < means: every part of v is < y.
 (ii) s₁(v;y) ≠ > means, for v = ⟨n′;p′,q′;c′⟩: p′ < y; and q′ < y, or q′ ≡ y and c′ = []; and in the case q′ < y, if c′ has a first atom a′: a′ < y, or a′ ≡ y and c′ = [(a′,0)]. In particular each part of v is ≤ y.

**8.3 (the scan lemma)** For a move u and an expression x: s₁(u;x) = > ⇒ u > x; s₁(u;x) = ≡ ⇒ not u < x.
 *Induction* on u+x, for all pairs (u,x) with this sum. Transitivity is not known yet and is not used. For x = seed: u > x. Let x = v = ⟨n′;p′,q′;c′⟩, u = ⟨n;p,q;c⟩, and let a, a′ be the first atoms of c, c′ if they exist. The hypothesis holds for (u,z), z a part of v, and for (v,y), y a part of u. We also use it in the form: v ≤ y ⇒ s₁(v;y) ≠ >; v < y ⇒ s₁(v;y) = <.

 *(D1) If s₁(u;v) = >, then s₁(v;u) = <.* There is a part y of u with
 (α) v < y, and s₁(u;z) = > for all z < y; or (β) v ≤ y, and s₁(u;z) = > for all z ≤ y.
 Look at the reason for s₁(u;v) = >. — Not p < v: (β) with y = p; for z ≤ p, not p < z. — p < v and q > v: (α) with y = q; for z < q the scan s₂ is >. — q ≡ v and c ≠ []: (β) with y = q; for z < q as before, for z ≡ q because c ≠ []. — q < v and s₃(u;v) = >, a > v: (α) with y = a; for z < a: s₃(u;z) = >, and s₂(u;z) is > in each of its cases, since c ≠ []. — q < v, a ≡ v, and c is not [(a,0)]: (β) with y = a; for z < a as before; for z ≡ a: s₃(u;z) = >, again s₂(u;z) = >.
 In case (α), s₁(v;y) = <, and by (i) every part z of v is < y. In case (β), s₁(v;y) ≠ >, and by (ii) every part z of v is ≤ y. So in both cases s₁(u;z) = > for each part z of v, and by the hypothesis z < u. By (i) s₁(v;u) = <.
 *(D2) If s₁(u;v) = ≡, then s₁(v;u) ≠ >.* Now p < v, and either q ≡ v, c = [] (put y = q), or q < v, c = [(a,0)], a ≡ v (put y = a). In both cases s₁(u;z) = > for z < y, and s₁(u;z) ≠ < for z ≡ y, by the definition of the scans. So by the hypothesis a part z of v with z < y is < u, and one with z ≡ y is ≤ u. Since v ≤ y, s₁(v;y) ≠ >, and (ii) holds for v and y. So p′ < u. If q′ < y, then q′ < u; and if there is a′, then a′ < u, or a′ ≤ u and c′ = [(a′,0)]. If q′ ≡ y and c′ = [], then q′ ≤ u. In each case s₁(v;u) ≠ >.

 *Conclusion.* Let r = s₁(u;v) be > or ≡. To show: cmp(u,v) = > if r = >, and cmp(u,v) ≠ < if r = ≡.
 * n < n′: cmp(u,v) = r. n > n′: cmp(u,v) = −s₁(v;u); (D1), (D2).
 * n = n′, p > p′: cmp(u,v) = −s₂(v;u); (D1), (D2) with 8.2.
 * n = n′, p < p′: not p′ < p, so s₁(v;p) = >, so p < v by the hypothesis, and r = s₂(u;v) = cmp(u,v).
 * n = n′, p ≡ p′: again p < v, so r = s₂(u;v). If q > q′: cmp(u,v) = −s₃(v;u); (D1), (D2) with 8.2. If q < q′: q′ > q gives s₁(v;q) = >, so q < v, and r = s₃(u;v) = cmp(u,v).
 * n = n′, p ≡ p′, q ≡ q′: cmp(u,v) = cmp(c,c′). s₁(v;q) is > if c′ ≠ [], and is > or ≡ if c′ = []; so q ≤ v, and q ≡ v only if c′ = [].
  If q ≡ v: c′ = []; r = > means c ≠ [], so c > c′; and in any case c is not below [].
  If q < v: r = s₃(u;v) is not <, so c has a first atom a with a ≥ v. If c′ = [] or c′ begins with a term without atom, c > c′. Else c′ = (a′,e′)::r′. If a > v, then s₁(v;a) = < by the hypothesis, so a′ < a and c > c′. If a ≡ v, then s₁(v;a) ≠ >, and by (ii) (c′ ≠ []) a′ < a, so c > c′, or a′ ≡ a and c′ = [(a′,0)]. In this last case: r = > means that c is not [(a,0)], so its first exponent is not 0 or it has a second term, and c > c′; r = ≡ means c = [(a,0)], so c ≡ c′. ∎

**8.4 (parts)** For u = ⟨n;p,q;c⟩: p < u; q ≤ u; q ≡ u only if c = []; c ≤ [(u,0)]. *Proof.* Not u > u, so s₁(u;u) ≠ > by 8.3; use (ii) and s₃(u;u) ≠ >.

**8.5 (transitivity)** u ≤ v ≤ w ⇒ u ≤ w, for expressions and for sums; hence also u < v ≤ w ⇒ u < w and u ≤ v < w ⇒ u < w (else w ≤ u, and w ≤ u ≤ v or v ≤ w ≤ u contradicts the strict premise; the same three objects).
 *Induction* on u+v+w. If one of u, v, w is the seed, it is clear. Let u, v, w be moves with parts as before, v with ′, w with ″. Order the keys (n;p,q) of moves lexicographically, p and q by cmp.
 1. *key(v) < key(u).* Then cmp(u,v) = −s_i(v;u) for some i. Since u ≤ v, s_i(v;u) ≠ <, so s₁(v;u) ≠ < by 8.2, and by (i) there is a part y of v with u ≤ y. By 8.3 for (v,w), s₁(v;w) ≠ >, so y ≤ w by (ii). The hypothesis for u, y, w gives u ≤ w.
 2. *key(w) < key(v).* In the same way there is a part y of w with v ≤ y. The hypothesis for u, v, y gives u ≤ y. So s₁(w;u) ≠ < by (i), and by 8.3 not w < u.
 3. *Neither.* So n ≤ n′ ≤ n″. First, s₁(u;w) ≠ >: s₁(u;v) ≠ > by 8.3, so (ii) holds for u and v; with v ≤ w and the hypothesis (in the strict forms, for a part of u, v, w), (ii) holds for u and w: p < v ≤ w gives p < w. If q ≡ v and c = [], then q ≤ w, and s₂(u;w) is < or ≡. If q < v, then q < w; and a < v gives a < w, while a ≡ v and c = [(a,0)] give a ≤ w.
  If n < n″: cmp(u,w) = s₁(u;w). If n = n″, all three stages are equal, and p ≤ p′ ≤ p″, so p ≤ p″. If p < p″: cmp(u,w) = s₂(u;w) ≠ > by 8.2. If p ≡ p″: then p′ ≤ p″ ≤ p, so p ≡ p′ ≡ p″ (the hypothesis for p′, p″, p), and q ≤ q′ ≤ q″, so q ≤ q″. If q < q″: s₃(u;w) ≠ >. If q ≡ q″, all three are ≡ in the same way, so c ≤ c′ ≤ c″, and c ≤ c″ by the hypothesis for sums.
 *Sums.* If one is [], clear. Else the first terms are compared first: transitivity for them comes from the hypothesis for the atoms and from 7.1; if all first terms are ≡, use the hypothesis for the rests; if one of the two comparisons of first terms is strict, so is the third, by the strict forms. ∎

So ≤ is a total preorder on expressions, on terms and on sums, and in all comparisons an object may be replaced by one that is ≡ to it.

**8.6 (monotone)** n ≤ n′, p ≤ p′, q ≤ q′, c ≤ c′ ⇒ u = ⟨n;p,q;c⟩ ≤ v = ⟨n′;p′,q′;c′⟩. *Proof, no induction.* By 8.4 for v: p < v; q ≤ v; c ≤ c′ ≤ [(v,0)]; and q ≡ v implies q′ ≡ v, so c′ = [] and c = []. So s₁(u;v) ≠ >, hence s₂, s₃ ≠ >. Under the assumptions cmp(u,v) is s₁(u;v), s₂(u;v), s₃(u;v) or cmp(c,c′).

## 9. Operations on sums

x, y, z are sums, t is the first term of y. Inductions are on x, for all other sums.

**9.1** x = h::x′ sorted ⇒ x′ < x. If x′ = [], clear. Else its first term h′ is ≤ h; if h′ < h, clear; if h′ ≡ h, the hypothesis says that the rest of x′ is < x′.
**9.2** x, y sorted ⇒ x⊕y and x⊙f are sorted. (If not h < t, the first term of x′⊕y is that of x′ or t, and h is below neither.) Hence sum_E(s) is sorted (induction on the script).
 For all x, y, sorted or not: **each term of x⊕y is a term of x or of y.** For x = [] or y = [] this is clear; for x = h::x′ the value is y, or h::(x′⊕y), and the hypothesis holds for x′.
**9.3** (x⊕y)⊕z = x⊕(y⊕z), for all sums; (x⊙e)⊙f = x⊙(e+f). *First:* for y = [] or z = [] both sides are the same by definition. Let y, z ≠ [] with first terms t, t₁. Induction on x, first term h (x = [] is clear). The first term of y⊕z is t if not t < t₁, and t₁ if t < t₁ (then y⊕z = z); so it is the larger of the two. If h < t: both sides are y⊕z. If not h < t, but h < t₁: then t < t₁, y⊕z = z, and both sides are z. Else both sides begin with h; the hypothesis. *Second:* 7.2, 7.3.

## 10. The tree of an expression

This section maps each expression to a tree, so that an embedding of the trees does not lower the expression. Two things need care. A move and a term of a sum are both written with f; they are kept apart by g, which occurs in the tree of every expression, but never in the tree of a notation. And the stage of an expression is counted from the stage of the move around it.

**10.1 The trees.** For numbers k, i, notations x, expressions u and sums s:
 * ν(0) = c; ν(k+1) = f(ν(k), c, c).
 * ε(0) = c; ε(ω^e·n + r) = f(ν(n−1), ε(e), ε(r)).
 * τ_i(seed) = g(c); τ_i(⟨n;p,q;c′⟩) = g^{n∸i}( f(τ_n(p), τ_n(q), σ_n(c′)) ); and τ_i(none) = c.
 * σ_i([]) = c; σ_i((o,e)::r) = f(τ_i(o), ε(e), σ_i(r)).

 So g does not occur in ν(k) or ε(x), and g occurs in τ_i(u) for each expression u (inductions on k, x, u).

**10.2 Notations.**
 (1) *If f(x₁,x₂,x₃) ⊴ ν(k), then x₂ = x₃ = c, and if moreover x₁ = ν(m), then m < k. If ν(m) ⊴ ν(k), then m ≤ k.* Induction on k; for each k the second statement follows from the first, since ν(m) = f(ν(m−1),c,c) for m ≥ 1. k = 0: f(…) is not ⊴ c. k+1: if f(x₁,x₂,x₃) goes into a component, this is ν(k), and the hypothesis applies. Componentwise: x₂ ⊴ c, x₃ ⊴ c, and ν(m) ⊴ ν(k) gives m ≤ k.
 (2) ***ε(x) ⊴ ε(y) ⇒ x ≤ y.*** Induction on y, for all x. x = 0 is clear; if y = 0, then ε(x) = c and x = 0. Let x = ω^e·n + r, y = ω^{e′}·n′ + r′. If ε(x) ⊴ ν(n′−1): by (1) ε(e) = ε(r) = c, so x = ω⁰·n, and n < n′; so x < y. If ε(x) ⊴ ε(e′) or ε(x) ⊴ ε(r′): x ≤ e′ or x ≤ r′ by the hypothesis, and both are < y by 7.3. Componentwise: n ≤ n′ by (1), e ≤ e′ and r ≤ r′ by the hypothesis; so x ≤ y.
 (3) *If s = (o,e)::r and σ_i(s) ⊴ ε(x), then o is none and e < x.* If o were an expression, g would occur in ε(x), by 1.4 (1). The rest by induction on x; x = 0 is impossible. Let x = ω^a·n + b. If σ_i(s) ⊴ ν(n−1): ε(e) = c by (1), so e = 0 < x. If σ_i(s) ⊴ ε(a) or ⊴ ε(b): e < a or e < b, and 7.3. Componentwise: e ≤ a by (2), and a < x.

**10.3 Orderly expressions.** The seed is *orderly at i*; ⟨j;a,b;s⟩ is orderly at i if i ≤ j, and a, b and s are orderly at j. A sum is orderly at j if it is sorted and each of its atoms is orderly at j; terms without an atom are allowed. If something is orderly at j and i ≤ j, it is orderly at i.
 **For each source p, legal or not, and each n: p⟨n⟩ is orderly at n.** *Induction on p, for all n.* seed: clear. raise t: t⟨n+1⟩ is orderly at n+1, so at n. move p q K w: the stage is n; p⟨n⟩, q⟨n⟩ and all K_k⟨n⟩ are orderly at n by the hypothesis. The sum is sorted by 9.2, and each atom in it is one of the K_k⟨n⟩ (for sum_E(s), induction on the script s: for x⊕y by 9.2; x⊙f is [], x, or one term with the first atom of x, if there is one).

**10.4 Lemma.** Let i ≤ j, let the expression u and the sum s be orderly at i, and the expression v and the sum t orderly at j. Then
 (A) **τ_i(u) ⊴ τ_j(v) ⇒ u ≤ v;**
 (B) τ_i(u) ⊴ σ_j(t) ⇒ t ≠ [], the first term of t has an atom b, and u ≤ b;
 (C) σ_i(s) ⊴ τ_j(v) ⇒ s ≤ [(v,0)];
 (D) σ_i(s) ⊴ σ_j(t) ⇒ s ≤ t.

 *One induction for all four, on the object at the right side* (v or t), *for all u, s, i, j.* In the form of 1.2 the formula for a number x is: for all u, s, i, j as in the lemma, (A) and (C) hold with v = x if x is an expression orderly at j, and (B) and (D) hold with t = x if x is a sum orderly at j. After the quantifiers this is a test (section 6). The hypothesis is used only for the parts p′, q′, c′ of v, and o′, r′ of t. The seed is ≤ each expression, and [] is ≤ each sum; so in (A) let u be a move, and in (C), (D) let s = (o,e)::r. Then f occurs in the tree at the left side; in (B) g occurs in it. In all comparisons 8.5 is used without mention.

 *v = seed.* τ_j(v) = g(c) contains no f; by 1.4 (1) there is nothing to show.

 *v = ⟨n′;p′,q′;c′⟩.* Then i ≤ j ≤ n′; p′, q′, c′ are orderly at n′, and τ_j(v) = g^{n′−j}(Y) with Y = f(τ_{n′}(p′), τ_{n′}(q′), σ_{n′}(c′)).
 (∗) If k ≤ n′, u is orderly at k, and τ_k(u) goes into a component of Y, then u ≤ v. For by the hypothesis (A), (A), (B): u ≤ p′, or u ≤ q′, or u ≤ b for the first atom b of c′. Now p′ < v, q′ ≤ v, c′ ≤ [(v,0)] by 8.4; the last gives b ≤ v.
 (A) Let u = ⟨n;p,q;c⟩, i ≤ n, and X = f(τ_n(p), τ_n(q), σ_n(c)). By 1.4 (2) there is a ≤ n−i with n−i ≤ a+(n′−j) and g^a(X) ⊴ Y. Put k = n−a. Then i ≤ k ≤ n, k ≤ i+(n′−j) ≤ n′, u is orderly at k, and g^a(X) = τ_k(u). If it goes into a component of Y, use (∗). Else a = 0, because Y begins with f; so n = k ≤ n′, and X ⊴ Y componentwise. The hypothesis (A), (A), (D) gives p ≤ p′, q ≤ q′, c ≤ c′. By 8.6 u ≤ v.
 (C) If o is none, s < [(v,0)]. Let o be an expression. By 1.4 (2) with a = 0, σ_i(s) ⊴ Y. Into a component: by the hypothesis (C), (C), (D), s ≤ [(p′,0)], or s ≤ [(q′,0)], or s ≤ c′; and each of these is ≤ [(v,0)] by 8.4. Componentwise: τ_i(o) ⊴ τ_{n′}(p′), so o ≤ p′ < v by the hypothesis (A), and s < [(v,0)].

 *t = [].* σ_j(t) = c contains neither g nor f; nothing to show.

 *t = (o′,e′)::r′.* Then σ_j(t) = f(τ_j(o′), ε(e′), σ_j(r′)); o′ (if it is an atom) and r′ are orderly at j.
 (B) Into the first component: it contains g, so o′ is an atom, and u ≤ o′ by the hypothesis (A). Into the second: impossible, since ε(e′) contains no g. Into the third: by the hypothesis (B) r′ has a first atom b with u ≤ b. Since t is sorted, (o′,e′) is not below the first term of r′; so o′ is an atom and b ≤ o′. Componentwise: then τ_i(u) begins with f, so u = ⟨i;p,q;c⟩, and τ_i(q) ⊴ ε(e′); impossible, since g occurs in τ_i(q).
 (D) Into the first component: o′ is an atom, since f does not occur in c; by the hypothesis (C) s ≤ [(o′,0)] ≤ t. Into the second: by 10.2 (3) o is none and e < e′; so s < t, whether o′ is an atom or not. Into the third: s ≤ r′ < t, by the hypothesis (D) and 9.1. Componentwise: if o is none and o′ an atom, s < t. If o is an atom, g occurs in τ_i(o), so o′ is an atom, and o ≤ o′ by the hypothesis (A); if o < o′, then s < t. There remain the cases o ≡ o′, and o, o′ both none. By 10.2 (2) e ≤ e′; if e < e′, then s < t. If e = e′: r ≤ r′ by the hypothesis (D), so s ≤ t. ∎

**10.5** **τ₀(p⟨0⟩) ⊴ τ₀(q⟨0⟩) ⇒ p⟨0⟩ ≤ q⟨0⟩**, for all sources p, q. By 10.3 and 10.4 (A).

## 11. Part (b) of the theorem

Assume KT(c,g,f), and let (U_n) be a sequence of canonical codes with U_{n+1} ≺ U_n for all n, given by its graph G. Put p_n = canon(src U_n) and t_n = τ₀(p_n⟨0⟩). The sequence (t_n) exists by Δ⁰₁-comprehension: t = t_n if and only if t = τ₀(canon(src x)⟨0⟩) for some x with (n,x) ∈ G, and if and only if this holds for all such x; the functions are p.r. KT(c,g,f) gives i < j with t_i ⊴ t_j. By 10.5, **p_i⟨0⟩ ≤ p_j⟨0⟩**.
On the other hand U_{n+1} ≺ U_n says p_{n+1}⟨0⟩ < p_n⟨0⟩. By induction on m, p_{i+m+1}⟨0⟩ < p_i⟨0⟩; with e = p_i⟨0⟩ fixed the formula is "for all x: if (i+m+1,x) ∈ G, then canon(src x)⟨0⟩ < e", and the step is 8.5. For m = j−i−1: p_j⟨0⟩ < p_i⟨0⟩. This contradicts p_i⟨0⟩ ≤ p_j⟨0⟩. ∎

Of canon, print and the parser only this was used: they are p.r. functions.

## 12. Uniqueness of tidy expressions; scripts and words

**12.1** tidy(e) ≡ e, for expressions and sums. *Induction on e.* For a sum: the first atom, and the rest. For a move: the hypothesis and 8.6 in both directions give w ≡ e for the w of 4.1; and tidy(e) is w or something that is ≡ w.

**12.2** *Reduced* is defined by recursion: the seed is reduced; a move w = ⟨n;p,q;c⟩ is reduced if p, q and c are, and neither w ≡ q nor w ≡ hd(c); a sum is reduced if all its atoms are (not only the first, which alone is a "part" in the sense of 8.2). **tidy(e) is reduced.** Induction on e: tidy(e) is tidy q, or an atom of tidy c (or the seed), or w itself; and w is taken only if neither w ≡ tidy q nor w ≡ hd(tidy c).

**12.3** **u, v reduced and u ≡ v ⇒ u = v,** for expressions and sums. *Induction on u, for all v.* Expressions: the seed is ≡ only to the seed. Let u = ⟨n;p,q;c⟩, v = ⟨n′;p′,q′;c′⟩. If a scan s_i(u;v) is ≡, then q ≡ v or hd(c) ≡ v, by 2.3; with u ≡ v this gives q ≡ u or hd(c) ≡ u, against "reduced". In the same way no scan s_i(v;u) is ≡. So cmp(u,v) = ≡ was given by the last clause: n = n′, p ≡ p′, q ≡ q′, c ≡ c′; the hypothesis. Sums: both are [], or the first terms are ≡, and so are the rests. ≡ of the first terms: both have no atom, or both have one, and these are ≡, so equal; the exponents are ≡, so equal by 7.1.

**12.4** e is *printable at i* if e = seed, or e = ⟨j;a,b;s⟩ with i ≤ j, a and b printable at j, s sorted, and each term of s has an atom, which is printable at j. If e is printable at j and i ≤ j, then at i. **e printable at i ⇒ tidy(e) printable at i.** *Induction on e, for all i;* for sums: if s is sorted, so is tidy(s), and if all atoms of s are printable at j, so are those of tidy(s). Sorted: by 12.1 the terms of tidy(s) are ≡ to those of s. Move ⟨j;a,b;s⟩: tidy(b), the first atom of tidy(s), and w are printable at j or, for w, at i; and i ≤ j.

**12.5 Base letters.** Inductions on t.
 (1) If all base letters of t are i, then sel_i t = t and sel_{≠i} t is dead. If i is no base letter of t, then sel_{≠i} t = t and sel_i t is dead.
 (2) The base letters of process i x t are among those of x and those of t that are ≠ i. (For all x.)
 (3) The base letters of read d w are letters of w; if w is scoped at d, they are < d. (Induction on w, for all d: those of read (d+1) w′ are < d+1, and by (2) d itself is removed.)
 (4) If t is dead, then sum_E(t) = [], for each E. (nil: clear. say p is live. s;s₁: both are dead, and []⊕[] = []. s^a: s is dead, and []⊙f = [].)

**12.6 Skeletons.** The skeleton sk(s) is s with each exponent a replaced by the notation cnf(a). live, cnf, sum_E and the base letters depend only on sk(s) (induction on s, for all s′ with the same skeleton; for sum_E because sum_E(s^a) uses only cnf a). For a p.r. function f on numbers, f·k is the skeleton k with f applied to its base letters; exponents are not touched. In the same way cnf s = cnf s′ if f·sk(s) = sk(s′).
 (1) *Let f(q) = j ⇔ q = i for all base letters q of t. If f·sk(x) = sk(x′) and f·sk(t) = sk(t′), then f·sk(process i x t) = sk(process j x′ t′).* Induction on t, for all x, x′, t′. t′ has the same outermost form as t. nil: clear. say p: t′ = say f(p), and p = i ⇔ f(p) = j. s;s₁: the hypothesis for s, then for s₁. s^a, s′^{a′} with cnf a = cnf a′: a and a′ are both live or both dead, by 7.6. Dead: the hypothesis for s. Live: f·sk(sel_i s) = sk(sel_j s′) and f·sk(sel_{≠i} s) = sk(sel_{≠j} s′) (induction on s, for all s′); so the same clause applies on both sides, and the exponents b^a, b′^{a′} have the same cnf.
 (2) *Renaming.* Let |w′| = |w|, and for all k let p = w[k], w′[k] = f(p), with: p < d and f(p) < j, or p ≥ d and f(p) = j+(p−d). Then **f·sk(read d w) = sk(read j w′)**. Induction on w, for all w′, d, j, with f fixed. For the rest of w and d+1, j+1 the assumption holds again (for p = d: f(p) = j < j+1). A base letter q of read (d+1) (rest) is a letter of w, so f(q) = j ⇔ q = d by the assumption. Now (1).

**12.7** *If all base letters of t are i, then sum_E(process i x t) = sum_E(x) ⊙ cnf(t) and cnf(process i x t) = cnf(x) ⊙ cnf(t),* for all x. Induction on t, for all x.
 nil: ⊙ 0. say i: x^(say 0) gives ⊙ 1. s;s₁: 9.3, 7.4 with cnf s + cnf s₁. s^a, a dead: cnf(s^a) = cnf s ⊙ 0 = cnf s, and the hypothesis for s. s^a, a live, s live: by 12.5 (1) the value is (x;c)^(s^a) with c dead, so sum_E(c) = [] by 12.5 (4), and the sum is sum_E(x) ⊙ cnf(s^a). s dead: the value is x;(c^a) with c dead, and cnf(s^a) = 0. For cnf the same, with 7.6.

**12.8 append.** app x t is defined by the clauses of process without the letter i: app x nil = x; app x (say p) = x;say p; app x (s;s₁) = app (app x s) s₁; app x (s^a) = x;(s^a) if a is live, else app x s. It is p.r. as in 6.1.
 (1) If i is no base letter of t: process i x t = app x t. Induction on t, for all x; for s^a with a live use 12.5 (1).
 (2) If i is no base letter of t: process i x (app y t) = app (process i x y) t. Induction on t, for all y; for t = say p or s^a with a live, app y t is y;t, and the clause for ; with (1) applies.
 (3) **sum_E(app x t) = sum_E(x) ⊕ sum_E(t), cnf(app x t) = cnf x + cnf t.** Induction on t, for all x; 9.3, 7.2; for a dead exponent sum_E(s^a) = sum_E(s) ⊙ 0.
 (4) *If w ≠ [] and all base letters of read (d+|w|) z are < d, then read d (w++z) = app (read d w) (read (d+|w|) z).* Induction on w, for all d. Let Z = read (d+|w|) z; d is no base letter of Z. w = [p]: process d (say p) Z = app (say p) Z by (1), and read d [p] = say p. w = p::w₁, w₁ ≠ []: by the hypothesis for d+1 it is process d (say p) (app (read (d+1) w₁) Z), and (2).

**12.9 join.** *Let z be scoped at d. Then sum_E(read d join_d(w,z)) = sum_E(read d w) ⊕ sum_E(read d z), and cnf(read d join_d(w,z)) = cnf(read d w) + cnf(read d z). If w is scoped at d, so is join_d(w,z).*
 Let n = |w|, z′ = sh^d_n(z). 12.6 (2) applies with f(p) = p for p < d and p+n for p ≥ d, j = d+n: f·sk(read d z) = sk(read (d+n) z′). The base letters of read d z are < d, so f does not change them. So read d z and read (d+n) z′ have the same skeleton, hence the same sum and cnf, and base letters < d. For w = [] we have z′ = z. For w ≠ [] use 12.8 (4), (3). Scoped: z[r] < d+r gives z′[r] < d+n+r.

**12.10 Pure words.** w is *pure* if for all k < |w|: w[k] = 0 or 3 ≤ w[k] < 3+k. So a pure word is scoped at 3, and the base letters of read 3 w are 0. join₃ of pure words is pure.
 (1) *w pure ⇒ tg_d(w) is scoped at d+1, all base letters of read (d+1) tg_d(w) are d, and cnf(read (d+1) tg_d(w)) = cnf(read 3 w).* 12.6 (2) with f = tg_d on letters, 3 for d and d+1 for j: letters < 3 go to d < d+1, letters p ≥ 3 to d+1+(p−3).
 (2) *w pure ⇒ v = 0::tg₃(w) is pure and cnf(read 3 v) = ω^{cnf(read 3 w)}.* read 3 v = process 3 (say 0) (read 4 tg₃(w)); by (1) and 12.7 its cnf is 1 ⊙ cnf(read 3 w).
 (3) **pw(f) is pure and cnf(read 3 pw(f)) = f.** Induction on f = ω^e·k + r. By the hypothesis for e and (2), v is pure with cnf(read 3 v) = ω^e. By 12.9 and induction on k, v^{(k)} is pure, and its notation is ω^e·k for k ≥ 1 (7.5). By 12.9 and the hypothesis for r, pw(f) has the notation ω^e·k + r.

**12.11** *Let E be a list of length d, s a sorted sum, i+|s| ≤ d, and let s[k] have the atom E[i+k] for all k < |s|. Then digits_d(i,s) is scoped at d, and **sum_E(read d digits_d(i,s)) = s**.*
 *Induction on s, for all i.* s = []: clear. s = (E[i],f)::s′. Let g = i::tg_d(pw f). By 12.10 g is scoped at d, and read d g = process d (say i) (read (d+1) tg_d(pw f)), where all base letters of the last script are d and its cnf is f. By 12.7 sum_E(read d g) = [(E[i],0)] ⊙ f = [(E[i],f)]. By the hypothesis for s′, i+1 and by 12.9, digits_d(i,s) is scoped at d and has the sum [(E[i],f)] ⊕ s′. This is s, because s is sorted: the first term of s is not below that of s′.

**12.12** **e printable at i ⇒ real_i(e)⟨i⟩ = e.** First (raise^m p)⟨i⟩ = p⟨i+m⟩ (induction on m, for all i). *Induction on e, for all i.* e = ⟨j;a,b;s⟩, i ≤ j: real_i(e)⟨i⟩ = (move (real_j a) (real_j b) K digits_{|s|}(0,s))⟨j⟩. By the hypothesis its operands are a and b, and K_k⟨j⟩ is the atom of s[k]. By 12.11 with E = K⟨j⟩, i = 0, its sum is s.

## 13. Part (a) of the theorem

**13.1** If parse(U) is defined, it is legal. So src(U) is legal for every U (the seed is legal).
 *D(m,k,P) = p ⇒ p is legal: induction on m, for all k and P.* The value seed is legal, and raise t with t = D(m′,k+1,P). A value of M(m′,k,P) is pack(p,q,events) with p, q legal by the hypothesis. *Claim:* if St(xs,V) = (e₀,…,e_{r−1}) is defined, then each e_i is a legal kid, or a link l < |xs|+i. Induction on V, for all xs, with m′, k, p, q fixed: e₀ is a value D(m′,k,Y′), or a link l < |xs|; e_{i+1} is the event number i of some St(xs++[c],V′), so it is a legal kid or a link l < |xs|+1+i. With xs = [] and d = r: K_i is a legal kid or the seed; w[i] is i < d, or d+l with l < i. So w[i] < d+i, w is scoped at d, and the move is legal.

**13.2** **p legal ⇒ p⟨n⟩ is printable at n.** *Induction on p, for all n.* seed: clear. raise t: t⟨n+1⟩ is printable at n+1, so at n. move p q K w: the stage is n; p⟨n⟩, q⟨n⟩ and E = K⟨n⟩ by the hypothesis. The sum is sorted by 9.2. Its terms have atoms from E: for all scripts s whose base letters are < |E|, each term of sum_E(s) has an atom from E (induction on s: for x⊕y by 9.2; x⊙f is [], x, or one term with the first atom of x). The base letters of read |K| w are < |K| by 12.5 (3), as w is scoped at |K|.

**13.3** **p legal ⇒ canon(p)⟨0⟩ = tidy(p⟨0⟩).** By 13.2 and 12.4 tidy(p⟨0⟩) is printable at 0; now 12.12.

**13.4 Conclusion.** ≺ is irreflexive (8.1) and transitive (8.5). Let U, V be canonical codes with neither U ≺ V nor V ≺ U, and p = src U, q = src V. Then canon(p)⟨0⟩ ≡ canon(q)⟨0⟩. By 13.1 and 13.3 this says tidy(p⟨0⟩) ≡ tidy(q⟨0⟩). Both are reduced (12.2), so they are equal (12.3). Hence canon(p) = real₀(tidy(p⟨0⟩)) = canon(q), so print(p) = print(q). Since U and V are canonical codes, U = print(p) = print(q) = V. ∎

## 14. Two facts that are not part of the theorem

**14.1** For legal p: canon(p)⟨0⟩ ≡ p⟨0⟩, by 13.3 and 12.1. So for canonical codes U ≺ V ⇔ (src U)⟨0⟩ < (src V)⟨0⟩. And if τ₀((src U)⟨0⟩) ⊴ τ₀((src V)⟨0⟩), then not V ≺ U, by 10.5.
**14.2** *One pair is enough for one break.* Let U_0, …, U_j be canonical codes. If i < j and t_i ⊴ t_j for the trees t_n = τ₀(canon(src U_n)⟨0⟩), then U_{n+1} ≺ U_n fails for some n with i ≤ n < j. This is the argument of section 11, without KT(c,g,f); the finite sequence is a number, so the formula there is a test.

## 15. Where a reader should be most careful

1. **The theorem does not test its own definitions.** Part (b) uses of canon, print and the parser only that they are p.r. A wrong parser would not make the proof fail; it would only make the theorem speak about other codes. The same holds, up to 13.1 to 13.3, for part (a). So sections 2 to 5 must be compared with the intended objects separately: the choices and their order in 5.4, the renaming numbers δ and (o∸4)+λ, the maps in 5.1, and the three cases of tidy.
 *What they are to be compared with.* (a) "Tape", in the sense of a table of rows with a step, and the rank of a tape are due to Qi, *Notes on Laver tables*, arXiv 2501.06733 (Definition 2.6 of version 5, "basic Laver pattern", and the operations after it). The page `lanes/main/mixed/EXPOSITION.md`, section 1, states these notions in words. They are not used in this text. (b) Sources, print, canon and the parser are definitions of this project, not of Qi. What justifies them are theorems of the project that use ranks: the tapes print(p) of legal sources p are tapes in Qi's sense and have a rank, and ≺ is the order of the ranks (same page, sections 2 and 3). (c) That sections 2 to 5 say the same as the project's formal definitions is proved for the formal version on the standard numbers, not for the wording here. The wording was programmed twice: by its author, and the program agreed with the formal definitions on 250 sources and 273 tapes (`NOTE.md`, section 4); and by a second session from this text alone, which found the values of 5.6 (`../paper-read/NOTE.md`). A reader of another model reports that it programmed the text and found the same values (section 17, point 12); its program is not on file. All this is a test on examples.
2. **hd(c)** is the atom of the *first term*, not the first atom that occurs in c. For sorted sums the two agree.
3. **6.2 and 6.3:** the arguments of the parser are found during the run. Check that every one of them is ≤ P, and that every choice in the stream uses at least one row.
4. **8.3:** transitivity is not available there. Check that every comparison used is an instance of the hypothesis, of 8.1, or of the definition of the scans.
5. **8.5, case 3:** the strict forms are used for triples with a smaller sum.
6. **10.4:** the four statements are proved together, by one induction on the right side. In (A) check that k ≤ n′: here it matters that the stages are counted from the stage around (with n symbols g instead of n∸i the statement is false: take s = seed, e = ⟨1; s,s; []⟩, u = ⟨2; s,s; []⟩, v = ⟨1; s,e; []⟩, and X = f(g(c),g(c),c); then g(g(X)) ⊴ g(f(g(c),g(X),c)), but v < u). The assumption i ≤ j is needed too: for u = e, i = 1 and v = ⟨0; s,s; []⟩, j = 0 both trees are X, but v < u. In (B), third component, "sorted" is used. In (D), second component, only terms without an atom can occur (10.2 (3)).
7. **12.6 (1), (2):** the letters i and j correspond only for the base letters that occur; f is fixed during the induction, but d and j change.
8. **12.3** is for objects with one code each (1.1). With a coding in which different numbers stand for the same expression it is false.
9. In 13.3 it is essential that tidy keeps "sorted"; that is where 12.1 is used.

## 16. Names in the formal version

They are in a file of their own, `LEAN-NAMES.md`, so that nobody has them before the eyes who judges this text. An independent reader is asked not to open it before the verdict is written.

## 17. Differences from the older text

The older text is `lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md` (23 December). No step of it was found wrong. This text is shorter, or more complete, in these places:
1. **Part (b)** applies the hypothesis to the trees of canon(src U_n) instead of src U_n. The order compares exactly these sources; so section 8 of the older text (canon keeps the value) is not needed for part (b).
2. **Part (a)** uses canon(p)⟨0⟩ = tidy(p⟨0⟩) (13.3) at once. The older text goes through canon(p)⟨0⟩ ≡ p⟨0⟩; that is now 14.1, outside the theorem.
3. **One recursion lemma** (1.3) replaces a lemma with fuel and one without. The size of an object is its code; weights are gone.
4. **The parser** is total because all pieces have codes ≤ P (6.2); the older text used a set C(U) of tapes closed under the operations. For the stream the older text gives two measures, one with fuel (its item 5 of section 3) and the right one without (item 9); only the second is left.
5. **The definition of the parser is written out.** The older text left two arguments as "(…,…)" and said "undo its renaming" without the numbers. They are in 5.1 and 5.4 now. As a definition the older text was incomplete at this place.
6. **Scripts:** 12.7 holds for every x, not only for a sum with one term; 12.8 (3) gives the sum of an append; so the induction in 12.11 needs no accumulated sum, and two lemmas of the older text (skeletons of an append; the sum bracketed from the left) are gone. (These simplifications come from the formal version by another session, `finite-scripts/NOTE.md`.) The two operations "join" and "shift in digits" are one operation join_d, and "high" is tg₃ (on pure words, where alone it is used, they agree).
7. The condition "i is not a base letter of x" in the older (BL) is not needed (12.5 (2)).
8. s₃ is defined by its cases, and s₃(u;x) = cmp(c,[(x,0)]) is a remark; so the recursion of cmp visibly calls only parts.
9. The monotone laws for a+b, a⊙f, x⊕y and x⊙f are gone; no step needs them now.
10. Left out: the remark on Kruskal's theorem for branching ≤ 3 at the end of section 10 of the older text. It is not needed for the theorem. It rests on a cited source [source read in part, hand].
11. **The hypothesis is smaller, and section 10 is new.** The older text, and this one until the afternoon of 24 December, assumed KT(Σ), Kruskal's theorem for four constants and four symbols b₀, …, b₃ with three places; it gave each source a tree over Σ and each such tree a value. Now each expression has a tree over c, g, f. KT(Σ) implies KT(c,g,f): read c as one of the constants, g(x) as b₁(x,c,c) and f as b₀; if two trees over c, g, f, read in this way, are embedded over Σ, they are embedded as they stand (induction on the right side; c is embedded in every tree over c, g, f). Whether KT(c,g,f) implies KT(Σ) is not said here. The idea of the map is from the project's lane `next-needs-3`, the present form from `wo-kruskal`. This form of section 10 has been read once, by another session of the same model, which had seen the formal version before; it found no wrong step (`../read-section-10/NOTE.md`).
12. **Readings and repairs.** On 24 December only sessions of the author's model read this text (`../paper-read/NOTE.md`, and point 11). On 25 December it was read once by another model (OpenAI GPT-6 (Codex), by its own account), which had this text and a letter alone and had not seen the formal version or earlier notes. It gives about 3 minutes for reading, rebuilding and computing. Its verdict: complete after small repairs, no false step (`lanes/astra/R-finite-proof-read/REPLY.md`). The repairs were made after that: the formula for uniqueness in 1.3; the terms of x⊕y in 9.2; dead scripts in 12.5 (4); the sequence as a graph in 1.2 and 11; the quantifiers in 12.6; the list in section 18; what occurs in g^a(X) in 1.4; a few references. **Nobody but the session that entered them has read them.** The definitions, the order, the trees and the hypothesis are unchanged.

## 18. Instructions for an independent reader

**Purpose.** This proof counts as complete only when a reader who had no part in it has reconstructed every step on the codes and has recorded a verdict for each. Please work from this text alone. Do not use the names of the formal version (section 16), and do not take "it is proved in Lean" as a reason to accept a step. If you have seen the project's Lean files or earlier notes, say so.

**For each step record:** its number; your verdict: *right* (you rebuilt the argument yourself), *right with a gap* (say what was missing and how you closed it), *not rebuilt* (say why), or *wrong* (give the first false sentence and, if possible, a counterexample); which earlier steps it uses. Do not repair silently.

**The list that the verdict must cover.**
1. *Totality* (sections 1, 6). Lemma 1.3, with a proof of your own. For each row of the table: do the calls listed include all calls of the definition, and does the size go down? For the comparator: all pairs in the clauses. For the parser: 6.2 (every piece ≤ P) and 6.3 (every choice uses a row).
2. *Notations* (section 7): each law, with the place where normal form is used.
3. *The comparator* (section 8): 8.1 to 8.6. For 8.3 write down each case of (D1), (D2) and of the conclusion, with the pair to which the hypothesis is applied.
4. *Sums and trees* (sections 9, 10, and 1.4 (1), (2)): for 10.4 one line for each of (A) to (D), each form of the right side and each component, with the instance of the hypothesis that is used.
5. *Part (b)* (section 11). Which facts about canon, print and the parser are used?
6. *Normal-form identities* (section 12): 12.6, 12.7, 12.9, 12.10 (3), 12.11, 12.12.
7. *Legality* (13.1), with the induction on the stream.
8. *Linearity* (13.2 to 13.4), and 14.1.
9. *Induction formulas.* For each induction: the variable, the variables that are universally quantified, and whether what remains is a p.r. test. The list is below. Is there any induction in the text that is not in it?
10. *Comprehension.* Which infinite sets or sequences are formed? (The text says: the code set, the order, and the sequence (t_n) in section 11.) Is each Δ⁰₁ in the given data?
11. *Definitions* (sections 2 to 5): is each of them unambiguous? Program them, if you can, and say on which inputs you ran the program. Section 5.6 has values to compare with.

| Induction | On | For all | Also in the step |
|---|---|---|---|
| 1.1 (codes do not grow) | the list | the other list | |
| 1.3 | j; the size z; the size r | –; y and the levels, all bounded; z, b | |
| 1.4 (1); g^a(X); (2) | the tree t; a; b | s; –; a | |
| 6.1 (clause for s;t) | the list items(s) | x | |
| 7.1 to 7.4 | the notation (7.1: sum of the codes) | the other notations | |
| 7.6 | the script | – | |
| 8.1, 8.3, 8.5 | sum of the codes | the objects with this sum | |
| 9.1 to 9.3 | the sum x | the other sums | |
| 9.2 (sum_E sorted) | the script | – | |
| 10.1 (where g occurs) | k; x; u or s | –; –; i | |
| 10.2 (1); (2); (3) | k; the notation y; the notation x | m, x₁, x₂, x₃; x; – | |
| 10.3 | the source p | n | on the script |
| 10.4 | v or t | u, s, i, j | |
| 11; 14.2 | m | x, with (i+m+1,x) ∈ G; – | |
| 12.1, 12.2 | the expression or sum | – | |
| 12.3 | u | v | |
| 12.4 | e | i | |
| 12.5 (1), (2), (4); 12.5 (3) | the script; the word | –, x, –; d | |
| 12.6, first claims | the script s | s′ | |
| 12.6 (1); (2) | the script; the word | x, x′, t′; w′, d, j | sel commutes with f: on the script s, for all s′ |
| 12.7, 12.8 (1) to (3) | the script | x (or y) | |
| 12.8 (4) | the word w | d | |
| 12.10 (3) | the notation | – | on k |
| 12.11 | the sum s | i | |
| 12.12 | m; e | i | |
| 13.1 | m | k, P | on V, for all xs |
| 13.2 | the source p | n | on the script |
| 17, point 11 (not part of the theorem) | the tree at the right side | the tree at the left side | c is embedded in every tree: on the tree |

**Final verdict.** One of: *complete* (all steps right); *complete after the listed repairs*; *incomplete* (list the open steps); *wrong* (first false step). Add who you are (person, or model and version), what you had seen before, and how long you worked.
