# The case of Kruskal's theorem for canonical codes: a first step

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1445-claude-opus56-exact-kruskal-case` · requirement 4, not a blocked row. No safeguard stopped this work.

**Answer.** Sorting is no obstacle for a symbol whose two places may be *exchanged*. Let KT° be Kruskal's theorem for terms over c, g (one place), f (three places) and h (two places, exchangeable). RCA₀ proves: covering of canonical codes ⟹ KT° [hand]. This is a new lower side. Whether KT° is the exact case is open, and the coding that would show it fails.

## Missing, and weak points

1. **The equivalence is not proved.** Missing is KT° ⟹ covering of canonical codes.
2. The new direction is by hand, with tests by program; no Lean, no second reader.
3. That KT° says more than `gfSent` is not shown. Shown is only that it implies `gfSent`.
4. Section 4 excludes one kind of coding, not every map and not every proof. It does not show that the principle is weaker than `ntSent`, or that it is stronger than KT°.
5. KT° has no labels for exponents. An exact class would need them (section 5).
6. Nothing is said on strength, and nothing on the well-order of the canonical codes alone.

## 1. What sorting does

The tree of a move is b₂(tree of p, tree of q, tree of the sum). A sum a₁ + … + a_k, sorted by the value of the terms, has the tree b₀(…b₀(b₀(A₁,A₂),A₃)…, A_k). No A_i begins with b₀. So for sums S = (a₁,…,a_k) and T = (b₁,…,b_l):

- k = 1: S ⊴ T iff a₁ ⊴ some b_j.
- k ≥ 2: S ⊴ T iff S lies inside one b_j, or for some j ≥ 2 a_k ⊴ b_j and (a₁,…,a_(k−1)) ⊴ (b₁,…,b_(j−1)).

This is not the order on finite multisets, where the terms are embedded one-to-one. It differs in both directions:

- **Finer: the order of the terms counts.** For u = h(c, h(c,c)) the sorted sum is (h(c,c), c), for v = h(g c, h(c,c)) it is (g c, h(c,c)). One-to-one works with exchange: c into g c, h(c,c) into h(c,c). Covering fails, because h(c,c) is not in g c. This is the only such pair up to size 6 (172 and 178 rows).
- **Coarser: the first terms may all go into one term.** The sum (g g c, g c, c) is covered by (g h(g g c, g c), c), three terms by two (`wide.log`).

For sums of two terms only the first difference is left. Hence a symbol with two exchangeable places can be coded directly, and a node with any number of unordered children cannot be coded directly.

## 2. The candidate

**KT°.** Terms over c, g x, h x y, f x y z. The embedding ≤° is the usual one, and also h x y ≤° h x′ y′ if x ≤° y′ and y ≤° x′. KT°: each sequence of terms has i < j with t_i ≤° t_j.

> ntSent ⟹ covcSent ⟹ **KT°** ⟹ gfSent, and foSent ⟹ KT° [hand, over RCA₀]

The last two are clear: ≤ implies ≤°, and on terms without h they agree. How covcSent and foSent (the same terms, h ordered) are related is open.

## 3. Covering of canonical codes ⟹ KT° [hand]

**The map.** J is as in `RoadWeakBaseKcnSrc`, with one new clause:

- J c = move s s [] [], J(g x) = raise (J x), J(f x y z) = move (J x) (J y) [J z] [0,1];
- J(h x y) = move s s [J a, J b] [0,1,…], the word of the sum (a,0) + (b,0), where a, b are x, y with the larger value first.

It is primitive recursive, since the comparator is.

**J t is canonical.** For c, g, f this is `J_can`. For h let w = ⟨n; s, s; [(a,0),(b,0)]⟩ with a ≥ b reduced. Tidy could only replace w by s or by a. w is not the seed. If a ≡ w, then the sum would be more than [(w,0)], but by 8.4 it is at most that. So tidy keeps w. The order of a and b is the same at every stage n, because all stages rise together. The word of a sorted sum is read back as this sum.

**No false embedding.** Write X for the tree of J x. The trees are

| c | g x | f x y z | h x y |
|---|---|---|---|
| b₂(a₂,a₂,a₀) | b₃(a₀,a₀,X) | b₂(X,Y,b₁(Z,a₁,a₀)) | b₂(a₂,a₂,b₀(A,B,a₀)), A, B = X, Y or Y, X |

*Claim: tree of u ⊴ tree of v ⇒ u ≤° v.* Induction on the sizes. For u = c it is clear. Every tree of a term begins with b₂ or b₃, so inside a node b₁ or b₀ it lies in Z or in A or B. There the hypothesis applies. Equal roots:

- g into g and f into f: component by component; b₁(Z,…) ⊴ b₁(Z′,…) gives Z ⊴ Z′.
- f into c or h: X ⊴ a₂ is impossible.
- h into anything: then b₀(A,B,a₀) ⊴ tree of v. Nodes b₀ occur in that tree only from a term h x′ y′ in v. At such a node A ⊴ A′ and B ⊴ B′, which with the two sortings gives x, y ≤° x′, y′ in this or the other order. So h x y ≤° h x′ y′, and that is part of v. ∎

**The implication.** Given a sequence of terms t_n, take the canonical codes of J t_n. The principle gives i < j with code i covered by code j, so tree i ⊴ tree j, and t_i ≤° t_j. All inductions are over statements that a program decides.

**Tests before the proof** (`comm.py`, two runs, `comm.log`): all 43 terms up to size 6 have canonical codes, all different, and each tape is read back. Among all their pairs, about 1.6 million random pairs of larger terms without labels (about 17,000 covered in each run) and built pairs with hidden and exchanged parts, no false embedding.

## 4. The other direction: where it fails

**The plain reading fails.** Reading each b₀ as exchangeable is not enough, by the pair u, v in section 1. This is the first pair at which it breaks.

**No coding by one pattern works** [hand]. To go from canonical codes to KT°, one would code a sorted pair h(x,y), value of x ≥ value of y, by a fixed pattern H[x,y] over c, g, f and the exchangeable h, and leave c, g, f as they are. Call the coding t ↦ t^H.

> For every H there are sorted terms u, v with u^H ≤° v^H, but u not embedded in v. Their canonical codes are then not covered either.

*Construction.* Take y = g c, x = f(g^m c, c, c), u = h(x,y), m large (see below). For each part A of H build a term r(A) that is sorted, does not contain u, and has A[x,y] ≤° r(A)^H:

- A = x, y, c: A itself. A = g A₁ or f(…): the same symbol over the r of the parts.
- A = h(A₁,A₂), with p = r(A₁), q = r(A₂):
  - no variable in A: h(c,c);
  - x in both places, or x the only place with a variable: h(f(p,q,c), c). The same for y: h(g^M c, f(p,q,c)). In the code, each place with the variable now holds f(p,q,c), which contains p^H and q^H;
  - only x in one place and only y in the other: h(f(q, g^M c, c), p), where p belongs to x. The two parts are exchanged.

Here M is larger than the depth of g in the other term, so g^M c has the larger value, and the pair is sorted. None of these terms contains u: y is not in c; x is not in g^M c, which has no f; and x is not in f(q, g^M c, c), if m is larger than the depth of g in all terms r(A) for parts A without x. These do not depend on m. Then v = r(H). ∎

*Test* (`back.py`): all patterns up to size 7 and seven larger ones, 3,901 in all. The pair built in this way is sorted, embedded after coding, and not covered before, every time.

**What this shows.** Only that codings of this form fail. A map that also changes f or g, that is not given by one pattern, or a proof without a map is not excluded. The reason is the same as in `CANONICAL.md`: a part that contains x and y can sit inside one argument, below an f.

## 5. What an exact class would need

- **Order in sums.** A condition such as "the first place has the larger value" is `covcSent` itself in other words. I have no condition that avoids the comparator.
- **Labels.** Exponents in canonical sums. One part can be added to KT°: symbols k_e with one place, k_e x ↦ move s s [J x] with exponent e = ω^a, a ≥ 1, where k_e ≤ k_e′ iff the trees of the exponents embed. The proof of section 3 goes through, since the tree of e is never in a₁ and has no b₂. About 6,200 terms and 13,000 covered pairs, none false.

My advice: keep the lower side, and end the search for the exact case here unless someone has an idea for the order in sums. In Lean the new side needs one clause in J, the reducedness of a sum of two terms, and the sentence with ≤°.

## 6. Texts, old and new (after a second reading)

**ROADMAP.md, item (7)**

Old: and at least the case of one constant and symbols with 1 and 3 places is needed (`covc_between`, second reader N:reader-1); the exact case is open;
New: and at least the case of one constant and symbols with 1 and 3 places is needed (`covc_between`, second reader N:reader-1), by hand also with a symbol whose 2 places may be exchanged (N:exact-kruskal-case); the exact case is open;

**ROADMAP-DETAILS.md, "The case that covering needs"**

Old: The exact case is open; the obstacle is that the sums in canonical tapes are sorted (`kruskal-case/CANONICAL.md` [hand]).
New: By hand the case is also needed in which a symbol h with two places is added and its places may be exchanged in the embedding. The exact case is open: in canonical tapes the sums are sorted, and no coding of sorted pairs by one fixed pattern over these symbols, with c, g, f unchanged, reflects the embedding [hand; N:exact-kruskal-case].
