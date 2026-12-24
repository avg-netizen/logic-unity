# The covering principle for canonical codes alone: which class of terms?

All [hand]; tests: `scratch/canonical.py`, `canonical.log` (program of the definitions: `paper-read/scratch/defs.py`). Numbers like 8.4 are those of `finite-paper/PROOF.md`. Names as in NOTE.md. Principle (`covcSent`): each sequence of canonical codes has i < j with code i covered by code j. For canonical U covering compares the trees of canon(src U) (same rows, same tree), so the question is which trees canonical sources have.

**Which old sources are canonical?** γ(g x), if γx is and x is not the seed. γ(f(x,y,z)) = move γx γy [γz] [0] is not always: its value ⟨0;x,y;[(z,0)]⟩ can be ≡ z, and tidy then replaces it by z. γ(h(x,y)) = move s s [γx,γy] [0,1] is only if x ≥ y in value (and the value is not ≡ x), because sums are sorted. γ(k(x,e)) only if the word of e is the word of a normal form. Tested on terms over c, g, h, f: 471 of 930 canonical.

**Result: KT for {c, g, f} follows (one constant, one place, three places), without any order condition.**
 c ↦ move s s [] []; g x ↦ raise γx; f(x,y,z) ↦ **move γx γy [γz] [0,1]**, that is the sum [(z,1)] in place of [(z,0)].
 *Canonical.* Let w = ⟨n;p,q;[(z,1)]⟩. By 8.4 q ≡ w only if the sum is empty, so not here; and [(z,1)] ≤ [(w,0)], so z ≢ w. So w is reduced whenever p, q, z are; tidy changes nothing. raise adds 1 to all stages in the value, which changes no comparison, and real₀ gives raise back, because c is not sent to the seed. The word of [(z,1)] is [0,1].
 *No false embedding.* Trees: b₂(a₂,a₂,a₀); b₃(a₀,a₀,X); b₂(X,Y,b₁(Z,a₁,a₀)). Each value begins with b₂ or b₃, so it is in no constant and not at a node b₁. A value inside b₁(Z′,a₁,a₀) is inside Z′. At equal roots: for g, X ⊴ X′; for f, X ⊴ X′, Y ⊴ Y′ and b₁(Z,a₁,a₀) ⊴ b₁(Z′,a₁,a₀), which gives Z ⊴ Z′ (equal roots, or inside Z′). f into c at the root needs X ⊴ a₂, impossible; c is embedded in every term, so for u = c nothing is to show. Induction. ∎
 *Tests:* 377 terms, all canonical; 12,516 embedded pairs, 0 false.
 So **RCA₀ derives covcSent ⟹ KT{c, g, f}**, and in particular KT{c, f} (`cfSent`), once this is written in the models.

**A little more.** Symbols k_e with one place, k_e(x) ↦ move s s [γx] (word of [(x,e)]), e = ω^a with a ≥ 1, can be added; k_e ≤ k_{e′} iff the exponent trees embed. Tests: 3,189 terms, 9,332 embedded pairs, 0 false. A label e on f itself does not work: f_e(x,y,z) can go into f(x,y,z′) with the label found inside z′ (208 false pairs).

**Equivalence.** From above ntSent is enough; it has h (two places) and k with labels. The gap is h, that is the sums with two or more terms.
 Two arguments that both vary, under a node b₀, are atoms of one sorted sum. The first must be at least as large as the second, for all y. So either one sorts by cases, or the first atom contains y. Both fail in the tries made:
 * h(x,y) by cases, with an incomparable third term that shows the case: false for x = g c, y = g g c in h(h(c,c), h(h(c,y), h(x,c))) (2,812 false pairs built in this way; random pairs show none);
 * sum [f(x,y,·), y]: false for h(h(c,c),c) in h(c, f(h(c,c),c,c)), since x is found in y′ (143 false pairs);
 * two such sums under one node b₂: 11 false pairs.
 The pattern is the same each time: a part that contains x and y goes into y′ as a whole. This is not a proof that no map exists. The iteration lemma (`no_map`) gives nothing: for it one needs a term that is in no canonical tree, but h(x,y) can always be put into a larger canonical sum, [f(x,y,·), y].
 In the other direction the sorted sums would have to be coded into {c, g, f, k_e}; there the node of a sum and the node of a move compete for the one symbol with several places. I have no idea for that.
 The exact class is known only as a restatement: terms with "sorted" and "reduced" as conditions, and these conditions use the comparator. That is `covcSent` itself, not a case of Kruskal's theorem.

**Chances.** covcSent ⟹ KT{c, g, f} in Lean: about 95 %. Needed: canon(γt) = γt from `parts` (8.4) and the clauses of tidy and real; then `cod_prt`, `can_eq`, `tree_rows` and the scheme of `cov_good_nt`; a sentence and two derivations as in `KtcSen`. First step: the reducedness of ⟨n;p,q;[(z,1)]⟩ in every model. Equivalence with KT for a finite signature, or with a class whose condition does not use the order: 10 % or less, no first step. My advice: do the first, end the line for the second.

**Not claimed:** anything on the well-order of the canonical codes (`ndSent`, `codSent`). It follows from covcSent, not conversely as far as known; so the result does not say that KT{c, g, f} is needed for it. Nothing on strength, independence or novelty.

*Added later the same day:* covcSent ⟹ KT{c, g, f} is now in Lean (`covc_gf_prv`, `covc_between`; NOTE.md, last part). The k_e stay [hand].
