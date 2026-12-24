# kruskal-case: plan (one page)

Question: which case of Kruskal's theorem is the covering of recognized tapes? Everything here is [hand] until the modules `RoadWeakBaseKtc*` say otherwise.

**Step 1, legality.** `Leg (mov p q [k] [0])` asks: p, q, k legal, and the letter 0 < |K| + 0 = 1. So it is legal for all legal p, q, k, without any condition. Its tree is b₂(p, q, k), because read 1 [0] = say 0. So one constant c (the seed) and one ternary symbol are there. Step 1 holds.

**More than step 1.** Let N be the set of terms over
 c (constant), g (one place), h and k (two places), f (three places),
in which **the second place of k contains no g and no f**. Embedding as in KT(Σ). Target:

> **RCA₀ derives: (each sequence of recognized tapes has U_i covered by U_j for some i < j) iff (each sequence in N has t_i embedded in t_j for some i < j).**

From below (principle ⇒ N), a map γ from N to legal sources; s is the seed:
 γ(c) = move s s [s] [0]; γ(f(x,y,z)) = move γx γy [γz] [0]; γ(g x) = raise γx; γ(h(x,y)) = move s s [γx,γy] [0,1];
 γ(k(x,e)) = move s s [γx] (0 :: B(e,1,2)), where B(e,l,i) is the word, to be written from the place i on,
 B(c,l,i) = [l,i]; B(h(x,y),l,i) = B(x,l,i) ++ B(y,l,i+|x|) ++ [i]; B(k(x,y),l,i) = B(x,l,i) ++ B(y,i,i+|x|), |x| the length of B(x,…).
Trees: k(x,e) gives b₂(s,s,b₁(b₀(γx,J),τe)), J a tree of nils, τc = b₁(a₁,a₁), τh(x,y) = b₁(b₀(τx,τy),a₁), τk(x,y) = b₁(b₀(τx,J),τy).
Claim: tree γu ⊴ tree γv ⇒ u ⊴ v. The constant c is not sent to the seed: with γ(c) = s the term f(c,c,z) would be embedded in h(p,q) as soon as z is embedded in p. This is the false embedding that A's review expected; a larger constant removes it.

From above (N ⇒ principle), a map δ on trees of sources: seed ↦ f(c,c,c), nil ↦ g(c), b₃(x) ↦ g(δx), b₀ ↦ h, b₂ ↦ f, b₁(x,e) ↦ k(δx,κe), and on exponents κ(a₁) = k(c,c), κ(a₀) = h(c,c), b₀ ↦ h, b₁ ↦ k. Claim: δu ⊴ δv ⇒ u ⊴ v.

**What follows without further maps.** N contains all terms over {c,g,h,f}, so the principle gives KT of that signature (step 1 is the part {c,f}); N is contained in the terms over Σ′ = {c,g,h,k,f}, so KT(Σ′), one constant instead of four and places 0,1,2,2,3, is enough.

**The symbol that cannot be coded.** k with a free second place. If X ⊂ Y, y ∈ Y is not embedded in any element of X, and e : Y → X with "e u ⊴ e v ⇒ u ⊴ v", then y, e y, e e y, … has no good pair, and from e y on it is in X. So a good X has no such e. With X = N and y = k(c,g(c)): no function of the model codes all terms over Σ′ into N, if the principle holds. The same remark for a second constant shows that no coding goes from two incomparable constants plus f to one constant plus f. This is a statement on maps of terms only.

**Order of work.** `KtcTree` (N, γ and δ on trees, both claims), `KtcWord` (the words B), `KtcMain` (both directions in every model, no map), `KtcSen` (sentences). Small tests of both claims: `scratch/small.py`, 0 false embeddings.
