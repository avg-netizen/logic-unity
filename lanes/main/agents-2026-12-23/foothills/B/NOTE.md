# Foothills B: two climbs

Lane B, 26 December 2026. No safeguard stop. No row of `BLOCKED-OPUS56.md` was attempted. Everything here is about arbitrary systems and about finite labelled forests, not about tapes.

## Verdict

1. **A computable order that proves termination is real information.** Even for systems whose runs have at most two steps it may not exist. Where a computable WQO exists, a computable linear order need not [Lean]. The dividing line is whether reachability is decidable.
2. **Coverings without a gap condition are a WQO because they are weak.** For ordered forests with k labels the maximal order type is φ_k(0): at least [Lean], at most [hand].

## Part 1. Certificates of termination

**Setting.** States are natural numbers, 0 is the end, and from x ≠ 0 a run may go to s(x, n) for any n; s is computable. A *certificate* is a relation r such that each infinite sequence has i < j with r(f i, f j), and no run goes from x to a y with r(x, y). Then all runs end (`wf_of_cert`).

| Theorem | Statement | Grade |
|---|---|---|
| **`no_enumerable_cert`** | a system with runs of at most two steps and **no** certificate that can be enumerated, transitive or not; so no computable WQO | [Lean] |
| **`wqo_not_linear`** | a system with runs of at most two steps and a computable WQO as certificate, but no computable linear order (nor any computable total relation) | [Lean] |
| `monotone_wqo_not_linear` | the same with monotone steps: if r(x, y), each step from x is also a step from y. The runs of this system end; they are not bounded by two | [Lean] |
| **`width_hierarchy w`** | a system with a computable WQO of width at most w + 1 as certificate, and none of width at most w, even enumerable | [Lean] |
| `good_not_reach` | if runs end, "y is not reached from x" has a good pair in each sequence. So only transitivity and enumerability cost anything | [Lean] |
| **`linear_of_decidable_reach`** | if reachability is decidable and runs end, there is a computable well-order as certificate | [Lean] |
| `computable_wellorder` | the tool: a computable well-founded partial order extends to a computable well-order. Known (Kierstead and Rosenstein); own proof | [Lean] |

Modules `RoadFootCertificates` (716 lines) and `RoadFootWidth`; axioms propext, Classical.choice, Quot.sound; in no root file.

**How the negative ones work.** A block of states waits for program number e. When the program says "x ≤ y" for two states of the block, the first such answer switches on the step x → y. The number n of the step serves as the time given to the program. So s stays computable, and reachability is only enumerable.

**How the positive one works.** Insert each new state into the list as high as allowed: just below the lowest entry that must be above it. This entry is its parent. Parents go strictly up in the given order, so in the tree of parents all paths away from the root are finite; the children of a node lie in the order of their numbers. The list is the order "children first" on this tree, and that is a well-order.

**Two additions [hand].**
- *Relative to the halting problem* there is always a well-order as certificate, however large the ranks are: reachability is enumerable, so apply the positive theorem with that oracle. The question "which certificates exist" is therefore only about the first level.
- *The price in length:* if the system has rank ρ, the well-order of the proof has type at most ω^ρ + 1. A node of rank ρ(u) with its subtree has type at most ω^ρ(u) + 1, for each child has a smaller rank, so finite sums of the children stay below ω^ρ(u).

**Weak points.** The systems are built by diagonalization; they show what cannot be had in general and say nothing about a natural class. I did not search whether the negative theorems are known.

## Part 2. The strength of coverings without a gap condition

**Setting.** Finite ordered forests, labels 0, …, k − 1 on all points. A covering is a strictly increasing map (in preorder) that keeps labels and "above". The image may have more relations, and meets need not be kept. For one ≤₁-chain with labels this is the order of `code_chain_wqo`.

**Theorem.** For k ≥ 1 the maximal order type is φ_k(0). So it is ε₀ for one label, φ₂(0) for two, and φ_ω(0) is the supremum over all finite k.

**At least** [Lean: `RoadFootCoverType`, `cover_type_lower`; with `ext_of_map` of N:max-types]. Let φ̄_c list the values φ_c(x) with x < φ_c(x). Put v(empty) = 0 and v(tree with label c over A, then B) = φ̄_c(v(A)) + v(B). A covering of F by G gives v(F) ≤ v(G) (`v_mono`), and each ordinal below φ_k(0) is a value (`v_onto`). The sum is the ordinary one, since the forests are ordered. *Program test* before the proof, with the natural sum: 1 to 3 labels, 115,914 coverings, no failure (`scratch/veblen_forests.py`).

**At most** [hand]. Write o for the maximal order type. For a finite label set of j labels and a WQO K let W_j(K) be the forests with these labels, in which also end points with letters from K may occur (compared by ≤ in K). *Claim:* for j ≥ 1, o(W_j(K)) ≤ φ_j(o(K) + 1), and ≤ φ_j(0) if K is empty. W_0(K) is the set of finite words over K, with o ≤ ω^ω^(o(K)+1) [memory: de Jongh and Parikh, Schmidt].

1. *Demands.* A demand is a finite word s of labels and letters. A forest Y meets the empty word; it meets c·s′ if above some point with label c it meets s′; it meets k·s′ if there is an end point with a letter ≥ k and the part of Y after this point meets s′.
2. *A forest X with m points is covered by each Y that meets* (all labels, then all letters of X)^m: send the points of X, in preorder, to one place in each round. The images of points with labels form a chain, and all later images lie above them.
3. So it is enough to bound A(s), the forests that do not meet s, below φ_j(o(K) + 1), for all s. Induction on j, then on o(K), then on the length of s.
4. *s = c·s′.* The lowest points with label c have only members of A(s′) above them. Take each of these cones as one letter. Then Y is in W_(j−1)(K ⊕ A(s′)). A covering of the new forests gives one of the old. By induction the type is at most φ_(j−1)(o(K) ⊕ o(A(s′)) + 1), or the bound for words if j = 1. Both are below φ_j(o(K) + 1), which is closed under φ_(j−1), sums and ω^ω^x.
5. *s = k·s′.* If no letter ≥ k occurs, Y is in W_j(K∖↑k), where K∖↑k has a smaller type. Otherwise cut Y at the first such end point y. Let q₁, …, q_r be the points below y. Then Y is given by y, the forest before q₁, the forest after the tree of q₁, and the word of the triples (label of q_i, what lies above q_i before q_(i+1) or y, what lies above q_i after that). The parts before are in W_j(K∖↑k), the parts after in A(s′). If the word goes into another word in the sense of Higman, and the other parts too, the forests cover each other. So the type is made from smaller ones by sums, products and ω^ω^x, and stays below the ε-number φ_j(o(K) + 1).

With K empty, step 5 does not occur, and φ_j(0) is closed under φ_(j−1).

**The same proof for labels from a WQO Q** (compared by ≤) with 1 ≤ o(Q) < Γ₀ gives o ≤ φ_{o(Q)}(0) [hand]: in step 4 the other points have labels in Q∖↑c. So these types stay below Γ₀. The lower bound for such Q is open (outpost 5).

**What this says.**
- With meets kept, already the ordered trees without labels go beyond Γ₀ (small Veblen ordinal) [memory]. Dropping "meets are kept" makes the order larger, so it relates more pairs, and the type falls to ε₀. No gap condition is needed because hardly any strength is left.
- The rank of a system is at most the type of its certificate. A certificate made from coverings of forests with finitely many labels therefore bounds all ranks by φ_ω(0).

**Weak points.** The upper bound has no second reader and is not in Lean. The case with leaves is not treated; no conclusion about it should be drawn from here.

## Where one could go on

Outposts 3 (decidable reachability for natural classes such as the Hydra), 5 (labels from a WQO) and 4 (coverings and the ordinal of the core), in this order; see `PROGRAMME.md`.
