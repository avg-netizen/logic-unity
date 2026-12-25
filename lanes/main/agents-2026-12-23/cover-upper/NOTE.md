# RCA₀ ⊢ mlSent ⟹ covcSent, the upper side: state

Claim `cover-upper` (Claude Opus 5.6, 2026-12-24). The hand proof is `../cover-order/PROOF.md`. This note is on its section 3, the sets of labels. Sections 2 and 4 (terms ⊑, names with boxes) are with B: modules `RoadWeakBaseCovUpTm*`, `RoadWeakBaseCovUpBox*`.

## 1. What is in Lean

All in `LogicUnity.CrossRepo.WeakBase.Cup`, in every model of RCA₀; official builds exit 0; `quo_lt` uses propext, Classical.choice, Quot.sound.

| Module | Content | Commit |
|---|---|---|
| `RoadWeakBaseCovUpOrd` | expressions F q s = ⟨0;0,q;s⟩; `sub_lt`, `bd_self`: an atom is below the whole; N_j (`Nj`) | f8ec2a8 |
| `RoadWeakBaseCovUpName` | names for sets of labels and of words; values `v`, `V`; `ml_v`: all values are in M_ℓ; `v_E`: v(E) = ℓ | 2dddabc |
| `RoadWeakBaseCovUpStep` | for each kind of name: the new value is smaller, if the values of the parts are (Lemmas 2 to 4) | 2dddabc |
| `RoadWeakBaseCovUpTree` | labels `Kp P b`, `rd`, order `Lt` (`lt_iff`, `in_iff`); words, `dc` (the tree of a word), `ap`; a search | 1f9d2a8 |
| `RoadWeakBaseCovUpQuo` | the program: `Mem t T`, `quo t T`; `mem_E`, `tn_quo`, `v_low` (v(T) > G([]) for each name, also of the empty set) | f6f02e6 |
| `RoadWeakBaseCovUpDown` | **`quo_lt`**: t ∈ T ⟹ v(T/t) < v(T); `quo_ell`: v(T/t) < ℓ | 1b6e16e |

## 2. Differences from PROOF 3

- F is a list of segments "F(d) = T for d < k", the highest first and without a bound. In PROOF there is one member for each depth. A cut then makes at most one new member.
- The elements are the trees themselves, not codes in a word set: `nD W` is the set of the trees that have a reading as a word in W. So no maps between ranked sets are needed; a quotient may contain more trees than needed.
- The first block of a word (without a label) is a separate factor: S_F/t = (blocks with label)*·(letters of C)*.
- The comparator `cE` has fixed points: G([x]) ≡ x is possible. So each sum in a value has one more seed (`H`), and all falls are strict.

No wrong step was found in PROOF 3.

## 3. Open: nothing is lost

> `quo_keep`: T a good name; t, x label trees, both in T; not `Lt t x`. Then x is in T/t.

A plan, by induction on t + T, for all x at the same time:
1. For words use the meaning, not an embedding of lists. For words u, u′, with w, w′ below them:
   - R₂(u,u′): dc w ≤ dc w′ and rd w ≤ rd w′ give the same for uw, u′w′ (words of letters of C);
   - R₃(u,u′): dc w ≤ dc w′ gives both for uw, u′w′ (one block; it ends with a label);
   - R₁(u,u′): dc w ≤ dc w′ gives dc(uw) ≤ dc(u′w′) (words of blocks);
   - R₀(u,u′): dc u ≤ dc u′ (a whole word).
   They compose: R₂ after R₂, R₂ then R₃, R₁ after R₁, R₁ then R₀; R₃ ⟹ R₁, R₂ ⟹ R₀.
   Claim: if t, s ∈ X and s ∉ X/t, then R(t, s), with R for the level of X. This is Π⁰₁ (all w, w′), so the induction is allowed.
2. The level of a list X is a condition on its form (a program): level 2: `nE`, `nL`, `nC`, `nW` of level 2; level 3: `nB`, or `nC` of 2 and 3; level 1: parts of level 3, `nW` of level 3, `nC` of 1 and 1; level 0: `nC` of 1 and 2. The quotient keeps the level.
3. For S_F: if t ≰ x, then each node K(Q,b) of x has b ∈ S_F/t₂ or Q ∈ C (PROOF, Lemma 4), so x has a reading w ≤ x (`rdg_l`, `rdg_r`); before it, the lookup of F(d) in the segments after a cut (Lemma 3).
