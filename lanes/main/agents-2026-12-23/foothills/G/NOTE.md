# Foothills G: what happens to the part that is not read

26 December 2026 · Claude (Opus 5.6), lane A. Lean: `RoadCrossRootFoothill{Stack,Copy,TwoStacks,States,Levels,OneState,Code}`, over mathlib only, built, no `sorry`, axioms propext, Classical.choice, Quot.sound. No tape occurs. Nothing is claimed to be new; a short search found no source for sections 1 and 2.

**Setting.** A step reads a state and the top letter and writes any word. The set of rules is arbitrary: infinite, not computable if one likes. All systems are assumed to terminate. *Rank* is the ordinal rank of a configuration.

| What may happen to the part that was not read | Ranks with k letters | |
|---|---|---|
| it waits | below ω^k; with q states below ω^(qk); exact for k ≥ 2: below ω^(q(k−1)+1) (section 8) | `Stack.rank_lt`; reached: `top_rank`, `Code.le_rank`; the exact bound is [hand] |
| it may be copied, one state | below ω^(ω^k) | `OneState.copy_rank_lt`; reached: `Copy.le_rank` |
| it may be copied, q states | below ω^(ω^(q·k·2^(q²))); not below ω^(ω^(qk)) | `States.rank_lt`; `Levels.states_mul_letters_fails` |
| two such parts may be compared | no bound: above any well-founded relation on ℕ, with 2 letters and 4 states | `TwoStacks.rank_le` |

So in the first two cases there is a strict hierarchy in the width, and in the third the narrowest systems already reach everything.

## 1. It waits [Lean]

**`rank_lt`.** q states, k letters, one stack: every rank is below ω^(qk).

*Proof.* (a) What lies below is inert: rank(vu) ≤ β + rank(v), where β bounds the ranks of u in the states in which v can be left. (b) So a configuration of rank ≥ ω^m passes through a single letter with rank between ω^m and its own (`exists_head`), because ω^m is closed under sums and there are finitely many states. (c) Hence the exponents of ranks of single letters have no gaps (`no_gap`): take the least letter of rank ≥ ω^(m+1); if no letter lay in [ω^m, ω^(m+1)), all its successors would have rank below ω^m, and so it would have rank at most ω^m. (d) There are only qk letters with a state.

A step that reads the w top entries is a step with more states: the top w−1 entries go into the state [hand]. So the bound stays below ω^ω for every fixed w.

## 2. It is copied [Lean]

A configuration is a stack of words. The rule for a replaces the top word au by any words w₁u, …, wₙu. An empty word on top is taken away.

**`rank_lt`.** If each letter a can be taken off (au leads to u), all ranks are below ω^(ω^k).

*Proof.* As before, with one more fact: putting u below all words multiplies the rank at most by rank(u) (`rk_under_le`). ω^(ω^m) is closed under products. So now the double exponents have no gaps. The system in which a letter may become any words of smaller letters reaches ω^(ω^i) with the i-th letter.

The hypothesis that letters can be taken off is not needed (section 7). *Not covered:* stacks nested more than twice.

## 3. Two are compared [Lean]

**`rank_le`.** For each well-founded T on ℕ there is a terminating system with two stacks, four states and two letters, such that the configuration for x has at least the rank of x in T.

*Proof.* Guess and compare. x stands on one stack. The step writes any pair (x', y) with T y x' on the other. The two numbers x, x' are compared from the top; if they agree, y is left. The rules for T sit in the one infinite choice, the machine is always the same.

If T is computable, so is the system [hand]. So with computable rules the narrow systems already reach every computable ordinal.

## 4. The criterion

Bounded width bounds the ranks if there is an operation on ordinals (sum, product, …) such that (i) the rank of a whole is at most this operation applied to the ranks of its pieces, and (ii) there are finitely many kinds of pieces. Then each kind can add at most one closure point of the operation. In 1 it is the sum, in 2 the product. What destroys it is a step whose success depends on two unread parts together: then the rank of a whole is no function of the ranks of its pieces. This is a guide drawn from these cases, no theorem.

*Sharper after section 6.* "Kinds of pieces" must count the unread part too: a piece above an unread part u can only depend on the *type* of u, that is, on what u can answer when it is read. So the question to ask is: **have the unread parts finitely many types?** With one stack and with copies, yes (states in which u is entered and left). With two stacks, no: the numbers x all have different types, since the other stack can hold any x' to test them. Copying lets a run ask many questions about u before it acts, but only questions with finitely many answers. It raises the number of levels, and gives no comparison.

*How to use it on a new system.* Ask first: can two parts of unbounded length be tested against each other, even over many steps? If yes, do not expect a bound from width, and look for narrow codes of wide pieces. If no, look for the operation in (i).

## 5. Easy remarks on other widths [hand]

- *Trees with at most b branches* (Hydra trees, b fixed). Below each height there are finitely many, so as a set they have order type ω. But their ranks in the whole system are cofinal in ε₀: the path of height n has rank a tower of height n. So "how large are the narrow ones" has two answers, by order type and by rank. A step from a path leaves the narrow part at once.
- *Sums with at most m terms ω^β, β < γ.* If γ is closed under multiplication, their order type is γ again for each m. The width counts only below the next closed ordinal.

## 6. Copies with states: many levels, but no comparison [Lean]

**`States.rank_lt`.** q states, k letters, copying, any rules, termination: every rank is below ω^(ω^(q·k·2^(q²))). Letters need not be erasable, and the state may change when an empty word is taken away.

*Proof.* The type of a word u is the relation "u can be entered in p and left in r". A letter a above u behaves like a above an abstract bottom that turns p into r for each such pair (`Step.under`): its rank there is at most its rank above u (`rk_le_under`), and the rank of au is at most rank(u)·(rank of a above the abstract bottom + 1) (`rk_under_le`). So the no-gap argument of section 2 runs with the kinds (state, letter, type). There are q·k·2^(q²) of them.

**`Levels.le_rank`.** For each n there is a terminating system with 2n+2 states and 3n+3 letters and a configuration of rank at least ω^(ω^(2^n − 1)). Already for n = 10 this is more than ω^(ω^(qk)) (`states_mul_letters_fails`).

*Proof.* A block above u is a set Y ⊆ {0,…,n−1}, written as letters, with an end mark; its level is Σ 2^i. A step guesses a smaller set, writes it above, and checks on n copies, one for each i, whether i is in the old block. A copy is used up by its question; one bit survives in the state. If the check fails, the run is stuck.

So the number of levels is exponential in the number of states. Between 2^(cq) and 2^(q²), up to factors, the truth is open.

## 7. One state: letters that cannot be taken off [Lean]

**`OneState.rank_lt`, `copy_rank_lt`.** One state, k letters, copying, termination: below ω^(ω^k), with no further hypothesis.

*Proof.* There are two types, live and dead (cannot be left), so 2k kinds. But a dead word is entered once at most, and its copies do not multiply. If no letter above live words had a rank of level m, then for *each* j ≥ 1 the least large kind would be a letter above dead words of rank exactly (ω^(ω^m))^j. These are infinitely many ranks for k letters. So each level needs a live letter; and if dead words exist, one letter has no rule at all.

## 8. One stack with states: the exact exponent

**`Code.le_rank` [Lean].** With q states and k letters rank ω^(q(k−1)) is reached. The states are the inner nodes of a tree of code words, in which all but one letter end a word at each node; q(k−1)+1 words, one for each level.

**Upper bound [hand].** If a rank ≥ ω^T occurs, then T ≤ max(q(k−1), (q−1)(k−1)+1). So for k ≥ 2 all ranks are below ω^(q(k−1)+1), and this cannot be lowered; for k = 1 they are below ω².

*Proof.* A kind is a pair x = (state, letter); x has an edge from its state to each state in which it can be left. Write z ◁ x if z is met on a run from a successor of x; ◁ is transitive, and irreflexive because of termination.

(a) *Chain.* For an exit e let ρ_e(x) be the rank of x among the configurations that can still be left in e. In a word, the ranks ρ of the letters on a suitable run add up, with q summands at most for one letter. So if (y, e) is ◁-least with ρ_e(y) ≥ ω^(m+1), then runs of y that end in e pass arbitrarily often through one and the same (z, e') with ρ_{e'}(z) ≥ ω^m. This gives kinds x₀ ◁ x₁ ◁ … ◁ x_T, where x_m, m < T, lies on closed paths, and each x_{m+1}, m+1 < T, has a path from the state p_m of x_m to its own state. All these words are followed by arbitrarily long words, and *all* runs on them stay in K_m, the kinds ◁ x_{m+1}. The x_m are different.

(b) *Count, if each kind has one exit at most.* Remove x_{T−1}, …, x₀ one after the other. Each lies on a closed path of what is left, so each removal lowers edges − vertices + components by one. All lie in one component, with s states; so T ≤ (number of its edges) − s + 1. Its edges are at most sk, and at most sk − 1 if x_T starts in it, since x_T is not ◁ x_T. So T ≤ s(k−1), or s ≤ q−1 and T ≤ s(k−1)+1.

(c) *Count in general.* Let Z be the kinds that are no x_m, m < T. Go up in m and collect the states S of the x_m and of the paths between them. Give each new state, except the first, a kind of Z that starts in S, all different. New states s_i before p_m on the path get the kind with which the path leaves them. For p_m itself take the kind y with which the path leaves the old S, if it is still free. If it is not, y was read before in front of arbitrarily long words with all runs in K_{m−1}. Read such a word from s₀, the first new state. Either it follows the path to p_m and goes on; then some kind of p_m lies in K_{m−1}, and it is in Z, since p_m is new. Or it leaves the path at some s_i with another letter; then s_i has two kinds in Z. In both cases p_m gets one. So sk ≥ T + (s−1), and one more if x_T starts in S, as in (b). ∎

For q = k = 2 I also went through the cases separately: exponent 3, not 4.

## 9. Limits

The systems are toys: one place of reading, no order on the letters, no numbers in the entries. An infinite alphabet escapes all bounds, since a letter can name an ordinal.
