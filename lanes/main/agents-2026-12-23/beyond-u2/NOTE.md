# beyond-u2: which system comes after U2, and the first step

## Missing

- **No reduction beyond U2 is proved.** In Lean there are only the notations and their sum (`RoadWeakBaseRamSum`) and what Section 4 lists.
- Every ordinal in the table without a named source is **from memory**, and so is each statement "system X is covered by transfinite induction up to a". No literature was opened for this note.
- The recommended system does **not** contain the ω-jump, nor any set beyond the arithmetical ones. It says more about induction, not more about sets.
- Sizes are estimates, measured against N:gentzen-sets (12 modules, 4,833 lines).
- Nothing here says that the finite statement is independent of any system.

## 1. The candidates

τ is the type of the codes, the least ξ with φ(1,0,0,ξ) = ξ; φ(1,0,0,0) is the type of the notations `NFV` with the ternary function (`phiSent`). Both reductions that stand (PA, U2) use notations with first argument 0 only, that is, below Γ₀.

| system | ordinal | what the reduction needs beyond the library | size (gentzen-sets = 1) |
|---|---|---|---|
| U2 (stands) | φ(1,ε₀) | – | 1 |
| **A.** U2 + transfinite induction for all formulas along each fixed proper initial segment of `NFV` | φ(1,0,0,0) | one rule, one function symbol for the order, three kinds of tree nodes; no new cut elimination. Sum and powers on all notations | about 0.6, mostly copied |
| **B.** closed under the ω-jump, induction for all formulas (ACA₀⁺ with full induction) | φ(2,ε₀); ACA₀⁺ itself φ(2,0) | set terms for the jumps X^(n); ranks ω·k+n, which may fall when a set term is put in; one more operator, for a cut of rank ω·k, with φ(0,2,·) | 0.6 to 1 |
| **C.** jump hierarchies (ramified sets) along each fixed initial segment of notations | below φ(1,0,0,0), if the segment is | as B with ranks that are notations; operators E_ρ for each ρ, the step from β+ω^ρ to β with φ(0,ρ,·), by induction on ρ | 1 to 1.5, better after B |
| **D.** autonomous progressions | Γ₀ | C, and a proof that each step's order is a well-order inside the system before | C and about 0.5 |
| **E.** ATR₀; ATR with full induction | Γ₀; Γ_{ε₀} | C, and an asymmetric interpretation and a boundedness lemma for coded infinite derivations (the order is a set variable, not a fixed notation) | 2 to 3 |
| **F.** Σ¹₁ choice with full induction | φ(0,ε₀,0) | asymmetric interpretation into C | C and about 0.5 |
| **G.** ID₁ | Bachmann–Howard | **not reachable**: this ordinal is above τ. The same holds for Π¹₂ bar induction with restricted induction (small Veblen number) | – |

Sources in the project: ACA₀⁺ and X ↦ ε_X, N:names-order-type (Buriola–Weiermann, arXiv:2511.11196v2, Theorems 5.1, 5.2, 5.9, there credited to Afshari–Rathjen and Marcone–Montalbán); ATR₀ and X ↦ φ(X,0), N:named-strength (Hirst's survey, Theorem 37); ordinals of ACA₀ and ATR₀, `tracks/A-reflection-algebra/notes/A-R992.md` (from Rathjen–Sieg). φ(1,ε₀) for U2 is the bound of our own proof. The other ordinals are from memory.

**Finite or infinite derivations.** In all rows the derivations of the system are finite, and the infinite ones are coded as in N:gentzen-sets: a node is a number, and its sequent, rule, notation and children are computed. The well-foundedness of the notations is used once, at the end, for a descending sequence.

**Why no shortcut through models.** The theorems on ω-models need "for every well-order X, … is a well-order". `ndSent` is the well-foundedness of one fixed order and does not give that.

## 2. Recommendation: A

A has the best ratio. It is the only row that needs no new cut elimination, and it uses the whole of `phiSent`, where B uses only φ(2,ε₀). In the literature the arithmetical theorems of B, C, D, E and F are obtained from PA with transfinite induction along initial segments below the ordinal of the system. So A would cover their arithmetical part, but **by quotation only** (from memory); in Lean A says nothing about them.

What A would say: RCA₀ proves that `phiSent` (so also `ndSent`, `gfSent`) implies: no contradiction is derivable in second-order arithmetic with comprehension for formulas without set quantifiers, induction for all formulas, and transfinite induction for all formulas along every proper initial segment of the notations below φ(1,0,0,0).

After A the next is B, then C. A and B share no work except the sum on all notations.

The segment must be **fixed in the rule** (a closed notation N, the same for the whole derivation). Induction along the whole order is not covered, and cannot be by this method: the notation of the derivation would be above all notations.

## 3. The reduction for A, on paper [hand]

*Language.* One more function symbol χ (label 19): χ(s,t) = 1 if s, t are notations and s ≺ t, else 0. "s ≺ t" is χ(s,t) = S0. The literals stay equations, so truth of closed literals does not change. The axioms of the usual system for χ are the recursion clauses of the comparison `cV`, true for all numbers; as axioms they enter like those for + and ·.

*Rule.* From Γ, ¬∀y(y≺a → A(y)), A(a), with a neither in Γ nor in A, infer Γ, ¬(t≺N), A(t). N is a closed notation.

*Trees.* Let δ be the notation of the premise d. For a notation n let

- J(n), end sequent Γ, A(n), notation f(n) = ω^(δ # ω^(n+1) # 1 + 1): a repetition whose premise is the cut with ∀y(y≺n → A(y)) of W(n) and of d with a := n;
- W(n), end sequent Γ, ∀y(y≺n → A(y)), notation g(n) = ω^(δ # ω^(n+1) + 1): the ∀-rule. At m: if m ≺ n is false, a true literal; otherwise J(m).

The rule itself becomes, for the value n of t: a true literal if not n ≺ N; else a repetition to J(n). It gets the notation f(N).

*The comparisons:* g(n) # δ ≺ f(n), for the cut; f(m) + 1 ≺ g(n) for m ≺ n, for W; f(n) ≺ f(N) for n ≺ N. All three are in Lean (Section 4). The height of quantifiers over sets of the rule is the larger one of d's and that of ∀y(y≺N → A(y)); that is finite, so nothing after this changes: the cuts are eliminated as in N:gentzen-sets.

*Where that proof uses first argument 0:* in the sums and powers only (`Z1` in `RoadWeakBaseGtsSum`), and once at the end.
