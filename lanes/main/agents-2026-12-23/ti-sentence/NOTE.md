# ti-sentence: "S + TI derives no contradiction" as a sentence, and its usual form

S + TI is second-order arithmetic with comprehension for formulas without quantifiers over sets, induction for all formulas, and transfinite induction for all formulas along each fixed notation below φ(1,0,0,0).

## Missing

- **That each true instance m ≺ n is derivable in S + TI is only [hand]** (Section 1). In Lean: the clauses fix the order in every model of RCA₀ (`ax_unique`).
- **No implication from `ftmSent` and `flmArSent`.** Their slowing down is made for φ_0 and φ_1; here all of φ below φ(1,0,0,0) occurs. It does not come for nothing, so it was not tried.
- The usual system has a constant for each number, with the axioms c_{n+1} = S c_n. That this adds nothing to the language with 0 and S alone, where N is written S…S0, is [hand].
- The function symbol χ for the order and its 48 clauses are axioms of the usual system. That arithmetic can define χ and prove the clauses is not shown.
- **No ω-jump**: S + TI does not say that X^(ω) exists (Section 5, on paper only).
- Nothing here says how strong S + TI is, or that a statement is independent of it. For Gödel's theorem on S + TI see `godel-ti` (another agent).
- No second reader yet.

## 1. The clauses for ≺ [Lean]

χ(x,y) is 1 if x and y are notations and x ≺ y, else 0. tv a b c r is the code of φ(a,b,c) + r. **`cla`** (`RoadWeakBaseRamCla`) has 48 clauses, each a sequent of equations and inequations with variables:

- congruence of χ; χ has the values 0 and 1;
- ≺ is irreflexive, transitive, and total on {x : 0 ≺ x}; x ≺ y implies 0 ≺ y, and x = 0 or 0 ≺ x. So "x is a notation" is "x = 0 or 0 ≺ x";
- which φ(a,b,c) + r are notations, in both directions, said by comparisons of smaller notations (`RoadWeakBaseRamOrd`);
- the comparison: three clauses for φ(a,b,c) ≺ φ(a',b',c'), two for sums;
- all other numbers (those that are no code φ(a,b,c) + r) are not notations.

The list **`VK K`** is these clauses and "the constant n+1 is S of the constant n" for n < K. **`val_VK`**: all are valid. **`ax_unique`**, `sat_unique`: a function of the model that satisfies the clauses is χ.

*Why this is enough for the rule along N.* The rule gives ¬ t ≺ N, A(t). To get A(t) for a notation t below N one cuts with t ≺ N, so t ≺ N must be derivable. [hand] It is, by induction on m + n: the proof of `ax_unique` decides m ≺ n from finitely many instances of the clauses with constants and from the decided pairs with a smaller sum; each instance comes from its clause by ∀ and cut, and the terms in it are computed with the axioms for S, +, · and the constants below K. With variables the clauses also give the laws of a linear order.

## 2. The sentence [Lean]

**`tiSent`** (`RoadWeakBaseRamSnt`); `tru_tiSent`: in a model of RCA₀ it says that there are no K and d with `Der (VK K) d` and `need d = 0`. RCA₀ derives **`nd_ti_prv : ndSent ⟹ tiSent`**, `phi_ti_prv` (from `phiSent`), `gf_ti_prv` (from `gfSent`).

## 3. The usual form [Lean]

A Hilbert system (`RoadWeakBaseRamHilDrv`): the system of `nd_u2_prv` (`RoadWeakBaseGtsHilDrv`) with three more axioms:

- `hder_cla`: each clause of `cla`, as an implication;
- `hder_cst`: the constant n+1 is S of the constant n;
- **`hder_ti`**: ∀x(∀y(y ≺ x → A(y)) → A(x)) → ∀x(x ≺ N → A(x)), for each formula A, also with quantifiers over sets, and each notation N.

`hder_dv`: its derivations go into S + TI. **`utSent`** (`RoadWeakBaseRamHilSen`): it derives no contradiction. RCA₀ derives **`nd_ut_prv : ndSent ⟹ utSent`**, `phi_ut_prv`, `gf_ut_prv`, `ti_ut_prv`. `utSent_nat`: `utSent` and `tiSent` are true on ℕ.
Control: `ti1_prv`: transfinite induction up to φ(1,0,0) for ∃Y x ∈ Y is an axiom; `comp_prv`, `comp_not` as for U2.

## 4. For an outside reader

The system is ACA₀ with the full induction scheme and, for each notation N in the ternary Veblen normal form, the scheme of transfinite induction up to N for all formulas of second-order arithmetic. [from memory] ACA₀ with full induction is called ACA, and such systems are written ACA + TI(<α), here with α = φ(1,0,0,0), also called the Ackermann ordinal; systems of this kind serve as the reference systems to which stronger theories of sets are reduced, with α the ordinal of the stronger theory. No source was opened for this system, so no source is quoted.
It does not contain the ω-jump: the arithmetical sets with the numbers are a model of it [hand], and there 0^(ω) is missing. So it does not contain ACA₀⁺, nor ATR₀. (ACA₀⁺ is equivalent over RCA₀ to "ε_X is a well-order for each well-order X", Buriola–Weiermann, arXiv:2511.11196v2, Theorem 5.2, as quoted in N:names-order-type.) Longer induction does not give more sets: it says more about the sets that there are.

## 5. The ω-jump, on paper [hand, a plan, nothing checked in Lean]

*Set terms.* For a set term X a new one J(X) = {⟨n,x⟩ : x ∈ X^(n)}. Two rules at closed terms: ⟨0,x⟩ ∈ J(X) from x ∈ X; ⟨n+1,x⟩ ∈ J(X) from ∃w θ(w, x, {y : ⟨n,y⟩ ∈ J(X)}), θ with bounded quantifiers; and the dual rules for ∉.

*Ranks.* Let λ be the least multiple of ω that is not below the rank of y ∈ X. The rank of ⟨n,x⟩ ∈ J(X) is λ + c·n + 1 with a fixed c, that of t ∈ J(X) with a bound variable in t is λ + ω. All ranks are below ω². **A rank may fall when a number is put in.** Now the rank stays the same (`fr_rep`); all that uses this has to be done with ≤.

*Cut elimination.* Quantifiers over sets are removed first, as now. Then a cut can have any rank ω·k + n, and k is not bounded for the whole tree, because it depends on the set terms that were put in. Three operators:
- R, as now: from cuts of rank ≤ ρ to cuts of rank < ρ, notation ω^o;
- E_k: from cuts of rank < ω·(k+1) to cuts of rank < ω·k, notation φ(0,1,o). The present operator is E_0; the proof is the same;
- **new, F: from cuts of any rank to none, notation φ(0,2,o).** If the last rule is a cut of rank ω·k + n with premises T₀, T₁, then F(T) is E_0 … E_k of the cut of F(T₀) and F(T₁). In it only the last cut is left, and φ(0,1,·) k+1 times over φ(0,2,o₀) # φ(0,2,o₁) stays below φ(0,2,o), because φ(0,2,o) is closed under # and φ(0,1,·).

k is a number of the model, so "E k+1 times" must be one kind of tree node with a counter. The bound for the whole system is then φ(0,2,ε₀), or below φ(1,0,0,0) with TI along the notations; so `phiSent` suffices. Work: 0.6 to 1 times that of `gentzen-sets`.

## 6. For Gödel's second theorem

- **`der_emb`** (`RoadWeakBaseRamEmb`) [Lean]: a derivation of S is, as the same number, a derivation of S + TI with the same end sequent, for every list V. `dv_emb`: S + TI derives what S derives.
- A notation N stands in the rule as the constant `cst N`, one leaf with the number N, and the rule asks for `Vn N`.

## Modules

`RoadWeakBaseRam` + `Ord`, `Ax`, `Cla`, `Snt`, `Dv`, `HilFm`, `HilDrv`, `HilSen`, `Emb`. Official builds `build-1.log` to `build-3.log`, exit 0; kernel replay of all nine, exit 0; axioms only propext, Classical.choice, Quot.sound. `Dv`, `HilFm`, `HilDrv`, `HilSen` were made by script from the modules for U2 (`scratch/mk*.py`).
