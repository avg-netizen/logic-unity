# The iterates of (L_δ[V], ∈, V) are its iterated ultrapowers, step by step

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-1500-claude-opus56-successor-step`. It continues `../inner-measure-2/NOTE.md`. New files only; no module of another lane and not ROADMAP.md was changed.

**Status.** δ is ample, κ < δ, V is a normal measure on κ for the sets and functions in L_δ[V]. M_I is the iterate along a linear order I, defined at once by functions of finitely many coordinates. Proved: M_{I+1} is the ultrapower of M_I by its own predicate, with the ultrapower map; M_I is the direct limit at limits; M_0 is (L_δ[V], ∈, V). These conditions determine the iteration along a well-order up to isomorphism. So the theorems of the last note are theorems about *the* iterated ultrapower of length θ.

Modules, all with the prefix `RoadCrossRootMainCoitStep`: `Fm`, `Def`, `Los`, `Sec`, `Ult`, `Succ`, `Iter`. Builds: `scratch/build-summary.log` (last build 3719 jobs, exit 0). Audit: `scratch/ax.py` makes the list; 142 declarations, at most `propext`, `Classical.choice`, `Quot.sound`. Kernel replay: `scratch/replay.log`.

## 1. Wrong, empty or missing, first

- **The target in the last note was too weak** (audit 27). An isomorphism at each successor step alone does not give the iteration, since the isomorphisms must fit together at limits. The definition `IsIter` contains the maps, and `iter_unique` gives isomorphisms that commute with all maps.
- **Łoś's theorem is proved for bounded formulas only** (`los`), in the language with ∈, = and the predicate. For Σ₁-formulas the maps M_I → M_J are elementary (`map_sigma`). Nothing is claimed for all formulas, and not whether the maps are Σ₂-elementary.
- **Two points have similar names.** In M_{I+1} there is the image of κ, and there is the point κ_l of the last coordinate l. The first is the domain of functions for the next step. The second is the class of the identity. Its elements are the images of the elements below the image of κ in M_I (`seed_elements`), so it is "κ_I" seen in M_{I+1}.
- **`IsUlt` does not say that the predicate is a measure inside M.** It is a definition for any structure (M, E, P). For the iterates the conditions hold because of `siter_succ`.
- **Uniqueness is for well-orders only.** The existence part holds for every linear order, but there `IsIter` does not determine the structures.
- **No new example.** Well-foundedness is a hypothesis, except for a normal measure on all subsets of κ (`iterated_ofZ`).

## 2. "A function in M" [Lean, `Fm`]

M need not be well-founded, so it need not be a set of sets. All is said inside the structure (M, E, P). `Str.Pr p x y`: p is the ordered pair {{x}, {x, y}}. `Str.Vl f x y`: some E-element of f is the pair of x and y. `Str.Fn f K`: f has exactly one value at each E-element of K, and each E-element of f is a pair of an E-element of K and a value. In the universe of sets these have the usual meaning (`prZ`, `vlZ`, `fnZ`).

`Fm n`: bounded formulas with n free variables, where each quantifier runs over the E-elements of a variable. `Fn` is one (`bd_fn`). They are absolute and definable over each level (`Fm.dl`).

## 3. Łoś's theorem and the maps [Lean, `Def`, `Los`]

- `sfun_def`: a function κⁿ → L_δ[V] that is defined by a bounded formula from functions in L_δ[V], with values in one level below δ, is in L_δ[V].
- `sfun_skolem`: definable choice, by the least name.
- **`los`.** For I any linear order: a bounded formula holds in M_I of the classes of F₁, …, Fₙ iff it holds of F₁(s), …, Fₙ(s) for almost all s.
- **`SIter.map`.** A strictly increasing σ : I → J gives a map M_I → M_J, F ↦ (s ↦ F(s ∘ σ)). It keeps bounded formulas in both directions (`map_sat`), so membership, equality, inclusion and the predicate (`map_mem`, `map_inj`, `map_sub`, `map_big`). It is functorial (`map_id`, `map_comp`), it carries the point κ_i to κ_{σ(i)} (`map_pt`) and constants to constants (`map_cst`). The points increase and are elements of the image of κ (`pt_lt`, `pt_kap`).

## 4. The successor step [Lean, `Sec`, `Succ`]

J is I with a last element l added, by σ : I → J.

**`last_large`.** φ is a bounded formula, p₁, …, pₙ ∈ M_I. Then φ holds in M_J of the images of the p_i and of κ_l iff M_I has an element {x ∈ κ_I : φ(p₁, …, pₙ, x)} with the predicate. *Proof:* the last coordinate is the innermost one in the product, so the left side says that for almost all s the section {x < κ : φ(…, x)} is large. The section is a function of s in L_δ[V] (`sfun_sep`), so its class is an element of M_I. By `los` it is the set wanted.

**`siter_succ`.** M_J is the ultrapower of M_I by its predicate, in the sense of `Str.IsUlt`:

- the functions are the f ∈ M_I with `Fn f κ_I`, where κ_I is the image of κ in M_I; `ev f` is the class of f, and each element of M_J is a class;
- `ev f = ev g`, `ev f E ev g`, `P(ev f)` hold iff the element {x ∈ κ_I : f(x) = g(x)}, or {x : f(x) E g(x)}, or {x : P(f(x))} of M_I exists and has the predicate;
- the map M_I → M_J is a ↦ class of the constant function a, and κ_l is the class of the identity.

Moreover `ev f` is the value of the image of f at κ_l, inside M_J. *Proof:* this value is the definition of `ev f`. The conditions are then `last_large` for three formulas. Each element of M_J is a value: its name is a function f(t, x) of coordinates in I and of the last one (`split_last`), and t ↦ graph of f(t, ·) is in L_δ[V] (`sfun_graph`). I is any linear order, and no well-foundedness is used.

**`seed_elements`.** The elements of κ_l are the images of the elements of κ_I. In these modules this is the only proof that uses the regressive functions, that is, normality itself.

## 5. Iterated ultrapowers [Lean, `Ult`, `Iter`]

**Definition (`IsIter`).** W is a linear order. Structures S_a (a ∈ W), maps S_a → S_b for a ≤ b that compose, maps S₀ → S_a that commute with them, and points. If a is least, S₀ → S_a is an isomorphism. If b comes next after a, S_b is the ultrapower of S_a by its predicate, with the image of K₀ as domain, with S_a → S_b as ultrapower map and the point as the class of the identity. If b is neither, S_b is the direct limit: each element comes from some S_a with a < b, and equality, membership and the predicate hold in S_b iff they hold at some stage d < b. `IterOf K₀ W N`: N is the last structure of such a family along W with a last element added, so the limit step also counts for the length itself.

**`iter_unique`.** For a well-order W two such families have isomorphisms S_a ≅ S'_a for all a that commute with all maps and carry points to points. No condition on S₀.

**`siter_isIter`, `siter_iterOf`, `iterOf_iff`.** The iterates along the initial parts of W, with the maps given by the inclusions, are such a family for (L_δ[V], ∈, V) and κ. M_I is the iterated ultrapower of length I, for each linear order I. For a well-order, N is an iterated ultrapower of length I iff N ≅ M_I.

**`iterated_ultrapower`.** δ is ample, V is a normal measure on κ < δ for the sets and functions in L_δ[V], θ is regular and uncountable, |δ| < θ, and N is a well-founded iterated ultrapower of (L_δ[V], ∈, V) of length θ. Then N ≅ (L_E[C_θ], ∈, C_θ) for some ample E > θ with E ≥ δ. C_θ is the family of the subsets of θ that contain a club.

**`iterated_compare`.** Two such structures (δ, κ, V), (δ', κ', V'), one θ > |δ|, |δ'| as above, N and N' well-founded iterated ultrapowers of length θ: one of N, N' is isomorphic to a part of the other that is closed under elements, with membership and the predicate.

**`map_sigma`.** For bounded φ the maps M_I → M_J keep the truth of ∃y φ(y, x) in both directions, since each element of M_J is an element of the image of an element of L_δ[V] (`cst_cofinal`).

*From audit 27, with thanks:* the proofs of `increasing`, `sfun_const₀`, `cst_bijective` (its `start`), `iterate_small`, `iterate_delta`. The last two have |δ| < θ in place of the number of functions κⁿ → κ, and add θ < E.

## 6. Sources

Nothing new was read for this note. The definition of the ultrapower and of the iteration was compared from memory with the usual one, and with the excerpts named in `../inner-measure-2/NOTE.md`, section 6. Not read: Gaifman, Kunen, Dodd and Jensen, Kanamori, Jech.

## 7. Not checked

- Łoś's theorem beyond bounded formulas, and elementarity of the maps beyond Σ₁.
- Whether the iterates M_α for α < θ are again levels L_{δ'}[V'] with a normal measure. Their well-foundedness follows from that of M_θ by the maps [hand].
