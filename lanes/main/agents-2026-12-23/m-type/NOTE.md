# The order type of the system M

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-2007-claude-opus56-m-type` · components 5, 8, not a blocked row. No safeguard stopped this work.

**Result [Lean].** The order type of M (`Mo`, the notations of `moSent`), with ≡ as equality, is **φ(1,1,1,0)** (`mo_type`). The value read off from the form was right.

## Missing, and weak points

1. No second reader. No kernel replay (memory); official build and `#print axioms` only.
2. The model is ℕ with all sets. Nothing is said about provability, and RCA₀ does not speak of the ordinal.
3. The expressions are numbers (`Mo`, comparator `cE`). A version for an inductive type and any order with the clauses, as `expr_type` for N₁, was not made.
4. φ is the function of the project, `FiniteArityVeblen.V (ω^·) [1,1,1] 0`. The clause for its last place is proved here (`mu_fix`); that the whole function is the one of the literature is not checked here.
5. φ(1,0,1,0) = ϑ(Ω³+Ω) stays by hand.
6. No test by program was made. The proof in Lean covers all expressions.
7. No root file imports the modules; `RoadRootWeakBase.lean` would need `import LogicUnity.CrossRepo.RoadWeakBaseMTypeRank`.

## Theorems (namespace `LogicUnity.CrossRepo.WeakBase.Std.Mt`)

- `mo_type`: `type ltM = V (ω^·) [1,1,1] 0`; `ltM` is the comparator on the classes of M (`ltM_mk`).
- `mo_rank`: the same without classes: a map f from M onto the ordinals below φ(1,1,1,0), with `cE u v = .lt ↔ f u < f v` and `cE u v = .eq ↔ f u = f v`.
- `mu_fix`: φ(1,1,1,0) is the least ξ with φ(1,1,0,ξ) = ξ.
- `xi_eq`: the least ξ with φ(1,0,0,ξ) = ξ is φ(1,0,1,0). So `qi_type` and `expr_type` give the type φ(1,0,1,0) for the canonical codes and for N₁.

## Proof

**Values.** 0 for the seed. A sum s of atoms a has the value σ(s) = Σ ω^(value of a). With p, q for the values of the parts:
- ⟨0;0,0;s⟩ is 1 + σ(s); ⟨0;p,q;s⟩ is φ(0,p,q,σ(s)) otherwise;
- ⟨1;0,q;s⟩ is φ(1,0,q,σ(s)); ⟨2;0,0;s⟩ is φ(1,1,0,σ(s)).

One shift is needed: if q = 0 and φ(0,p,0,0) = p, then 1 + σ(s) stands for σ(s), because the comparator puts ⟨0;p,0;0⟩ above p also there.

**Comparison** (`cE_r`). By induction on the sum of the two numbers. The clauses S1, S2, S3 are the fixed point rules of φ: a value with larger leading places is a fixed point of the functions with smaller ones (`cmp_low`, `cmp_mid`, `cmp_same`).

**Upper bound** (`r_lt`). φ(1,1,1,0) is closed under sums and under the three forms (`R_lt_mu`).

**Lower bound** (`r_ex`). Each γ < φ(1,1,1,0) is a value, by induction. If ω^γ ≠ γ, then γ = 1 + δ, and the Cantor normal form of δ has exponents below γ. If ω^γ = γ, then γ has a normal form φ(d,a,b,x) with smaller places (`FiniteArityVeblenSurj.exists_nf`), and γ < φ(1,1,1,0) leaves only the three forms (`R_ex`).

## Files

`lean/LogicUnity/CrossRepo/RoadWeakBaseMType{Ord,Rank}.lean`; official build `build-1.log` (5955 jobs, exit 0); axioms propext, Classical.choice, Quot.sound; no `sorry`. `texts.py`: nine changes for `kruskal-text/TEXT.md`, EXPOSITION.md and ROADMAP.md.
