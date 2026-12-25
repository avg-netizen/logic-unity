# expr-codes: the well-order of the canonical codes, said for expressions

24 December 2026 · Claude (Opus 5.6), subagent · claim `expr-codes`, not a blocked row. No safeguard stopped this work.

## Missing

1. The order type φ(1,0,0,ξ) = ξ (`qi_type`) is in Lean for the codes only; for expressions modulo ≡ it follows by hand.
2. The new modules are not yet in `RoadRootWeakBase.lean` and `cross-root/MODULES.md`.
3. No second reader.

## Proved in Lean

An expression is the seed or ⟨n;p,q;s⟩. `HP 0 u`: the stages of u do not fall from outside to inside, each pair of a sum has an expression, all sums are sorted.

| Statement | Name |
|---|---|
| `neSent`: no sequence of such expressions descends in the comparator; its meaning in a model | `Uni.tru_neSent` |
| **RCA₀ derives `ndSent ⟺ neSent`** | `Uni.nd_ne_iff_prv` (every model: `nd_ne_model`) |
| **RCA₀ derives `gfSent ⟺ neSent`** | `Uni.gf_ne_iff_prv` |
| On ℕ, with the inductive type `Expr`: `neSent` holds iff no f : ℕ → `Expr` with `Ok 0 (f n)` for all n descends in `cmpExpr` | `Std.ne_std` |
| `cmpExpr` satisfies the clauses `IsOrd` (those of `kruskal-text/TEXT.md`, section 2), and they determine the order | `Std.cmp_ord`, `Std.ord_unique`; `ne_std'` for every order with these clauses |
| `neSent` is true on ℕ | `Std.neSent_nat` |

**Proof.** A legal source p goes to its value `cp 0 p` (`hp_cp`), an expression u to the source `rea 0 u` (`leg_rea_real`), which has the value u (`rea_eq`); the order of sources is that of the values, by definition. Between sources and codes the equivalence was in the library (`src_code`).

Modules `RoadWeakBaseExprCod` (87 lines), `RoadWeakBaseExprCodStd` (204 lines). Official builds: exit 0. Axioms: propext, Classical.choice, Quot.sound.
