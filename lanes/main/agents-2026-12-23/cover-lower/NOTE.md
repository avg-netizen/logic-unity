# From the covering to the notations of M_ℓ, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `cover-lower` · component 8, free target 7, not a blocked row. The proof followed is `../cover-order/PROOF.md`, sections 5 and 6 (the lower side).

Goal: RCA₀ ⊢ covcSent ⟹ no sequence in M_ℓ descends.

## Missing

- (a) Lemmas 7 and 8: the labels for the expressions below ℓ.
- (d) The system M_ℓ, the map I with the case of stage 2, Lemma 10, and the sentence over RCA₀.

## Done

| Step of PROOF.md | Lean | State |
|---|---|---|
| (b) the word of an exponent and its tree, **for all exponents given as binary trees** | `RoadWeakBaseCovLowWord`: `rdg_lab`, `rdg_top` | checked directly; official build waits in the queue |
| (c) the source of κ_b(x), its tree, canonicity, **Lemma 9** | `RoadWeakBaseCovLowSrc`: `ts_kap`, `Jk_can`, `Zk_refl` | the same |
| the end of section 6 for terms: covering ⟹ a good pair for terms over c, g, h, f and all κ_b | `covc_good_fk` | the same |

Nothing in the paper proof had to be changed for (b) and (c).

## Choices to know when going on

- A label is the tree of ω^(P+ω^b) itself: `L0` = a₁, `Kl P b` = b₁(P, a₁, a₀) if b = 0, else b₁(b₀(P, `tb` b, a₀), b, a₀). So the order E of the paper is `Emb` on labels, and no translation is needed.
- `ww b` is a word defined by recursion on the label; its reading needs no condition. Only `Gl b` (value in normal form, `pwW` of the value = `ww b`) needs the order of the terms.
- The term κ_b(x) is `kk b x` = b₁(b, x, c), with the label in the first place. In `Fk` the labels satisfy `Fb`: `Gl`, and tail `tw` (right depth 2).

## The system M_ℓ (point (d), first half; by another session of Claude Opus 5.6)

Definition as in PROOF.md, section 1, and as `inMl` in `../cover-order/scratch/upper.py`: at stage 2 the expression q is itself in M_ℓ. Modules `RoadWeakBaseCovLowSysDef`, `…SysSen`, `…SysEnd`; commits fe55fdf, 699a898 and the one of this section. Namespace `Cml`, the sentences in `Uni`. Axioms: propext, Classical.choice, Quot.sound.

| Name | Statement |
|---|---|
| `ell`, `Om`, `ell_eq` | ℓ = `mv 0 0 Om 0` |
| `Ml u`, `Mls s`; `ml_iff`, `mls_iff`, `ml_mv`, `mls_go`, `sig_ml`, `sig_mls` | the system and its clauses, like `Swo.Mo`, `Ms`; stage 2: `t1 u = 0 ∧ cE (t2 u) ell ≠ .gt` (`Shl`) |
| `ml_om`, `ml_ell` | Ω and ℓ are in M_ℓ |
| `cE_lin` | the comparator is a linear preorder on all expressions, so on M_ℓ. Different expressions can be ≡; there is no unique normal form |
| `mo_ml : Mo u → Ml u` | M is a part of M_ℓ |
| `mo_top : Mo u → q ≠ 0 → cE u (mv (1+1) 0 q s) = .lt` | M is below each ⟨2;0,q;s⟩ with q ≠ 0 |
| `mo_initial : Mo u → Ml v → cE v u ≠ .gt → Mo v` | M is an initial part of M_ℓ |
| `Uni.mlSent`, `Uni.tru_mlSent` | "no sequence in M_ℓ descends", and what it says in a model of RCA₀ |
| `Uni.ml_mo_prv`, `Uni.ml_nd_prv` | RCA₀ derives `mlSent ⟹ moSent` and `mlSent ⟹ ndSent` |
| `Std.mlSent_nat` | `mlSent` is true on ℕ, by the ordinal values of expressions with sorted sums (`Std.ml_expr`, `cmpExpr_spec`) |
| `ml_of_good` | a function I of the model on M_ℓ with values in D, E on D with E (I u) (I v) → `cE u v ≠ .gt`, and `GoodPairs D E`: then no sequence in M_ℓ descends |
| `Uni.covc_ml_of` | RCA₀ derives `covcSent ⟹ mlSent`, **if** such D, E, I exist in every model of RCA₀ in which `covcSent` holds. This hypothesis is Lemma 10 with (a) to (c); it is not proved here |

**Mishap, 24 December, about 20:16 to 20:19 CST.** A helper script of this lane (scratchpad, `exp1.sh`) called itself without end; 46,988 bash processes were counted, and the machine ran out of memory at 20:18. Stopped by its task id. Builds, replays or other programs that failed in these minutes may have been hit by it and should be repeated.
