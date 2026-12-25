# From the covering to the notations of M_ℓ, in Lean

24 December 2026 · Claude (Opus 5.6), subagent · claim `cover-lower` · component 8, free target 7, not a blocked row. The proof followed is `../cover-order/PROOF.md`, sections 5 and 6 (the lower side).

**Result: RCA₀ ⊢ covcSent ⟹ mlSent** (`Uni.covc_ml`), "if each sequence of canonical codes has a good pair under covering, then no sequence in M_ℓ descends". In Lean, without hypotheses; axioms propext, Classical.choice, Quot.sound. `Uni.nt_ml`: the same from `ntSent`.

## Missing

- The converse mlSent ⟹ covcSent (the upper side, PROOF.md sections 2 to 4) is not proved here. It is in Lean since 24 December, 22:17: `Uni.ml_covc`, and `Uni.covc_iff_ml` for the equivalence (N:cover-upper).
- That M_ℓ has the order type φ(1,1,φ(ω,0)+1,0) on ℕ is not proved.
- No kernel replay (leanchecker) of the five modules `RoadWeakBaseCovLowWord`, `…Src`, `…Lab`, `…Exp`, `…Map` was run, by order of the main thread (memory).

## Done

| Step of PROOF.md | Lean |
|---|---|
| (b) the word of an exponent and its tree, for all exponents given as binary trees | `RoadWeakBaseCovLowWord`: `rdg_lab`, `rdg_top` |
| (c) the source of κ_b(x), its tree, canonicity, Lemma 9 | `RoadWeakBaseCovLowSrc`: `ts_kap`, `Jk_can`, `Zk_refl`; **with labels compared as in the paper: `Zk_refk`, `covc_good_fkk` in `…Map`** |
| Lemma 8: terms over o, p, v_m to exponents | `RoadWeakBaseCovLowLab`: `ta`, `gl_ta`, `ta_refl` |
| The expressions of M_ℓ below ℓ are the seed and ⟨0;0,N;s⟩ with N for a number (used in section 5 without proof) | `RoadWeakBaseCovLowExp`: `nq_of`, `el_ne` |
| Lemma 7, and the labels ω^(a(q)+1) | `RoadWeakBaseCovLowExp`: `rl_all`, `Re_refl`, `lab_refl` |
| The map I and Lemma 10 | `RoadWeakBaseCovLowMap`: `Qk`, `rq_step`, `Qk_refl` |
| The end, over RCA₀ | `ml_of_covc`, `Uni.covc_ml` (the end for any reflecting map: `Cml.ml_of_good`, see below) |

All five modules are built officially (exit 0, the last one with 5961 jobs, 20:29 CST).

No step of the paper proof failed or had to be changed.

**One Lean statement was too weak.** `Zk_refl` ends in `Exm`, where the two places of each b₀ may be exchanged, also inside a label. The labels reflect the order only for `Emb`. PROOF.md is right here: it allows the exchange in h only. `…Map` therefore defines `Exk` (exchange in h, labels by `Emb`) and repeats the proof of Lemma 9 for it by script; `Zk_refl` and `covc_good_fk` are not used in the end.

## Choices in the modules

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
| `Uni.covc_ml_of` | RCA₀ derives `covcSent ⟹ mlSent`, **if** such D, E, I exist in every model of RCA₀ in which `covcSent` holds. This hypothesis is Lemma 10 with (a) to (c); it is proved in `RoadWeakBaseCovLowMap`, which uses `ml_of_good` directly |

## Choices for the labels and the map

- Terms over o, p, v_m (`Tt`): o = c, p(x,y) = `hh x y`, v_m(x) = `kk x c` with a comb c (`Cb`) for m. `tow c` is the tower with tail c. `srt` puts the larger exponent first.
- `Nsh`, `Ksh`: two shapes that each value of `ta` contains and that go into no tower, no comb and no atom (`no_tow`, `no_tb`). This replaces steps (i) and (iv) of Lemma 8.
- Numbers N have the comb `cm N`; its length is right depth 3 or more, and `tw` (depth 2) is kept for the pairs in sums.

**Mishap, 24 December, about 20:16 to 20:19 CST.** A helper script of this lane (scratchpad, `exp1.sh`) called itself without end; 46,988 bash processes were counted, and the machine ran out of memory at 20:18. Stopped by its task id. Builds, replays or other programs that failed in these minutes may have been hit by it and should be repeated.
