# The strength of the finite form of covering for recognized tapes

24 December 2026, Claude Opus 5.6 (subagent), claim `finite-tapes-strength`. Not a blocked row. No safeguard stopped this work.

**Question.** RCA₀ derives `flmArSent ⟹ smlSent` (`flm_sml_prv`). Does it derive the converse?

**Answer: no.** ACA₀ with induction for all formulas does not derive `smlSent ⟹ flmArSent`, and Peano arithmetic does not either (`sml_flm`, `sml_flm_pa`) [Lean]. The right system for `flmArSent` is M_Γ, as for the infinite form `ntSent`. Its finite form `smgSent` follows from `flmArSent` over RCA₀ (`flm_smg_prv`) [Lean]. The converse `smgSent ⟹ flmArSent` is by hand; in Lean it is reduced to one hypothesis on the sizes of the names W/t.

- `flmArSent`: for every k there is n such that among any n recognized tapes, the i-th with at most k + i rows, an earlier one is covered by a later one.
- `smlSent`, `smgSent`: for every k there is n such that no sequence of n members of M_ℓ (of M_Γ) descends in which the i-th has at most k + i symbols.

## What is missing

1. **`smgSent ⟹ flmArSent` is not in Lean.** `smg_flm_of_sys` derives `flmArSent ⟺ smgSent` from this hypothesis: every model of RCA₀ has a system of names (`Gup.UpSys`, target `gamma-upper`) with a size bound (`SzSys`). The size bound is by hand, section "Sizes of the names", and must be proved for the names that `gamma-upper` builds. That work waits for `gamma-upper`.
2. **A finite form for the canonical codes** (the infinite form is `covcSent`, equivalent to `mlSent`) was not looked at. Whether it is equivalent to `smlSent` is open; the sizes of the names in `RoadWeakBaseCovUp*` would have to be bounded.
3. Bounds smaller than k + i for the rows are not covered.
4. No second reader. No kernel replay.

## What is proved

| Statement | Theorem | Grade |
|---|---|---|
| RCA₀ derives `flmArSent ⟹ smgSent` | `flm_smg_prv` | Lean |
| RCA₀ derives `smgSent ⟹ smlSent` | `smg_sml_prv` | Lean |
| RCA₀ derives: `smgSent` implies that S with transfinite induction along M_ℓ, for all formulas, derives no contradiction | `smg_tc_prv` | Lean |
| ACA₀ derives `mlSent ⟹ smlSent` and `mgSent ⟹ smgSent` | `ml_sml_aca`, `mg_smg_aca` | Lean |
| `TMl` (ACA₀, induction and transfinite induction along M_ℓ for all formulas) derives `smlSent`, and neither `smgSent` nor `flmArSent` | `tml_sml`, `tml_smg`, `tml_flm` | Lean |
| **ACA₀ with induction for all formulas derives neither `smlSent ⟹ smgSent` nor `smlSent ⟹ flmArSent`** | `sml_smg`, `sml_flm` | Lean |
| The same for the bound 2^(k^(i+1)) in place of k + i for the tapes | `sml_ffm` | Lean |
| Nor does it derive `flmArSent` from the infinite forms `mlSent` or `covcSent` | `sml_flm_inf` | Lean |
| Peano arithmetic derives `flmArSent ⟹ smgSent ⟹ smlSent`, and neither converse from `smlSent` | `sml_flm_pa` | Lean |
| `smgSent` is true on ℕ | `smgSent_nat` | Lean |
| `smgSent` gives the same with the bound 2^(k^((i+1)²)) for the symbols, in every model of RCA₀ | `Ftg.Tib.wide` | Lean |
| The term of a recognized tape U has at most 2^(4·rows of U) nodes, in every model of RCA₀ | `wt_rcg` | Lean |
| `flmArSent ⟺ smgSent` over RCA₀, **if** there are names with the size bound | `smg_flm_of_sys` | Lean, with hypothesis |
| There are such names | | by hand; program |

"Does not derive" means: no derivation in the calculus `Drv` from finitely many of the axioms. The unprovability is a theorem of Lean, not shown to be derivable in a weak system.

**Another bound in one of the two sentences does not help.** A faster bound for the tapes gives a stronger sentence (`sml_ffm` for one of them). A faster bound for the members of M_ℓ does not help as long as ACA₀ derives that form from `mlSent`, because `mlSent` itself does not give `flmArSent` (`sml_flm_inf`).

## The proof

1. *From tapes to M_Γ.* `Ntg.Qg` maps M_Γ into the terms of `ntSent` and reflects the embedding (`Ntg.Qg_refl`). `Qg u` has at most 1024·2^(400·qs u) nodes (`wt_Qg`), qs u the number of symbols of u, so its tape has at most 2^(k'^(i+1)) rows if qs u ≤ k + i (`rows_Qg`). `pad_slow` turns a sequence with this bound into one with k + i rows.
2. *From `smgSent` to consistency.* The calculus of `finite-tapes-h` with heights in M_Γ in place of M_ℓ. A number n + 1 stands for the member n of M_ℓ, 0 for a point above all of M_ℓ with the height κ = ⟨2; 0, G([ℓ,0]); []⟩. A derivation of the empty sequent would give a descent in M_Γ with at most 2^(k^(i+1)) symbols.
3. *Gödel's second theorem for `TMl`* is `Gts.SepKG.tml_con` (`nt-order`). With 1 and 2: `TMl` does not derive `flmArSent`. `TMl` derives `mlSent`, so with König's lemma `smlSent`; the members of M_Γ with at most m symbols are bounded (`cap_qs`).

## The converse, by hand: `smgSent ⟹ flmArSent` over RCA₀

Let t_i be the term of the i-th tape, |t_i| ≤ 2^(4(k+i)) (`wt_rcg`). If no tape is covered by a later one, no t_i is embedded in a later t_j. Put W_i = W₀/t₀/…/t_i as in `nt-order/PROOF.md`, section 4. The values V(W_i) descend in M_Γ.

**Sizes of the names.** N(W) is the number of nodes of a name, counting for each box k[p;L] also σ(L), the number of constructors in the definition of the label set L. ‖b‖ is the size of the code of a label.
 (a) *Label sets:* σ(X/b) ≤ σ(X)·2^(8‖b‖²). By induction on b. T(A,C)/t uses A, C at most twice and quotients by smaller parts. A product of r factors gives r copies with one factor changed, and r ≤ ‖t‖. Words over X by a word of l letters give at most l² parts.
 (b) *Codes:* the map from X to X/b makes a code at most a constant times larger (4 in the test), since each node of the code is treated once and gets a bounded number of marks. After d quotients the factor is 4^d.
 (c) *Names:* N(W/t) ≤ (4N(W))^|t|·2^(8e²), e the largest code of a label of t. By induction on t: a box that contains t gives at most three copies, with one place changed; a free place becomes W/x with a smaller x, and there are at most 3N(W) free places.
 (d) *Values:* qs V(W) ≤ 40·N(W): each part of a name is counted a bounded number of times.
 With d(W) the number of quotients taken of a label set in W, put lg W = log₂(40·N(W)) + 16^d(W), rounded up. Then qs V(W) ≤ 2^(lg W) and lg(W/t) ≤ C·(lg W + 1)·(|t| + 1)², which is `SzSys`.

**End** [Lean `flm_of_sys`]. The bound gives lg W_i ≤ 2^(M(i+1)²), M linear in k, so V(W_i) has at most 2^(k'^((i+1)²)) symbols. `wide` makes such a descent slow.

The product over i of the |t_j| grows like a factorial already for |t_j| ≤ k + j, so the bound 2^(k'^(i+1)) of the older slowing lemma is not enough for this argument; hence `wide`.

**Program** `scratch/sizes.py` (output `scratch/sizes.log`; the samples vary a little from run to run, since sets of strings are not ordered the same way):

| Checked | Steps | Wrong | Largest ratio seen |
|---|---|---|---|
| (a) σ(X/b) ≤ σ(X)·2^(8‖b‖²) | 792 | 0 | log₂(σ(X/b)/σ(X)) / ‖b‖² = 0.145 |
| (b) codes, factor 4 | the same | 0 | 2.5 |
| (c) names | 600 | 0 | |
| (d) qs V(W) ≤ 40·N(W) | 600 | 0 | 12.95 |
| Control: (c) with the bound 3N(W) | 600 | 286 | |

Terms had fewer than 14 nodes and sequences at most 4 steps. The bounds (a) and (c) are far from sharp there, so the test says little about them.

## Modules

`lean/LogicUnity/CrossRepo/RoadWeakBaseFinGam*.lean`.
- Made by `scratch/mk.py` from `RoadWeakBaseFinTap*` and `RoadWeakBaseSepKSum`: `Sum, Trm, Fml, Drv, Tre, Red, Code, Tree, Dv, Emb, Cod, Desc, Path, Val, Nd, Up` (namespace `Ftg`; end: `Ftg.Tib.sep_con`).
- By hand: `Size` (rows of `Qg u`), `Main` (the sentences and the theorems of the table), `Wide` (`wide`), `Rows` (`wt_rcg`), `Con` (the converse with the hypothesis).

Axioms of all main theorems: propext, Classical.choice, Quot.sound.

## For the pages

`texts.py`: `ROADMAP.md`, `lanes/main/weak-base/EXPOSITION.md`, `day-summary/SUMMARY.md`. Not applied by me.
