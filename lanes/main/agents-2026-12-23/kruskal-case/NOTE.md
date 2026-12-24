# kruskal-case: which case of Kruskal's theorem is the covering of recognized tapes?

## Errors and missing things first

1. No second reader yet for the modules `RoadWeakBaseKtc*`.
2. **Open: the canonical codes.** Everything exact below is about `covSent`, the principle for all recognized tapes. For canonical codes only one direction is known (`nt_cod_prv`, `nt_nd_prv`: from `ntSent`). The sources used in the other direction are legal but not canonical in general, and the canonical source has another tree. So nothing here says that a case of Kruskal's theorem is needed for the well-order of the canonical codes.
3. **Open: whether RCA₀ derives `covSent ⟹ fuSent` or `covSent ⟹ ktSent`.** Proved is only that no function of a model codes all terms into the class N (below) without false embeddings, if the principle holds there. That excludes one way of proof, not the implication.
4. `Rcg U → Ls U` (recognized tapes are proper lists) is not proved here. It is not needed: `cov_iff_nt` and `cov_iff_ls` give the same class of terms without and with `Ls U`. Reason: from terms to tapes only the definition of `Cov` and `srcT_leg` are used; from tapes to terms only the tapes `app stm (RR 0 p)` with p legal, which are lists.
5. PLAN.md names modules `KtcMain`; the files are `KtcTree`, `KtcUp`, `KtcWord`, `KtcLow`, `KtcSen`. The names δ, κ, γ, τ, J, B of the plan are `D`, `K`, `G`, `Tu`, `Jn`, `Bw` in Lean.
6. A name clash was found and removed before this commit: the first version of `KtcSen` (c47dd62) used `oneSent`, `dOne`, `dAll`, which `RoadWeakBaseKrsSent` has too. The sentence is now `cfSent`; a file that imports both modules checks.

## Result

Terms over c (constant), g (one place), h and k (two places), f (three places), with the embedding of KT(Σ). As trees of Σ: c = a₂, g x = b₃(c,c,x), h x y = b₀(x,y,c), k x y = b₁(x,y,c), f x y z = b₂(x,y,z). **N: the terms in which the second place of each k contains neither g nor f.**

**RCA₀ derives: each sequence of recognized tapes has i < j with tape i covered by tape j, iff each sequence in N has i < j with term i embedded in term j** (`cov_nt_prv : Prv RCA (covSent ⟺ ntSent)`; in every model `cov_iff_nt`) [Lean].

Around it, all as derivations in RCA₀ [Lean]:

> ktSent ⟹ fuSent ⟹ covSent ⟺ ntSent ⟹ foSent ⟹ cfSent

| sentence | terms | theorem |
|---|---|---|
| `ktSent` | all trees of Σ (constants 4, symbols with three places 4) | `kt_fu_prv` |
| `fuSent` | all terms over c, g, h, k, f | `fu_cov_prv` |
| `ntSent` | the class N | `cov_nt_prv` |
| `foSent` | over c, g, h, f | `cov_fo_prv` |
| `cfSent` | over c, f | `fo_cf_prv`, `cov_cf_prv` |

Answers to the three steps:

1. **Step 1 holds.** move p q [k] [0] is legal iff p, q, k are legal (`leg_one`), and its tree is b₂ of their trees (`ts_one`). KT for one constant and one symbol with three places follows from the principle (`cov_cf_prv`). The constant is not sent to the seed but to move 0 0 [0] [0]; with the seed there is a false embedding (f(c,c,z) in h(p,q)).
2. **From above** one constant and places 1, 2, 2, 3 are enough (`fu_cov_prv`).
3. **Both sides meet in N**, a class of terms given by a condition on one place, not in a full signature. **The symbol that is not coded is k with a free second place.** If the principle holds in a model, no function of the model maps all terms over c, g, h, k, f (`no_map_fu`), or all trees of Σ (`no_map_tr`), to N so that an embedding of values gives an embedding of arguments; the first as a sentence: `nomap_prv`. Reason (`no_map`): k(c, g(c)) is embedded in no term of N, so its iterates under such a map would have no good pair. The reason for the condition itself is in the sources: the second place of k is an exponent, and exponents are built without b₂ and b₃.

What the sentences say: `tru_ntSent`, `tru_fuSent`, `tru_foSent`, `tru_cfSent`, `tru_mapSent` in every model; `nt_iff`, `fu_iff`, `fo_iff`, `cf_iff`, `lab_iff` the classes; on ℕ `nt_std` with terms, embedding and condition as inductive types (`KTm`, `KTm.Le`, `KTm.Ok`). True in ℕ: `ntSent_nat`. Neighbour refuted in RCA₀: `cfSent` with equality in place of the embedding (`eqtSent_not`).

## Checks

Official build: 5922 jobs, no error. Axioms: propext, Classical.choice, Quot.sound (`scratch/Ax3.log`). `leanchecker` on the five modules: exit 0 (`scratch/kernel.log`). A control with a planted error failed (`scratch/control-bad.txt`). Before the proofs both maps were tested by a program: no false embedding (`scratch/small.log`); reader D repeated this on 400,000 random pairs for each map (message, not a file of this folder).

Not used: order types or strength of these classes from the literature. Nothing is said on consistency strength, independence or novelty.

## Texts proposed (old passages occur once each)

ROADMAP.md, row FINITE PROOF. Old: "whether KT(Σ) is needed, and its strength;" New: "whether a case of Kruskal's theorem is needed for the canonical codes (for the covering of all recognized tapes the exact case is known, `cov_nt_prv` [Lean, no second reader yet; N:kruskal-case]), and the strength of KT(Σ);"

ROADMAP-DETAILS.md, Calibration. Old: "This is more than the lower bound needs; the strength of KT(Σ) is not known here, and no arrow is reversed." New: "This is more than the lower bound needs; the strength of KT(Σ) is not known here."
New item after it: "- *The case that covering needs.* RCA₀ derives that the covering principle for recognized tapes is equivalent to Kruskal's theorem for the terms over a constant c, g (one place), h, k (two places), f (three places) in which the second place of k contains neither g nor f (`cov_nt_prv`; `ntSent`, in ℕ: `nt_std`). So it follows from the case of all these terms (`fu_cov_prv`), and it gives the cases {c, g, h, f} and {c, f} (`cov_fo_prv`, `cov_cf_prv`). If the principle holds, no function maps all these terms to the smaller class so that embeddings are reflected (`nomap_prv`). Open: whether the principle implies the case of all these terms, or KT(Σ), in another way; and whether any case is needed for the canonical codes alone [Lean, no second reader yet; N:kruskal-case]."

`finite-paper/PROOF.md`, item 2 at the beginning. Old: "2. KT(Σ) is a hypothesis. Nothing is said about its strength, and no implication is reversed." It stays true for that text. Possible addition: "(For the covering of all recognized tapes the exact case of Kruskal's theorem is known; it is not used here: `kruskal-case/NOTE.md`.)"

# Addition: the canonical codes alone, in Lean (`RoadWeakBaseKcnSrc`, `RoadWeakBaseKcnSen`)

**Missing first.** No second reader yet. The exact case for canonical codes is open; the equivalence is ended as a line, with the reason in CANONICAL.md (sums must be sorted; the tries made for a symbol with two free places give false embeddings; this is not a proof that there is none). The symbols k_e of CANONICAL.md are not in Lean [hand]: they need the trees of exponents of normal forms, which is not cheap. On the well-order alone (`ndSent`, `codSent`) nothing is claimed: it follows from covering, and no case of Kruskal's theorem is derived from it. Point 2 of the list at the top of this note was written before this result.

**Result [Lean].** RCA₀ derives (`covc_between`):

> ktSent ⟹ fuSent ⟹ ntSent ⟹ covcSent ⟹ gfSent ⟹ cfSent

`covcSent`: each sequence of canonical codes has i < j with code i covered by code j. `gfSent`: Kruskal's theorem for the terms over c, g (one place), f (three places). The new arrow is `covc_gf_prv`; in every model `covc_good_tgf`. For one constant and one symbol with three places: `covc_cf_prv`.

**Proof.** The move ⟨n;p,q;[(z,e)]⟩ with e ≠ 0 is not ≡ to q or z, for all p, q, z (`tm_red`, from `parts`), so tidy keeps it (`tid_red`). The sources J(c) = move s s [] [], J(g x) = raise (J x), J(f x y z) = move (J x) (J y) [J z] [0,1] are legal (`J_leg`) and canonical, can (J t) = J t (`J_can`). Their trees make no false embedding (`Z_refl`). Print is by `Urd.cod_print`, covering by `Rco.cov_rows`.

**What the sentence says.** `tru_gfSent`, `tgf_iff` in every model; in ℕ `gf_std` with the inductive types of `KtcSen` (`KTm.NoHK`: neither h nor k). True in ℕ: `gfSent_nat`.

**Checks.** Official build, 5924 jobs, no error; the three usual axioms (`scratch/Ax4.log`); `leanchecker` on both modules: exit 0 (`scratch/kernel-2.log`).

## Texts proposed (each old passage occurs once)

ROADMAP.md, free targets, item (7). Old: "for the canonical codes alone nothing is known in the direction from tapes to terms" New: "for the covering of the canonical codes alone `ntSent` is enough, and at least the case of one constant and symbols with 1 and 3 places is needed (`covc_between`, no second reader yet); the exact case is open; on the well-order alone nothing is claimed"

ROADMAP-DETAILS.md, item "The case that covering needs". Old: "; and whether any case is needed for the canonical codes alone." New: ". For the covering of the canonical codes alone (`covcSent`) `ntSent` is enough, and at least the case of the terms over c, g, f is needed: RCA₀ derives ntSent ⟹ covcSent ⟹ gfSent (`covc_between`, `gf_std`) [Lean, no second reader yet; N:kruskal-case]. The exact case is open; the obstacle is that the sums in canonical tapes are sorted (`kruskal-case/CANONICAL.md` [hand]). On the well-order of the canonical codes alone nothing is claimed."

weak-base/EXPOSITION.md (RCA₀ page). Old: "Whether this principle implies KT(Σ) is open." New: "Whether this principle implies KT(Σ) is open. For the covering of the canonical tapes alone the same class is enough, and at least the terms over c, g, f are needed: RCA₀ derives that, if in every sequence of canonical tapes an earlier one is covered by a later one, then Kruskal's theorem holds for the terms over one constant and symbols with one and three places [`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`; no second reader yet]. The exact case for them is open, and on the well-order alone nothing is claimed."

mixed/EXPOSITION.md (Mixed page). Old: "the exact case of Kruskal's theorem is known; it is one for a smaller class of terms [`cov_nt_prv` in `RoadWeakBaseKtcSen.lean`]." New: "the exact case of Kruskal's theorem is known; it is one for a smaller class of terms [`cov_nt_prv` in `RoadWeakBaseKtcSen.lean`]. For the same statement on canonical tapes only, that case is enough and a still smaller one is needed (one constant, symbols with one and three places) [`covc_between` in `RoadWeakBaseKcnSen.lean`]; the exact case is open. On the well-order alone nothing is claimed."
