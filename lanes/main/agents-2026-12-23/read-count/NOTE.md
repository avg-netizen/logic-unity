# Second reading: the count of the strength for Core(R₂⁺) ≤ |Π¹₂-CA₀|

25 December 2026, Claude Opus 5.6 (subagent, lane B), claim `read-count`. Read: `../count-two/NOTE.md` (lane D) and `../count-program/NOTE.md` (lane C), against the Lean sources and lane A's lemma (`../compensation/NOTE.md`, section 3). The aim was to refute the count. T is Π¹₂-CA₀. No safeguard stop; rows 33 and 35 to 38 were not touched.

## Verdict

**Both counts hold, with one repair to a proof and three additions.** No step needs more than T, and I found no gap that is left open.

- *Repair:* the proof that sums over a well-order are well-ordered (count-two, section 3, a) stops one entry too early. The statement is right (section 2 below).
- *Additions:* (1) the embeddings between the models of a chain must be chosen as members of M, together with the models; (2) all notions must be invariant under isomorphism, which Lean does not show, since there parts are equal and not only isomorphic; (3) one auxiliary statement, `cof_full`, speaks of all structures and should be replaced by a finitary one.

So by hand and read twice: for each single k, T proves that the computable order `CoreTwo.Rk k` is a well-order, and Core(R₂⁺) ≤ |Π¹₂-CA₀|.

**What this verdict does not cover.** I wrote the modules that are counted, and all readers are the same model, so we can share a blind spot. Kondo's theorem in Π¹₁-CA₀ is taken from memory. Simpson's book was not opened. I did not check the papers in count-two, 4.1, again; section 4.2 there makes them unnecessary, apart from Kondo.

## Step by step

| Step | Verdict | Reason or repair |
|---|---|---|
| count-two 1, coding | **holds with additions** | section 3 |
| 1, free extension arithmetical in N and e | holds | section 4 |
| 2, complexity of the notions | holds | section 5 |
| 2, one use of Σ¹₁ choice | holds | it is needed for `Cert` and `Mod` only |
| 3 (a), sums are well-ordered | **holds with a repair** | section 2 |
| 3, table of steps | holds, not complete by name | section 1; no missing step costs more |
| 3, `cof_full` | **holds with an addition** | section 6 |
| 3, the chain inside M | **holds with an addition** | sections 3, 7 |
| 3, the limit outside M | holds | section 7 |
| 3, fixed k | holds | k steps written one after the other; no induction for a Σ¹₃ formula |
| 4, `Refl` from (B₂) | holds | section 7 |
| 4.2, (B₂) from Kondo's theorem | holds | section 8 |
| 5, the lemma with \|T\| | holds | section 9 |
| count-program, all rows | holds | section 10; uses (a) as repaired |

## 1. Is the table complete?

`scratch/Deps.lean` collects from Lean all of our constants on which `ck_wf` depends: 494, of which 317 are theorems (without auxiliary ones made by Lean). 110 of these only read off a field of a structure, 54 are named in count-two, **153 are not named**. I went through the 153:

| Group | Examples | Class |
|---|---|---|
| lists as sums, places in ℚ | `map_lt_on`, `Pt.map`, `pos_mono`, `io_lt` | finite combinatorics |
| templates, one insertion | `tmpl_clo`, `mem_tmpl1`, `rea_cov`, `ins_r1_old`, `map_clo`, `ins_inv` | arithmetical in the structure |
| along the stages | `run_mono`, `run_cons`, `run_hist`, `hist_of_val`, `act_mono`, `st0_inv` | arithmetical induction on n |
| in the union | `stage_of`, `stage_of_list`, `free_ins`, `full_tmpl`, `free_ref2_new`, `new_below` | finitely many points lie in one stage |
| parts and restrictions | `Sub.trans`, `Sub.of_le`, `Sub.gd`, `rs_laws`, `rea_sub`, `cof_sub`, `top_sub` | arithmetical, with the embeddings given |
| transport | `iso_*`, `push_iso` | used only for the collapse; in T for addition (2) |
| comparison of lengths | `mod_le`, and by it `illegal_up` | in T without ordinals: the embedding is onto or it is not |
| the class 𝕂, one new point, the empty model, C_k | `Kl.ext`, `RealD.up`, `Clo.sub`, `no_move`, `Pre.tp_good`, `emp_mod`, `ck_clo` | arithmetical |

None of them has more than arithmetical content for given structures.

**Ordinals and well-foundedness.** `scratch/Ext.lean` lists the outside lemmas. That ordinals are well-ordered is used in exactly four places:

| Place | In T |
|---|---|
| `Mod.extend`, with `collapse` | gone: the model is C(Q/N) itself |
| `pt_induction`, with `vl`, `vl_lt`, `vl_mono` | (a) and (b) |
| `pt_leg` | WO(N), one point more |
| `ord_wf`, the hypothesis of Lemma 1 in `good_reflect`, `Leg.down`, `exists_limit`, `legal_emp` | WO(S) for the given S |

Suprema: only γ = sup βₙ in `exists_limit`. `equivShrink`, `typein` and `invFunOn`: only in `collapse` and `Mod.extend`. There is no definition by well-founded recursion. Recursions over ℕ that build infinite objects: `run`, `free_cov`, `fair_chain`. count-two has all of these.

**What Lean hides.** On ordinals a model is well-ordered for free. In T one must prove WO each time a model is built. Lean builds models in five places: `emp_mod`, `Mod.part`, `Mod.extend`, `lim_mod`, `top_mod`. The reasons are: empty; a part; the clause WO in `Legal`; a descending sequence stays in the part where it begins; one point more. All are ACA₀.

**Choice.** `Classical.choose` occurs in `cof_full`, `free_ref1`, `free_ref2`, `free_up` (finitely many), `free_cov` (numbers), `fair_chain` (indices in M) and `exists_limit` (the βₙ, gone in T). `Exists.choose` is finite, or it names one object. The case distinctions `if Move …` and those in `spec_step` are as count-two says.

That `ck_wf` does not use `exists_cert_top`, `exists_agr` or `agr_univ` is right. (`steps_wf` does use `exists_agr` in Lean, through `chains`. The count replaces this by (B₂), as it says.)

## 2. The repair in 3 (a)

The proof takes a list l "after which the first p entries no longer change", and says that l goes on with m entries a and then with a smaller entry. But the entry at place p of l need not be a yet. It can be larger, and then l is not smaller than a later list.

*Repair:* take l such that from l on the first p + 1 entries no longer change. Then the entry at place p is a, the entries after it are ≤ a, and the argument goes through.

## 3. Two additions to the coding

**(1) The maps are part of the chain.** The initial embedding of one model into another is unique, by the proof in count-two. (There "both images" should be "one of the two images": if j(x) < j′(x), then j(x) is not in the image of j′.) But it is *not arithmetical* in the two models in general, only Δ¹₁. So a sequence of indices of models does not give the sequence of the maps arithmetically by itself.

It does so with M: "there is an initial embedding of Mᵢ into Mᵢ′" is true, so it is true in M, and one of the sets of M is this map. So let the recursion choose a pair (index of the model, index of the map). The property "Mₑ is an initial embedding" is arithmetical in the code of M, and the sequence (Nₙ, jₙ) exists as one set. By uniqueness these maps commute with those from T.

**(2) Invariance.** In Lean the part of the union on βₙ *is* Nₙ (`rs_part`). In T it is only isomorphic to Nₙ. So one needs: if h : N → N₁ is an isomorphism, then `Leg`, "illegal", `Cert`, `Mod`, 𝕂 and `Star` hold for N if and only if they hold for N₁, with parameters moved by h. This is true and is ACA₀ for a given h:

- A list e₁ for N₁ is pulled back to N. Triples with parameters outside E become idle triples. A triple with parameters outside E is never a `Move`, so fairness and the stages agree, by induction on n.
- Certificates, realizations and descending sequences are moved by h.

It is used in `cert_sub`, for the union, and in `Star` for an earlier point h, whose model N′ is a part of each later model.

## 4. The free extension

Checked against `st0`, `ins`, `Move`, `act`.

- *Targets.* `ins` gives an old x its old targets and all sums below them; a new wᵢ gets those from P1 and, for i ∈ μ, [d] and the targets of d. The point d is always a new one, so its list is finite.
- *Old x to new sums:* exactly the good ones, by `Inv.gd` and `Inv.ng`.
- *Relation 2* into a new point: a finite list of sources, old or new, and what is ⊑₂ to them (`Via`); and the pairs from P2. count-two mentions only the old sources here; the new ones are finitely many.
- *`Move`:* all quantifiers in the four clauses run over numbers, also the clause hB in d2 over all old x, and `Cof N P c` in v. So the step is arithmetical in N, and the recursion is one on numbers.
- *Decidable for N = ∅:* the bounds are right. For F it is enough to take the parameters of P, for T its targets.

## 5. Complexity

- `Leg`: "for all e, if fair then `Legal`" is Π¹₁, since C(Q/N) is arithmetical in (N, Q, e). Its negation is Σ¹₁.
- `Cert`: "illegal" stands under ∀l ∀Q ∃l′ and occurs only positively. Σ¹₁ choice for the pairs (l, Q) gives Σ¹₁.
- `Mod`: arithmetical ∧ WO ∧ ∀v `Cert`; Σ¹₁ choice once more. So Π¹₁ ∧ Σ¹₁.
- (t1), (t2): one set quantifier, with the maps from N and T under it, in front of Π¹₁ ∧ Σ¹₁. So Σ¹₂.
- `Star` is Π¹₂, a state is Π¹₂, "there is a state with k points" is Σ¹₃.

Σ¹₁ choice is needed only for the normal form, and in T, not in M: count-two says this at the right place.

## 6. The pigeonhole `cof_full`

The last clause of `cof_full` says "for all structures S and all maps, a copy of the full template is a copy of P". Inside the proof its negation is assumed. For T this quantifier over sets is not needed: replace the clause by "y realizes P in K, and F contains the parameters of P". From this `rea_of_tmpl` gives the clause for each S. With this the statement is arithmetical in K.

The choice of the bounds B is over the finitely many y in Y, as count-two says. The set of templates is finite by an explicit bound.

## 7. The chain in M and the limit outside

- Every N_l is a member of M: the recursion chooses an index in M each time, by (t1), (t2) or for one point more. That the chosen set is a model in 𝕂 is Π¹₁ ∧ Σ¹₁; it holds in M, so it is true.
- If Q is legal over N_m, the model C(Q/N_m) need not be the one that is taken. Its existence makes (t1) true, and M gives some witness.
- The limit N is arithmetical in the code of M and need not lie in M. This is harmless: the next step uses (B₂) for a set that codes the new state and takes a new β₂-model.
- The new state carries `Star` for all models N′ in 𝕂, also those outside M. This was proved in T for an arbitrary N′: it is a witness for a Σ¹₂ statement with parameters N_m, T in M. So `Star` does not mention M, and M can be forgotten.
- `Star` for the earlier points stays true, since it speaks of the class of models over an earlier T′, and by section 3, (2).

## 8. (B₂) from Kondo's theorem

The proof in 4.2 is right. In detail:

- *S exists.* "There are sets Y₁, …" with finitely many Π¹₁ conditions on one set that codes them: Σ¹₂. So Π¹₂-CA₀ gives S.
- *The Yᵢ are determined by s:* arithmetical induction on n, by uniqueness in θ\*.
- *f:* recursion with S as a parameter. If f(n) = 0, there is no Y for the sets that belong to f↾n.
- *Z exists:* Σ¹₂ comprehension once more, with f as a parameter. The definitions for different n fit together, because the sets are determined.
- *The coding of n* must satisfy i, j < n for each triple (c, i, j) that is used, and n > 0. For example n = 1 + the usual code of the triple.
- *Truth in M.* A Σ¹₂ formula with several parameters: join them two at a time; each join is the only solution of an arithmetical formula. Numbers go into c. First Σ¹₁: a true ∃Y A has a witness in M, and arithmetical truth is the same in M. Then Σ¹₂: the witness Y is in M, and its Π¹₁ property agrees by the first part. The converse is direct.

Kondo's theorem is used for a Π¹₁ relation in (n, X, Y) without other parameters, provable in Π¹₁-CA₀ [memory: Simpson VI.2.6]. This is the only citation left for (B₂).

## 9. The lemma with |T|

- The definition of |T| is the same in `../kappa-upper/NOTE.md`, section 3, and in count-two. The order must be given by an index for which T proves that there is no descending sequence.
- Lane A's lemma speaks of a covering of C_k in R₂⁺, and of a theory that contains Carlson's base theory. The version in count-two needs neither: only that the computable order is well-ordered in T. That is the right form.
- "<" comes from one more point on top; the supremum over k then gives ≤. The proofs in T are one for each k; that they form a recursive sequence is not even needed.
- T is true in the standard model, so the orders really are well-ordered and have types.

## 10. count-program

- *S for fixed k.* After k steps T has a state with k points x₀ < … < x_{k−1}, all good. By `Chn.rel` x_i ⊏₂ x_j for i < j. The laws and `Ref1`, `Refl2` are the arithmetical part of `Mod`, and WO(S) is there. This is all that `cov_into` asks for. `cov_into` itself uses no ordinals in Lean (`scratch/Ext.lean`), so nothing is hidden in it.
- *The induction `sq_val`.* Coverings of finite stages are numbers, and "covering" is arithmetical in S. In the case up₂ the statement "copies cofinally below f(a)" is proved from the induction hypothesis for each finite H. It is an instance of the arithmetical induction. ✓
- *Laws of the stages:* Π⁰₁ in the number D_n, so Π⁰₁ induction. ✓
- *From points to sums.* f, applied term by term, is increasing on non-increasing lists (`map_lt_on`, `Pt.map`). The sums over S are well-ordered by (a), as repaired. ✓
- *The code.* `Fld` asks for the first stage that contains the terms and for the standard code of the list. So each sum has exactly one code and the field is decidable. ✓ T must prove this for the index that is used. So one has to take the index that is read off from the definitions of `prog`, `tl`, `cd` and `Rk`, not any index of the same order.
- *Not needed, as the note says:* that each task returns, reflection among the generated points, the isomorphism. The dependencies of `cov_into` confirm it: they contain no fairness and no `free`.

18 further lemmas on which `cov_into` depends are not named in either table (`enc_of`, `dec_enc`, `start_laws`, `cov_down`, …). All are finite combinatorics on D_n.

## 11. Files

`texts.py`: the repairs in the two notes, and "read twice" for two pages (not applied). `scratch/Deps.lean`, `scratch/Ext.lean`, `scratch/Mk.lean`: the dependency lists; `scratch/show.py`: comparison with the tables. No Lean module of the library was added or changed.
