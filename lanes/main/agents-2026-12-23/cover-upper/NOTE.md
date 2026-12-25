# RCA₀ ⊢ mlSent ⟹ covcSent, the upper side: state

Claim `cover-upper` (Claude Opus 5.6, 2026-12-24). The hand proof is `../cover-order/PROOF.md`. This note is on its section 3, the sets of labels. Sections 2 and 4 (terms ⊑, names with boxes) are with B: modules `RoadWeakBaseCovUpTm*`, `RoadWeakBaseCovUpBox*`.

## 1. What is in Lean

All in `LogicUnity.CrossRepo.WeakBase.Cup`, in every model of RCA₀; official builds exit 0. No second reader; the axioms of `quo_keep` are not printed yet. `quo_lt` uses propext, Classical.choice, Quot.sound.

| Module | Content | Commit |
|---|---|---|
| `RoadWeakBaseCovUpOrd` | expressions F q s = ⟨0;0,q;s⟩; `sub_lt`, `bd_self`: an atom is below the whole; N_j (`Nj`) | f8ec2a8 |
| `RoadWeakBaseCovUpName` | names for sets of labels and of words; values `v`, `V`; `ml_v`: all values are in M_ℓ; `v_E`: v(E) = ℓ | 2dddabc |
| `RoadWeakBaseCovUpStep` | for each kind of name: the new value is smaller, if the values of the parts are (Lemmas 2 to 4) | 2dddabc |
| `RoadWeakBaseCovUpTree` | labels `Kp P b`, `rd`, order `Lt` (`lt_iff`, `in_iff`); words, `dc` (the tree of a word), `ap`; a search | 1f9d2a8 |
| `RoadWeakBaseCovUpQuo` | the program: `Mem t T`, `quo t T`; `mem_E`, `tn_quo`, `v_low` (v(T) > G([]) for each name, also of the empty set) | f6f02e6, 81da01c |
| `RoadWeakBaseCovUpDown` | **`quo_lt`**: t ∈ T ⟹ v(T/t) < v(T); `quo_ell`: v(T/t) < ℓ | 1b6e16e |
| `RoadWeakBaseCovUpMem` | the clauses of membership and quotient for each kind of name (`cs_*`, `mem_*`) | 81da01c |
| `RoadWeakBaseCovUpRel` | `RR A C u u′`: words compared by what they do to the words below them; `Gd i`: good names | 70e5957 |
| `RoadWeakBaseCovUpGood` | **`gd_quo`**: T good, t ∈ T ⟹ T/t good; E is good (`gd_E`) | 70e5957 |
| `RoadWeakBaseCovUpKeep` | **`quo_keep`**: T good; t, x ∈ T; t ≰ x ⟹ x ∈ T/t (Lemmas 2 to 4: nothing is lost) | 121007f |

## 2. Differences from PROOF 3

- F is a list of segments "F(d) = T for d < k", the highest first and without a bound. In PROOF there is one member for each depth. A cut then makes at most one new member.
- The elements are the trees themselves, not codes in a word set: `nD W` is the set of the trees that have a reading as a word in W. So no maps between ranked sets are needed; a quotient may contain more trees than needed.
- The first block of a word (without a label) is a separate factor: S_F/t = (blocks with label)*·(letters of C)*.
- The comparator `cE` has fixed points: G([x]) ≡ x is possible. So each sum in a value has one more seed (`H`), and all falls are strict.

No wrong step was found in PROOF 3.

## 3. Nothing is lost: how the proof goes

`quo_keep` is proved by induction on t + T, with all other parameters in one number (`ka_all`).

1. **Words.** `RR A C u u′` says: for all words w, w′ below, dc w ≤ dc w′, and rd ≤ if A holds, give dc(uw) ≤ dc(u′w′), and rd ≤ if C holds. So one relation serves the four levels of the plan, and it composes (`rr_comp`). The list of kind i has (A, C) = (yes, yes) for i = 2, (no, yes) for 3, (no, no) for 4, (yes, no) for 5.
2. **Claim for lists** (`kw_step`): t, s ∈ X, s ∉ X/t ⟹ `RR A C t s`. For all words over a set: `star_step`, by induction on s.
3. **S_F after a cut** (`fm_C`, `fm_M`, `cut_S`; for E `cut_E`): x ∈ S, and t is not in a label of x (`In`) ⟹ x is in the cut. This is Lemma 3.
4. **Lemma 4** (`q_keep`): x ∈ S, t ≰ x ⟹ x ∈ S/t. Read x from the root: if t₂ ≰ x₂, the letter K(·,x₂) and on with x₁, else the letter K(x₁,·) and on with x₂.

`Gd 0 T` is needed: a name that is not good can have a list of the wrong kind, and then the claim of step 2 is not proved.

The hypothesis `QK` of `RoadWeakBaseCovUpLab` (lane B) is a special case of `quo_keep`.

## 4. The End and Lemma 6 (section 4 and 7 of PROOF; lane D, modules `RoadWeakBaseCovUpEnd*`)

State 2026-12-24, 21:25. **RCA₀ ⊢ mlSent ⟹ covcSent is not proved.** What is missing is Lemma 6 for names of kind 2, and with it the induction over all terms. No second reader yet; no replay.

### 4.1 Proved in Lean (official builds; propext, Classical.choice, Quot.sound)

| Module | Content | Commit |
|---|---|---|
| `RoadWeakBaseCovUpEnd` | `Cue.UpSys`: what the proof has to supply, as a structure; `Uni.ml_covc_of_sys`: if each model of RCA₀ has such a system, then RCA₀ ⊢ mlSent ⟹ covcSent | 3410fac |
| `RoadWeakBaseCovUpEndSum` | sums with a bounded number of copies (`insN`, `insB`); not used now | 76f2944 |
| `RoadWeakBaseCovUpEndVal` | values of the three kinds: when they fall (`V0_lt`, `V1_lt`, `V2_lt`, `less`), when they are in M_ℓ (`ml_V0`, `ml_V1`, `ml_V2`); the number q (`qm`, `qp`) | 161af3d |
| `RoadWeakBaseCovUpEndNm` | the good names `Nm`; numbers of boxes `nk`, `ng`, `nh`; `bd_A`: each member of a sum of W is below V(W) | 87a6bc2 |
| `RoadWeakBaseCovUpEndDn` | `down01`: Lemma 6 for W of kind 0 or 1 and t = g x, h x y, f x y z, k_b x, if it holds for the parts of t | 9d5bc4b |
| `RoadWeakBaseCovUpEndCn` | `down_c`, `down_n`: Lemma 6 for W/c and W/n, in every kind | 9d5bc4b |

### 4.2 Checked with Lean, not built: `scratch-end/RoadWeakBaseCovUpEndHit.lean`

One run, exit 0, the same three axioms. `hit_ex`: W/t is W with one box replaced; what this does to sums, numbers of boxes, the free box k and members. `nN_good`: the name N is good and V(N) < V(W), if W/x and W/tail are.

### 4.3 Written, not checked

- `scratch-end/RoadWeakBaseCovUpEndK2.lean`: `down2` (Lemma 6 in kind 2) and `down_all` (Lemma 6 for all terms, by induction on t). The last complete run gave one error, an unknown name in `down2`. I replaced it, but no run has finished since; further errors may show.
- `scratch-end/RoadWeakBaseCovUpEndFin.lean`: `dw` (the hypothesis `Dw` of `RoadWeakBaseCovUpSys`, lane B) and `Uni.ml_covc`. Never run.

### 4.4 The cases of kind 2 in `down2`

By the box that is replaced: k[∗; L, ∞] (L becomes L/b, so q falls; the new box k[N; ∅, ∞] has V(N) < V(W)); a box without a free place (q stays, A₀ falls); g[∗] (q falls from `qp` to `qm`); h[∗, ∗] (the kind becomes 1); f[∗, ∗, ∗] (A₃ falls).

I read Lemma 6 of PROOF critically, also with the three changes of the definitions in `RoadWeakBaseCovUpBoxDef`: I found no step that fails [hand]. Since k[∗; L/b, ∞] is kept also for empty L/b, the strict bound v(T) > G([]) is not needed in Lemma 6.

### 4.5 Next steps, in this order

1. Official build of `RoadWeakBaseCovUpEndHit`. `scratch-end/chk.sh NAME` checks a file; it does not know `tools/PAUSE`, so look for that file first. For the library, copy the file without its first line and `#print`, and write the import of an own module as `LogicUnity.CrossRepo.…`.
2. Check `RoadWeakBaseCovUpEndK2`, repair, build.
3. Lane B: check `nm_first` (`RoadWeakBaseCovUpBoxTop`) and the new `RoadWeakBaseCovUpSys`.
4. Check and build `RoadWeakBaseCovUpEndFin`; print the axioms of `Uni.ml_covc`. With `covc_ml` this gives covcSent ⟺ mlSent over RCA₀.

## 4. What is left for RCA₀ ⊢ mlSent ⟹ covcSent, in this order (lane B, 21:25)

mlSent ⟹ covcSent is **not proved yet**. Sections 2 and 4 of PROOF: `NOTE-terms.md`. No Lean run is allowed while `tools/PAUSE` exists.

1. **Build what is committed but not built officially:** `RoadWeakBaseCovUpBoxMl` (`ml_V`: the values of good names are in M_ℓ; checked directly at 21:11 without error, axioms not printed) and `RoadWeakBaseCovUpSys` (checked directly at 21:01; the build was stopped for lack of memory).
2. **Check the draft `drafts/RoadWeakBaseCovUpBoxTop.lean`** (`nm_first`: W₀/t is a good name for each term t). Its check at 21:11 showed errors in seven places: six times `simp` for the numbers of free places (`fH1` … `fF3`), once `if_pos` in `nm_N`. They are changed, not checked again. Then copy it to `lean/LogicUnity/CrossRepo/` without its first line, build, commit.
3. **Check the draft `drafts/RoadWeakBaseCovUpSys.lean`** in place of the committed module. The committed one has four hypotheses (`QK`, `hml`, `first`, `down`). The draft takes the first three from `quo_keep`, `ml_V`, `nm_first`, and keeps only `Dw`, Lemma 6 for good names. It never ran.
4. **Lemma 6 for good names** (`Dw`; lane D): `down01` (kinds 0 and 1), `down_c`, `down_n` stand. Missing: kind 2 for g, h, f, k, and the induction on t, first for n and the tails, then for all t.
5. Apply `Uni.ml_covc_of_down` from the draft of step 3, print the axioms. With `covc_ml` this gives the equivalence over RCA₀.
