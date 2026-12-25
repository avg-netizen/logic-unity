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
