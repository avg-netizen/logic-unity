# Audit 32: stages of the iteration; what a calculus with membership can be

23 December 2026, Claude (Opus 5.6). Read: `RoadCrossRootMainCoitStage{Move,Den,Normal,Add,Maps,Comp}` (e3d3bf7) with `level-stages/NOTE.md`; `RoadCrossRootMainMeasMem{Rep,Undec,Free,Iter,Word,Set}` (575403b) with `membership-calculus/NOTE.md`; the sentences on both in ROADMAP.md (c09ea1e). Definitions and statements in full; proofs in full only for `Normal`, `Undec`, `agree`, `large_iff'`; of `Rep` only `exists_fm`. No module was changed. Checks: `scratch/Stage.lean`, `scratch/Colour.lean`, no errors, usual three axioms. Grades: [Lean] ("check" if only in `scratch/`), [hand].

## Wrong or misleading

**No definition and no theorem is wrong.** The lane `stage-agree` can use `stN`, `stV`, `pi`, `tailD` as they are. In order of weight:

1. **ROADMAP, ONE MEASURE (b): "so next: ordinals with a fixed list of computable sets" does not follow from the theorems.** Three reasons, section 3.
2. **membership-calculus, "The answer": "either empty of content or undecidable, depending on whether quantifiers are allowed" is not right.** The middle case, order with fixed sets, has no quantifiers either: its facts are x ∈ y and x ∈ q for named sets q. What makes the difference is the constants. Without quantifiers but with constants or operations (pair, "x = ω") nothing is proved, as the note itself says in weak point 1.
3. **ROADMAP, stage 3 row, on `no_compare`:** "a calculus into which these patterns translate by a program has no program for comparison" leaves out the main hypothesis: in the least copy two given points must be ordered as the value of q(n) says. Keeping occurrence is not enough. The theorem is applied to no concrete calculus.
4. **ROADMAP, stage 3 row, column "Lacks", still lists** "that each earlier iterate is again a level L_δ'[V'] with a normal measure". That is `stage`.
5. **"There are no least copies"** (membership-calculus, second case) says more than `no_least`, which is about x ≠ y only. The reason is the symmetry of that pattern, not membership. The pattern x ∈ y has the least copy (∅, {∅}) in every well-order of a well-founded M_I that extends membership [hand].
6. **"The image of V"** (`VI`, header of `Normal`): see section 1.

## 1. Stages

**Definitions.** `stN` is the family that the iterate itself takes for large, as sets of ordinals below κ'; `stV` are the same sets as elements of the level. By `den_pred` a class of F is in V' iff F(s) ∈ V almost everywhere. So V' is V as the iterate interprets it. **It is not the set of images of elements of V:** for a < b the final segment {x < κ_b : κ_a < x} is in V_b and is no value of π (`not_pointwise` [Lean, check]). `pi` is the map of the iterates read through the isomorphisms; `tailD` has the stages M_{I+J_a}, the maps by inclusion, the points κ_j. All right.

**`stage`** gives V' up to sets outside L_δ'[V'], and the witness has none (`stV_lev`). δ' ≥ δ is the length of the iterate of δ; nothing says δ' > δ.

**Nothing holds emptily.** The structures of `exists_level_card` have well-founded iterates along all well-orders, so the hypotheses of the theorems on maps hold for every W, and those on I and θ in `stage_theta`, `stage_ultrapower`, `stage_compare` hold too, with a well-founded N (`met` [Lean, check]). The existence of such a structure is itself conditional (`Answers`).

**`fix` in `agree`.** It asks that each ordinal below δ has the same image in both iterates of length θ. For δ = δ' and one κ it is equivalent to the conclusion: if V and V' agree on the level, the two structures are the same, and so are the maps [hand]. So `agree` moves the question and does not answer any case of it; the note says as much ("no example").

**The others.** `stage_add` (J a well-order, no well-foundedness of the result), `stage_theta`, `stage_ultrapower` (bound on |δ| and |I|), `stage_compare`, `pred_iff` (for each b > a, not only the next), `pi_fix` (elements of κ_a, that is ordinals; nothing is said on other sets of low rank), `pi_kap`: right, in the words of the note.

## 2. Membership

**`undecidable`.** The three formulas are chosen before A, V, I, so one choice serves all structures. χ does not weaken this: it is one fixed formula. Three limits:

- It says that *some* list of three facts is undecidable, not every list. "With bounded formulas as facts nothing can be computed" (log) is too strong.
- χ carries all the computing (φ for "value 0", ψ for "value 1", with the computation as the point n+1). With natural facts nothing is shown. The language of *all* bounded formulas is of course undecidable by it.
- The reason is ω in the structure. Neither κ nor V is used (`exists_fm` holds for all V).

"Comparison is undecidable" means: whether point n+2 of q(n) is equal to point 0. That is a fair use of the word, since the value is the same in all copies; there is no order and no least copy in the statement.

**`occ_iter`** is without named points, as the note says.

**`free_iff`, `qf_iff`.** Right. **"Without content" is right in this sense:** the condition `Dia` does not mention δ, κ, V, and mentions I only by its number of elements. It is right only for this language: x ∈ y, x = y, "is a point", "is in V", without constants and without operations. That the order of the points can be read off (the points are linearly ordered by membership) adds nothing, since every order type of n points is the same.

**`Holds`, `Od`, `Dia`, `Shows`, `iterC`, `iterX`**: as described. `Shows` asks for different sets; `qf_iff` removes this.

**`iter_occ`** is about one world at a time. The note says so; "occurrence is always decidable" should not be quoted without it.

**`one_set`, `words_compare`.** Right. `words_compare` needs two colours and an order that begins with 0, 1, 2, …; it gives computability of the set below ω, no more.

## 3. Do the theorems support "ordinals with a fixed list of computable sets"?

They support that the sets must not be arbitrary. They do not support the word "computable" as it stands.

- **For sets of ordinals the word has no meaning yet** beyond ω. What is needed is a computable rule for names.
- **Computable below ω is necessary, not sufficient.** Let K be a set of numbers with 0 ∈ K, infinite with infinite complement, not computable, and X = {ω + n : n ∈ K}. X has no element below ω, and names cannot be compared (`late_compare`, for the order ω + ω [Lean, check]; longer orders give the same least copies, and for r.e. K the set is in L_δ[V] [hand]).
- **No positive example is in Lean.** For the limit ordinals below κ it is [hand] in the note.

Also, without the points the calculus does not see the iteration (`const_agree`), so the points must be in the next step. That the next step is ordinals, and not a language without quantifiers with constants or operations, is a choice.

Proposed text for ROADMAP.md, ONE MEASURE (b), in place of "with membership between arbitrary sets … computable sets":

> with membership between arbitrary sets: undecidable for some list of three bounded formulas (`undecidable`), and without quantifiers, constants and operations no information on the structure (`free_iff`). Chosen next step, not forced by these theorems: ordinals with the points κ_i and a fixed list of sets, each given with a computable rule for names; that the sets are computable below ω is necessary (`words_compare`) and not sufficient (audit 32).

Stage 3 row, on `no_compare`:

> a calculus into which these patterns translate by a program, such that the value 0 or 1 can be read from the order of two points of the least copy, has no program for comparison (`no_compare`);

Same row, "Lacks": delete "that each earlier iterate is again a level L_δ'[V'] with a normal measure"; replace "order with a computable set and the points" by "order with the points and one set with a computable rule for names". The words "[Lean, not audited]" on both can become "[Lean, audit 32]".

## 4. The page `lanes/main/stage-3/EXPOSITION.md`

Section 7: "The stages in between". Section 8: "Membership". Section 9: item 3 is now the uniqueness of the measure for one κ; the item on a calculus with membership is rewritten. `names.py`: 194 names, 80 modules, no error, at most the usual three axioms.
