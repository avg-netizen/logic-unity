# definitions-4: tapes with one root in plain statements

## 1. Weak or conditional

- **`IfMeasure`, `IfRanked` have a hypothesis for which no example is known.** `IfMeasure`: a normal measure exists (then the least number of rows is five). `IfRanked`: `rootFive 3` or `rootFive 4` has a rank
  (then the first comparison is wrong there, and for `rootFive 4` the second one never answers for two addresses). They are proved, but they are not part of `RootResults`.
- `FiveRows` says "the comparison is right exactly if P is not `rootFive 3` or `rootFive 4`" for tapes that have a rank. If these two have none, the half about them is empty. The failure without a hypothesis is `SixFails`.
- `Right P` is empty if no address from P denotes an ordinal. This is so for the six other tapes with five rows that are not calm (`six_free`), and for `rootFlat 0`.
- `fit_not_tame` is a weak example for "not necessary": from `rootFlat n` all addresses lead to the added rows. `NotNeeded` therefore also has `rootHarm`, of rank ω [`harmless`], with an address for every number.
- `careful` is a definition with "if P is stable" (classical) and is not itself a program; `CarefulProgram` gives a computable function with the same answers on valid tapes. In the same way `EarlierProgram` for `earlier`.
- `PlainArith.SeqOne` is weaker than its comment (audit 19). `SeqOneStrict` is the stronger form; the module `PlainArith` is not changed. (Later, in `definitions-6`, `SeqOne` itself got the stronger form.)

## 2. The statements [Lean]

`RoadCrossRootPlainRoot.lean` has statements only: `RootResults` depends on 64 definitions of the namespace `Plain`, on no other definition of the project *[computation, `scratch/Deps.lean`]*. Proof: `rootResults` in
`…PlainRootProof`; axioms propext, Classical.choice, Quot.sound, also for `ifMeasure`, `ifRanked`, `seqOneStrict`.

| Statement | Content | Rank assumed |
|---|---|---|
| `Coverage` | an address denotes at most one ordinal; the ordinals with an address are those below the rank | yes |
| `EarlierProgram` | the comparison by rows is primitive recursive | no |
| `CalmRight` | it is right if all tapes under rule 4 that are reached are stable ("calm") | yes |
| `CalmTest`, `CalmFinite` | a primitive recursive test for "calm"; stable tapes are calm; calm exactly if finitely many unstable tapes are reached | no |
| `OneAddress` | a primitive recursive program accepts exactly one address for each ordinal below the rank of a calm root | yes |
| `CommonStart` | the comparison is right after a common beginning that leads to a stable tape | yes |
| `ChainRoots` | tapes reached from the chain are valid, stable, have a rank, and the comparison is right | no |
| `NotNeeded`, `SixFails`, `Examples` | explicit tapes with their ranks (ω and n; ω; 4) | no |
| `FewRows`, `FiveRows` | at most four rows; at most five rows | yes |
| `LeastFail` | the least number of rows with a wrong answer is five or six; five exactly if `rootFive 3` or `rootFive 4` has a rank | no |
| `CarefulProgram` | the second comparison is computable | no |
| `CarefulSound` | it is never wrong | yes |
| `CarefulAnswers` | it answers at every calm root that has a rank, and at `rootSix` | yes; no for `rootSix` |

An example for each hypothesis: `Examples` (four rows, rank 4, calm, not stable: for `Coverage`, `CalmRight`, `OneAddress`, `FewRows`, `FiveRows`, `CarefulSound`, `CarefulAnswers`), `ChainRoots` (also for `CommonStart`, with the empty beginning),
`NotNeeded` and `SixFails` (ranked and not calm).

A rank is known for: all tapes reached from the chain, all tapes of the classes (section 4 of the exposition, for `OrdA` `Plain.PlainMain.ClassRanked`), and the explicit tapes above. For all valid tapes it is not known; under a normal measure
it is [`ranked_of_normalMeasure`].

New beside the translation: `ncmp` is computable (`c_ncmp`); the library had no such statement. Nothing new on ranks, tests or comparisons.

## 3. Left out

`fit_iff` (the exact condition), `sound_compare` and `sound_not_needed` (the weaker condition), `least_five_rank` (five rows under an elementary embedding of a V_λ), `limR_compare`; that the accepted addresses in the order of `earlier` are
isomorphic to the rank (`Tried.iso`; it follows from `CalmRight` and `OneAddress`).

## 4. For START-HERE.md

`scratch/Check.lean` is the check of `definitions-3` with the fourth theorem.
