# I1 · RANK (W) · fourth-row replay at test 7

27 December 2026 · Components 4, 6 and 8 · Codex via DeskConnect

## Results

In the notation of CodexThirdEntryInlet, write the three names of a site as h < b < c. A donor S begins at c and ends just before i. The receiver contains a root at i, then a word w ending just before n. The six-entry instruction is (h,b,c,i,n,n+1)/2. Its successful copy fixes names below h, sends h to c and b to i, and translates the interval starting at c to the interval starting at n.

* **Arbitrary intervening word.** For any word w satisfying the existing Good hypothesis, replay holds for any nonempty sequence of pairs (h,b,k,k+1)/1, and for the larger class Bundle defined below.
* **Closing root.** With w empty, the donor can also contain a closing root between a first bundle and an optional second bundle. The position of this root and the length of the tail are independent.
* **Actual tapes.** Beginning with the first row, take k+1 of the pairs at (0,1,2), optionally append the root (0,1,2,l,l+1)/2 and m further pairs, then append the root at i and (0,1,2,i,i+1,i+2)/2. These tapes have ranks, including after j further iterations of CodexWidthBridge.narrow. All of k, m and j are arbitrary natural numbers. No assumed solution of test 7 enters this assertion.

## Proof

A bundle at k starts with the pair at k. Two consecutive bundles may be concatenated. A nonempty bundle T may also be followed by a whole Block from the incoming world, aimed at k and based at k+|T|. The construction is inductive, so this attachment can occur at any depth.

Let f be the copy map. On every suffix starting at k ≥ c it is a translation. It induces a morphism of the incoming world because it fixes all names below h. The image of a pair is the receiver's ordinary pair (c,i,f(k),f(k)+1)/1. By induction the image of a bundle has both of the repeatability properties in CodexThirdEntryBoth. Concatenation uses Both.join. For an attachment first transport the entire incoming block by f, then project it to the receiving location by loc_prior, and apply Both.block. The equality f(k+|T|) = f(k)+|T| supplies the required end address. The plain repeatability certificate appends that image to w. Closing the resulting Good word over the original history gives Replay.

When w is empty, f(c) = i+1. The first image row is the receiver's pair at i+1. The extra donor root is mapped to the exact pin required by Both.seal. This gives a Good word through that pin, and the optional second bundle appends by plain repeatability. This argument explains where the empty-word restriction enters.

For the actual tapes, a fresh pair preserves an anchored history by absorbing the old history into the saved block and applying the seed rule there. This operation commutes with moving the site. Iteration and the existing root_at_saved lemma give both classes of donors at every nested site. On adding the final six-entry row, ready_internal handles deletion. The copying case follows from fourth_call and the replay just proved. Validity and stability follow by lifting the fixed legal one- and two-row extensions of the base. The resulting Supported certificate permits the additional iterations and gives the rank by start_of_nested.


## A width bound for the six-entry tapes

For each of the two families before further narrow extensions, there is a rank α with **α + ω ≤ W₅**. This statement adds a uniform margin below the width-five supremum to rank existence. It does not place the added narrow extensions at the same bound.

The more general lemma low_terminal applies at any width k. Suppose a stable valid tape has a prefix of at least two rows of width ≤ k, followed by one instruction, of any width, with lower cut ≤ 2. In case M or deletion, every rank of the tape is realized at width ≤ k.

For deletion the prefix realizes that rank. For M, every suitable row has an odd number of names greater than three. Its step is at least two and the names are strictly increasing natural numbers. Thus its upper gap name is at least two. The schedule can only move a gap name strictly below the lower cut. No gap can move, so the M output is the plain copy. Each copied row preserves its number of names. Validity, stability and equality of rank pass to this output. This supplies a width-k witness even if the terminal instruction was substantially wider. In the two families the final instruction has lower cut two, its prefix has width five, and the standard width-five addition bound applies.

## What remains

The sufficient condition Residual ranges over valid, stable calls actually in case M, with the prefix at the right address. Every donor name must be at most h, equal to b, or at least c. This follows from copy_rule. Bundles are excluded, and when w is empty the root-closed class is also excluded. The proof uses the deletion argument from CodexThirdEntryPass for nonempty predecessor stacks. Conditional on Residual the remaining argument gives test 7 and hence all stable valid one-row extensions of U₂ and U₃ by CodexWideRanks.ranked_iff_seven.

The universal transfer remains open. In particular, a donor containing a previous six-entry fourth row does not acquire a bundle certificate from these results. The first concrete example to examine is RawInitFourth.book4. Its final row is internal to the donor, so replacing it by its own next call requires a separate argument about the later rows. No value of W₅ or finite-width cofinality conclusion is asserted.

## Verification and placement

`CodexSevenFrontier.lean` belongs in `lean/LogicUnity/CrossRepo/`. It imports only existing project modules. The namespace ends in `Anchored.LinkFrame.ThirdEntry.Inlet.Seven`. The reduction after live_replay follows the existing CodexThirdEntryPass argument with the restricted hypothesis. The unconditional entry points are replay_bundle, replay_sealed, capped_runs, capped_closed, low_terminal, runs_bound and closed_bound. The conditional entry points are seven_of_live and all_of_live.

The file passed the project's Lean checker on 27 December 2026. Its printed axiom dependencies are propext, Classical.choice and Quot.sound. The live-call condition is an explicit premise of the two conditional theorems.

