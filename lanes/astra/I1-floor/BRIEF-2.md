Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R794.md` and `A-R795.md`, your
`lanes/astra/I1-floor/REPORT-1.md`, and the two other lanes' ninth reports
(`lanes/astra/I1-completion/REPORT-9.md`, `lanes/astra/I1-wide/REPORT-9.md`;
read the results and statement sections, and open their Lean only where you
use it). You are on branch `work/i1-recovery-20261212`. Your lane directories
are `lanes/astra/I1-floor/` and `lean/LogicUnity/Lanes/AstraA9/` (add new
files). Three lanes share this checkout: leave commits and pushes to the
integrating collaborator, compile your own modules with `lean`, never a bare
`lake build`, and import the other lanes' modules freely without editing
them. Write this run's report to `lanes/astra/I1-floor/REPORT-2.md` and keep
it current. Python probes with `blp.py` are welcome.

# Lane I1-floor, second run: `SmallClosure`, clause by clause

`bo_iff_small : Ranked Named.bo ↔ SmallClosure`. `SmallClosure` has four
clauses, one per constructor of `Line`: entry, pair, root, node.

1. **Split it.** State `SmallClosure ↔ EntryClosure ∧ PairClosure ∧
   RootClosure ∧ NodeClosure` with each clause over `Book P`, ranked `P`,
   and the exact M child from run 1.
2. **Close what existing theorems already give.** For each clause, check
   whether it follows from results already proved:
   - the completion lane's run 9 elimination of head-zero, cut-2 transients
     (`from_two`, `cap_face`, `Assignment.action`, `reduce`,
     `two_remainder`), for the pair clause and its cap;
   - the wide lane's run 7–9 results on five- and six-entry rows
     (`three_jump_light`, `Stationary.paid`, `bounded_cuts`,
     `relative_cuts`), for the root and node clauses;
   - the main thread's `RawPairWords` / `RawPairEncoding`
     (`pair_patterns_ranked`) and `RawShortRanked`, for the entry clause and
     for books whose rows are all short;
   - `RawUnderExact.ranked_iff_child` and `under_ranked` wherever a child
     or a prefix must be ranked.
   A clause that follows is a theorem; one that does not gets the exact
   missing hypothesis, restated in the vocabulary of `Book` and `Live`.
3. **Then your own conjecture**: the pair and its completed frame as one
   operation, with the simulation for the tail after the entry.

Which clauses can occur with unbounded nesting depth, and which are
genuinely recursive (their M child contains rows whose own closure is the
same clause over a longer book)? Say so explicitly: the eventual descent
has to be on something, and the grammar's `Live` sets are the candidate.

Target: `SmallClosure`, hence `Ranked Named.bo`. Failing that, the smallest
exact conjunction of clauses still open.
