# Lane R-roadmap: sweep of the open problems and a refined roadmap (opened 2026-12-17)

You are a research collaborator, not a checker. Claude is doing the same sweep in parallel and
independently. Afterwards each of us will read the other's report, object, and settle one common
roadmap. So form your own judgement first, and say where the standing view of this repository is wrong.

## What the user asked for

1. Sweep the listed problems for targets to prune.
2. Construct a refined roadmap to the **full programme**.
3. Add intermediate targets nobody here has proposed yet, where they present themselves once you step
   back and consider the problem and the progress so far.

"The full programme" is Carlson's general I-1 as defined in `I1-PROGRAMME.md` sections 1 to 4, together
with Track A of `CHARTER.md`. It is not the Lean predicate `general_i1`. Candidate A (Qi's basic Laver
patterns) is the user's current focus for as long as it makes progress. If you think it should be demoted,
reframed, or complemented, argue that openly.

## What exists

Repository root: `/home/other/storage/projects/palace2/projects/logic-unity` (your working directory is
the lane directory under it). Orientation, in a sensible order:

- `I1-PROGRAMME.md`, `I1-FRONTIER.md` (the SHELVED block at the top is a user decision), `CHARTER.md`
- `tracks/A-reflection-algebra/PROGRAMME.md`, `CONJECTURES.md`, `BRIDGES.md`
- `tracks/A-reflection-algebra/notes/I1-STEERING-FABLE-2026-12-15.md` (especially its section 0 and the risks)
- `tracks/A-reflection-algebra/notes/A-R*.md` (1,417 notes; the recent ones are A-R1083 to A-R1417) and `I1-*.md`
- work lists: `/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/{ACTIVE-LANES,CONTINUE}.md`, unfiled
  recent deliveries in the same folder, and `supervisor/runtime/STEERING.md`
- Lean: `lean/LogicUnity/` (read the statements behind a claim when the claim carries weight for you)
- sources: `sources/`, and the Carlson and Wilken texts under
  `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/{timothy-j-carlson,gunnar-wilken}/text/`

These are places to look, not a checklist.

## The question behind the sweep

A target survives if some component of the programme needs it and nothing already supplies that need.
"Open" is not a reason. Two targets were just shelved because this question had not been asked: the need had
been met another way, and the item stayed on the lists as open.

Useful angles, if you find them useful: what the finished programme would consist of, stated so that one
could recognize it; which of the present results are on a path to that and which are not; which assumption
of the present approach is most likely to be false; which single results would change the plan most, whichever
way they came out; where two components are secretly one problem; what is missing between the levels already
reached (pure R₂ and Qi's patterns) and the large-cardinal levels the programme names; whether the
notations here measure what they are supposed to measure.

## Standards

- Grade each claim: Lean-checked here, read in a source (name it and the place), hand argument, conjecture.
- For each roadmap target give: the precise statement as far as it can be made precise, the component that needs
  it, what would count as settling it either way, what it depends on, and what it would unlock.
- For each pruned or parked target give the reason in one or two sentences, and what would reopen it.
- Prefer general laws to case lists. Computation is fine when it has a definite question and a stopping point.
- Say plainly where you are guessing.
- If a short proof or refutation would settle whether a target belongs on the roadmap, do it. You may
  build Lean against the repository.

## Output

Write `REPORT.md` in this directory, and any working files beside it. Do not edit files outside this directory, and
make no commits. Put your main recommendations first. Finish with the points on which you expect Claude
to disagree, and why you hold them.
