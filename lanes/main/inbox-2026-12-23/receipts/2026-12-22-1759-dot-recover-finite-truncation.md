# RECOVER — uniform finite truncated action representatives
2026-12-22 17:59 CST; same active claim.

Lean-checked general pumping lemma: DotRecoverFullOrbitFiniteBound.global_bound. For a finite family of monotone inflationary maps, assume once any map moves a point its Nth iterate from that point exceeds the common cap. Any word in the family is matched by a word of length at most |K|N at the inclusive cap, uniformly on ALL input points (including overflow). Delete the first occurrence of a map used >N times: if it fixes the intermediate point, deletion changes nothing; if it moves it, the remaining N occurrences alone force both paths to overflow. This is a global truncated-map equality, not a selected finite tuple. The pointwise active-word bound is |K|(N−1).

Application to actual compiler words is being formalized: factor each mixed word as a composition of pure Laver terms, replace pure factors by representatives in a finite higher table via MatchAt, and use cofinality of critical iterates of every pure term to get a uniform pumping bound from the named cap. This makes a finite family of candidate truncated maps available for each cap, and reduces the remaining one-point invariant to the ordered types of a finite bounded action. It does NOT show that the actual order types coincide across movers, nor that all formal finite types are realized. The next aim is a universal type classification or structural obstruction, not a sweep of individual tables.

Absolute Lean receipts:
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitFiniteBound.lean:44:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.iterate_mono_index`:
  Mono
  [DecidableEq K]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit Mono [DecidableEq K] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitFiniteBound.lean:62:52: warning: This simp argument is unused:
  List.count_cons

Hint: Omit it from the simp argument list.
  simp [L̵i̵s̵t̵.̵c̵o̵u̵n̵t̵_̵c̵o̵n̵s̵,̵H]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitFiniteBound.lean:83:52: warning: This simp argument is unused:
  List.count_cons

Hint: Omit it from the simp argument list.
  simp [L̵i̵s̵t̵.̵c̵o̵u̵n̵t̵_̵c̵o̵n̵s̵,̵E]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitFiniteBound.lean:131:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.run_mono`:
  [DecidableEq K]
  [Fintype K]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq K] [Fintype K] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitFiniteBound.lean:183:6: warning: `push_neg` has been deprecated. Prefer using `push Not` instead.
If you'd rather continue using `push_neg` in your project, you can implement it as follows:
```
open Lean.Parser.Tactic in
macro "push_neg" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| push $cfg:optConfig Not $[$loc]?)
```
'LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.erase_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.global_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.reduce' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.count_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound.length_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
