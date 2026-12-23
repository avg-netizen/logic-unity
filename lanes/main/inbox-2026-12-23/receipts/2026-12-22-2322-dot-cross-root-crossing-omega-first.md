# CROSS-ROOT: exact genuine crossing-copy omega calibration (first tranche)
Grade: Lean-checked, six modules checked standalone at absolute inbox paths, not yet filed in repo. This resolves the stated mstar obstacle uniformly and gives a different rank coordinate. The claim remains active for executable reading and broader completion transport.

Let H be a valid stable host, a=length(H)+1, and let close(H) append the native leaves at a,a+1 and the real suitable row ([0,1,2,a,a+1,a+2,a+3],3). Its cut is exactly 2, and it copies all of H starting at row 2. Its actual M child is shadow(H,H), where shadow(H,P) appends two native leaves to H and then translates every address of P.drop 1 by a. The literal copy operation commutes with this full translation for every successful or blocked copy starting at row 2 or later, including any number of replica seams. The translated source remains valid and (if source and host are stable) stable. A native source successor OR limit, after translation, makes a single actual M copy to a native successor. This is why native rank alone is not the right summary.

Define Flat(P,k) by charging one for every native node (successor or limit interpreted as a peel), and following each genuine nonnative M with cut >=2 and stable copied child. It is not actual native rank in general. Lean proves:
* Flat(P,k) and Flat(H,n) imply Flat(shadow(H,P),n+k+3).
* If H has actual rank x and is valid stable and Flat(P,k), actual rank(shadow(H,P)) = x+k+3. No ordinal restriction on x.
* Flat(H,k) implies Flat(close(H),2k+3); actual rank(close(H)) = x+k+3 when rank(H)=x.
* n iterations of close over arbitrary ranked Flat(H,k) have flat count (k+3)2^n-3 and actual rank x+(k+3)(2^n-1). This is a proof for all n of the actual replica tapes, not a finite run.
* The literal native omega pointer from the end of one close to the start of its appended block, over any such H, has rank x+omega (dyadic child counts cofinal).
* The roadmap's exact mstar witness equals this omega pointer over base. Thus mstar has rank omega, and n copies of its actual body have rank 3(2^n-1), resolving the earlier sample sequence 3,9,45,765 without assuming an additive law. Numerical endpoint checks and executable naming are in the next tranche.

Dependencies in order: DotCrossRootCrossingOmega{Shadow,Copy,Native,Flat,Close,Iter}.lean. The stable-copied-child restriction on Flat is explicit; this does not solve global limit comparison, let alone unrestricted I-1. Follow-up: prove completion transport to remove that restriction, and name the two-coordinate law.

### . (exit 0)
\`\`\`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaShadow.lean:90:23: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaShadow.lean:90:41: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### copy (exit 0)
\`\`\`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaCopy.lean:42:20: warning: This simp argument is unused:
  List.idxOf_cons

Hint: Omit it from the simp argument list.
  simp ̵[̵L̵i̵s̵t̵.̵i̵d̵x̵O̵f̵_̵c̵o̵n̵s̵]̵

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaCopy.lean:46:12: warning: This simp argument is unused:
  List.idxOf_cons

Hint: Omit it from the simp argument list.
  simp [̵L̵i̵s̵t̵.̵i̵d̵x̵O̵f̵_̵c̵o̵n̵s̵,̵n̵,̵m̵,̵i̵h̵]̵[̲n̲,̲ ̲m̲,̲ ̲i̲h̲]̲

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaCopy.lean:46:30: warning: This simp argument is unused:
  m

Hint: Omit it from the simp argument list.
  simp [List.idxOf_cons, ̲n,m̵,̵ ̲ih]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_copied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_M_of_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### native (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_node_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.base_shadow_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### flat (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.flat_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
\`\`\`

### close (exit 0)
\`\`\`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaClose.lean:23:101: warning: This simp argument is unused:
  show 2 ≤ a by omega

Hint: Omit it from the simp argument list.
  simp [̵c̵l̵o̵s̵e̵R̵o̵w̵,̵I̵n̵c̵r̵e̵a̵s̵i̵n̵g̵,̵L̵i̵s̵t̵.̵p̵a̵i̵r̵w̵i̵s̵e̵_̵c̵o̵n̵s̵,̵s̵h̵o̵w̵ ̵0̵<̵a̵[̲c̲l̲o̲s̲e̲R̲o̲w̲,̲ ̲I̲n̲c̲r̲e̲a̲s̲i̲n̲g̲,̲ ̲L̲i̲s̲t̲.̲p̲a̲i̲r̲w̲i̲s̲e̲_̲c̲o̲n̲s̲,̲ ̲s̲h̲o̲w̲ ̲0̲ ̲<̲ ̲a̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵1̵<̵a̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲1̲ ̲<̲ ̲a̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵2̵<̵a̵o̲m̲e̲g̲a̲,̲
  ̲ ̲ ̲ ̲ ̲s̲h̲o̲w̲ ̲2̲ ̲<̲ ̲a̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵2̵≤̵a̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲0̲ ̲<̲ ̲a̲ ̲+̲ ̲1̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵0̵<̵a̵+̵1̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲1̲ ̲<̲ ̲a̲ ̲+̲ ̲1̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵1̵<̵a̵+̵1̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲2̲ ̲<̲ ̲a̲ ̲+̲ ̲1̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵2̵<̵a̵+̵1̵o̲m̲e̲g̲a̲,̲
  ̲ ̲ ̲ ̲ ̲s̲h̲o̲w̲ ̲0̲ ̲<̲ ̲a̲ ̲+̲ ̲2̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵0̵<̵a̵+̵2̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲1̲ ̲<̲ ̲a̲ ̲+̲ ̲2̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵1̵<̵a̵+̵2̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲2̲ ̲<̲ ̲a̲ ̲+̲ ̲2̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵2̵<̵a̵+̵2̵o̲m̲e̲g̲a̲,̲
  ̲ ̲ ̲ ̲ ̲s̲h̲o̲w̲ ̲0̲ ̲<̲ ̲a̲ ̲+̲ ̲3̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵0̵<̵a̵+̵3̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲1̲ ̲<̲ ̲a̲ ̲+̲ ̲3̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵1̵<̵a̵+̵3̵o̲m̲e̲g̲a̲,̲ ̲s̲h̲o̲w̲ ̲2̲ ̲<̲ ̲a̲ ̲+̲ ̲3̲ by o̵m̵e̵g̵a̵,̵s̵h̵o̵w̵ ̵2̵<̵a̵+̵3̵ ̵b̵y̵ ̵omega]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaClose.lean:24:2: warning: 'all_goals omega' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaClose.lean:24:12: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaClose.lean:96:27: warning: This simp argument is unused:
  List.length_drop

Hint: Omit it from the simp argument list.
  simp [̵L̵i̵s̵t̵.̵l̵e̵n̵g̵t̵h̵_̵t̵a̵k̵e̵,̵L̵i̵s̵t̵.̵l̵e̵n̵g̵t̵h̵_̵d̵r̵o̵p̵,̵N̵a̵t̵.̵m̵i̵n̵_̵e̵q̵_̵l̵e̵f̵t̵[̲L̲i̲s̲t̲.̲l̲e̲n̲g̲t̲h̲_̲t̲a̲k̲e̲,̲ ̲N̲a̲t̲.̲m̲i̲n̲_̲e̲q̲_̲l̲e̲f̲t̲ (by omega : 1̵≤̵H̵.̵l̵e̵n̵g̵t̵h̵)̵,̵o̵f̵f̵]̵1̲ ̲≤̲ ̲H̲.̲l̲e̲n̲g̲t̲h̲)̲,̲ ̲o̲f̲f̲]̲ at b' ⊢

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.close_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.close_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.flat_close' depends on axioms: [propext, Classical.choice, Quot.sound]
\`\`\`

### iter (exit 0)
\`\`\`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaIter.lean:55:28: warning: This simp argument is unused:
  Nat.mul_assoc

Hint: Omit it from the simp argument list.
  simp only [̵c̵o̵u̵n̵t̵,̵p̵o̵w̵_̵s̵u̵c̵c̵,̵N̵a̵t̵.̵m̵u̵l̵_̵a̵s̵s̵o̵c̵]̵[̲c̲o̲u̲n̲t̲,̲ ̲p̲o̲w̲_̲s̲u̲c̲c̲]̲

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaIter.lean:116:12: warning: This simp argument is unused:
  List.take_left

Hint: Omit it from the simp argument list.
  simp [̵o̵f̵f̵,̵L̵i̵s̵t̵.̵t̵a̵k̵e̵_̵l̵e̵f̵t̵,̵L̵i̵s̵t̵.̵d̵r̵o̵p̵_̵l̵e̵f̵t̵]̵[̲o̲f̲f̲,̲ ̲L̲i̲s̲t̲.̲d̲r̲o̲p̲_̲l̲e̲f̲t̲]̲

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingOmegaIter.lean:116:27: warning: This simp argument is unused:
  List.drop_left

Hint: Omit it from the simp argument list.
  simp [̵o̵f̵f̵,̵L̵i̵s̵t̵.̵t̵a̵k̵e̵_̵l̵e̵f̵t̵,̵L̵i̵s̵t̵.̵d̵r̵o̵p̵_̵l̵e̵f̵t̵]̵[̲o̲f̲f̲,̲ ̲L̲i̲s̲t̲.̲t̲a̲k̲e̲_̲l̲e̲f̲t̲]̲

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.iter_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.crossingOmega_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.mstar_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.mstar_child_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`
