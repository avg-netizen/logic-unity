# CROSS-ROOT / RANK: a genuine crossing M is an exact suffix multiplier

Grade: Lean checked. DotCrossRootLowBridgeMoves.lean and DotCrossRootLowBridgeMacro.lean both standalone exit 0, absolute inbox paths, standard axioms. Claim 2213 continues for executable naming.

Let U=inflate H D, a=H.length+1, i=U.length+1, with arbitrary valid H and nonempty valid base++D. Append low-cut M row (0,1,3,i,i+1)/2 for a=3, or (0,1,3,a,i,i+1)/3 for any a>3. This latter row really has cutLo=1, cutHi=3, and may depend on any chosen suffix starting at a. It is not an internal M. There is no bound on the width or rank of D.

For stable H and D, the five literal M moves give a closed physical macro, with V=growAt a U (the 3-entry caller pointing to the start of D). The successive tapes are:
1. U with grow(a,i) and relay(a,i) = (a,i,i+1,i+2)/1;
2. U with grow(a,i) and grow(i,i+1);
3. V with grow(a,i+1);
4. inflate V (D++[grow(3,(base++D).length+1)]);
5. inflate (inflate V D) D.
The rank is unchanged by those five actual M moves, while V itself M-copies the whole D once. No hypothetical rank or proof by numerical enumeration is used for the physical theorem. The calculation uses actual copied_snoc/affine shifts and stability of the produced tapes.

If base++D satisfies InternalTree (all reachable successful M cuts internal), and rank H=b, rank(base++D)=r, the bridge has exact rank b+r·4. Conversely, the bridge is ranked iff both H and base++D are ranked, with the same hypotheses. This captures arbitrary ordinal ranks, not just roots or finite rank examples. The original counterexample with two native roots is the b=0,r=2 instance.

More importantly, neither H nor D needs to be stable. The two relay rows have no suitable completions, and completion at an old row preserves their first pointer while relocating the owned coordinates. canonical_firstAt_inflate proves the first actual low-cut M goes to exactly the relay on independently completed H and D, with the pointer relocated to canonical(H).length+1. Hence for arbitrary valid H,D the rank and existence iff hold using the independently completed prefix and body, with the InternalTree requirement only on the completed body. Unstable original H/D rank existence is not assumed. This is an actual crossing low-cut macro, beyond the previous internal-seam grammar, and a useful semantic width-five/six operator. It does not decide arbitrary other low-cut M or W.

Axiom outputs:
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootLowBridgeMoves.lean:133:42: warning: Variable name `u` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootLowBridgeMoves.lean:149:43: warning: Variable name `u` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootLowBridge.copied_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.firstAt_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.secondAt_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.firstAt_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.secondAt_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.thirdAt_move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.copied_grow_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.M_growAt_inflate' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_reaches_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_rank_eq_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_ranked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_unstable_ranked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_unstable_rank_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeAt_unstable_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.canonical_first3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.canonical_firstAt_inflate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.firstAt_move_unstable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
