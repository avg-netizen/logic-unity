# CROSS-ROOT: executable low-bridge operator, transfinite unstable test

Grade: Lean checked. DotCrossRootLowBridgeCompiler.lean, DotCrossRootLowBridgeRun.lean standalone absolute inbox paths, exit 0. The two earlier dependencies Moves and Macro checked in memo 2227.

bridgeNameAt identifies the two exact low-cut bridge shapes and a literal affine donor split from the tape itself. It independently completes the old prefix and donor, verifies the dynamic InternalTree certificate on the completed donor, recursively names those components, and performs only two doubling additions and one prefix addition. It does not materialize the bridge's five physical M outputs. Soundness and settling proved, and bridgeSupply/nameBridgeWith/compareBridgeWith extend the dynamic sum+omega language by this operator at arbitrary finite recursive nesting. Soundness under Low and totality on BridgeLevel with a sound settling base clause. No claim that every low-cut caller or every valid tape satisfies this class.

Actual execution on unstable prefix H=base++[root3,bridgeRow4], which is not stable, and donor D=[root3,nodeRow3 4]. Independently verified completed H has rank ω^ω (the completion's two M moves reach the clear chain of three native node rows), completed donor rank ω. The bridge at H.length+1 has exact rank ω^ω+ω·4. Both direct bridgeNameAt and full nameBridgeWith execute true at fuel16; its totality theorem is checked. R1Calculator confirms ω endpoint ω+1 and excludes ω+2; ω^ω endpoint ω^ω+ω+1 and excludes its successor; expected bridge endpoint ω^ω+ω·4+1, excludes its successor. All interval checks are by decide. The example illustrates actual transfinite rank and canonicalization, not a finite enumeration.

The general low-cut migration problem remains. A next mechanism: the success/failure of low-cut copies itself should be independent of arbitrary affine prefix insertion, since missing pins below cutLo=1 or2 are already inspected in the corresponding base donor row. Unlike a high cut, the successful output should factor as the old physical copy with a second insertion: the newly inserted prefix shadow. This is a structural lead, not yet a theorem.

Axiom output:
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootLowBridgeCompiler.lean:23:2: warning: try 'simp' instead of 'simpa'

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeSupply_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeSupply_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.nameBridgeWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.compareBridgeWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeNameAt_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridge_rank_canon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridge_parts_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.addQuad_settles' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridge.bridgeNameAt_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootLowBridgeRun.lean:52:74: warning: try 'simp' instead of 'simpa'

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.canonH_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.canonH_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.canonH_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
true
true
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.P_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.P_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.H_unstable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.P_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.P_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.P_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowBridgeRun.omega_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
