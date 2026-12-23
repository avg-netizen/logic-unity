import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainFamily

open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for m in [`LogicUnity.CrossRepo.RoadCrossRootMainTrackChain,`LogicUnity.CrossRepo.RoadCrossRootMainTrackChainTypes,`LogicUnity.CrossRepo.RoadCrossRootMainTrackChainMove,`LogicUnity.CrossRepo.RoadCrossRootMainTrackChainDiagram,`LogicUnity.CrossRepo.RoadCrossRootMainTrackChainValue,`LogicUnity.CrossRepo.RoadCrossRootMainTrackChainFamily] do
    let some i := env.getModuleIdx? m | logInfo m!"no module {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n+1
      let a ← Elab.Command.liftCoreM (collectAxioms c)
      if a.any (fun x => x != ``propext && x != ``Classical.choice && x != ``Quot.sound) then bad := bad.push c
  logInfo m!"{n} declarations in the new modules, with other axioms: {bad}"
open LogicUnity.CrossRepo.MainTrack LogicUnity.CrossRepo.MainTrack.Chain Alexander313.Carlson
-- the k marks with `base` and `top`, without blocks: the least copy of a chain of k+2 points whose last pair is in R₂
example (k : ℕ) {c : Pt ℕ → Ordinal.{0}} (h : (full (constant none) (Finset.range k)).CoveringR c) {n : ℕ} (l : n < k) :
    mark n ≤ c (.mark n) := full_least h (a := .mark n) (mem_mark.mpr (Finset.mem_range.mpr l))
-- a covering exists, so `full_least` is not empty
example (D : Diag ℕ) (k : ℕ) : (full D (Finset.range k)).CoveringR (lab id D) :=
  have e := full_iso (D := D) (S := Finset.range k) (g := id) (fun _ _ _ _ l => l)
  ⟨e.2.1,fun x hx y hy => (e.2.2 x hx y hy).1.mp,fun x hx y hy => (e.2.2 x hx y hy).2.mp⟩
#check @two_chain
#check @core_least
#check @core_long_two
#check @one_chain
#check @chained_action
#check @rule_action
#check @chainOrd_frame
#print axioms two_chain
#print axioms chained_action
#print axioms rule_action
#print axioms chainOrd_frame
#print axioms chainOrd_critical
#print axioms chainOrd_inner
