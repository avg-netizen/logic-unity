import LogicUnity.CrossRepo.RoadCrossRootBackBlocksCls
/-! Sort.lean: the valid tapes over the stem with linked rows, by what brings them in. A program, not proved. Argument: number of rows of the tape. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def leafU (U : T) : Bool := Wide.leafBF U || wideKB U
def stub' (j : ℕ) : List ℕ × ℕ := ([3,4,j,j+1],1)
def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"
def lf (c d : ℕ) (V : T) : T := LogicUnity.CrossRepo.BOPath.Above.liftAt c d V
/-- Rule 5 from S A V to S A V' ; the same after every longer U that begins with A (up to two more rows)? -/
def _root_.main (_ : List String) : IO Unit := do
  let mut pairs := 0; let mut good := 0; let mut bad := 0; let mut other := 0; let mut tab : Std.HashMap String ℕ := {}
  for A in (([st].flatMap ext) ++ ([st].flatMap ext).flatMap ext) do
    if !(stableOK A && (A.drop 3).all formOK) then continue
    let a := A.length + 1
    for P in ([A].flatMap ext) ++ ([A].flatMap ext).flatMap ext do
      if !(stableOK P && decide (Raw.case P = .M) && (P.drop 3).all formOK) then continue
      let V := P.drop A.length
      match childOf P with
      | none => pure ()
      | some Q =>
        if Q.take A.length ≠ A ∨ Q.length ≤ A.length then continue
        let V' := Q.drop A.length
        pairs := pairs + 1
        let r := P.getLast?.getD ([],0)
        let e (k : ℕ) : ℕ := r.1.reverse.getD k 0
        let key := if e (r.2+1) < a ∧ a ≤ e r.2 then "across the end of A," else "not across,"
        for U in ([A].flatMap ext) ++ ([A].flatMap ext).flatMap ext do
          if !(stableOK U && (U.drop 3).all formOK) then continue
          let d := U.length - A.length
          let P2 := U ++ lf a d V
          if !(OmegaLinedSeeds.patternSyntax P2) then other := other+1
          else if childOf P2 = some (U ++ lf a d V') then
            good := good + 1
            tab := tab.insert (key ++ " same") (tab.getD (key ++ " same") 0 + 1)
          else
            bad := bad + 1
            tab := tab.insert (key ++ " differs") (tab.getD (key ++ " differs") 0 + 1)
            if false then IO.println s!"A {sh A} | V {sh (st++V)} | V' {sh (st++V')} | U {sh U} | stable {stableOK P2}"
  IO.println s!"pairs {pairs}, same after U {good}, not the same {bad}, not valid {other}"
  for x in tab.toList do IO.println s!"{x.1}: {x.2}"
