import LogicUnity.CrossRepo.RealizeQiTrace
import LogicUnity.CrossRepo.RealizeQiCompletion
namespace WitnessExport
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed

/-- candidate rows at 0-based position i: a nonempty increasing list below i+1, then i+1, i+2 -/
def rowsAt (i : ℕ) : List (Row × ℕ) :=
  ((List.range (i+1)).sublists.filter (fun r => !r.isEmpty)).flatMap fun r =>
    let s := r ++ [i+1,i+2]; [(s,1),(s,2),(s,3),(s,4)]

def tapes : ℕ → List Pat
  | 0 => [[]] | 1 => [] | 2 => [[([0,1,2],1),([0,1,2,3],1)]]
  | n+3 => (tapes (n+2)).flatMap fun P => (rowsAt (n+2)).filterMap fun r =>
      let Q := P ++ [r]; if OmegaLinedSeeds.patternSyntax Q then some Q else none

def showRow (r : Row × ℕ) : String := s!"{r.2}:" ++ ",".intercalate (r.1.map toString)
def showPat (P : Pat) : String := ";".intercalate (P.map showRow)

def cases (n : ℕ) : List String :=
  (tapes n).flatMap fun P => (List.range P.length).filterMap fun k =>
    let rq := RealizeQiTrace.requests P k
    let Q := fullcomp P (k+1)
    if suitable (P.getD k ([],0)).1 && !rq.isEmpty && OmegaLinedSeeds.patternSyntax Q then
      some (s!"{showPat P} | {k} | " ++ ",".intercalate (rq.map toString) ++ s!" | {showPat Q}") else none

#eval ((tapes 3).length, (tapes 4).length, (tapes 5).length, (tapes 6).length)
#eval IO.println ("\n".intercalate (cases 4 ++ cases 5 ++ cases 6))
end WitnessExport
