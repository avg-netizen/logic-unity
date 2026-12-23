import LogicUnity.CrossRepo.RoadCrossRootUniqBack
-- all valid tapes with 3 or 4 rows: the answer of `askF` at small depths
open LogicUnity LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def rowsAt (i : ℕ) : List (Row × ℕ) := ((List.range i).sublists.filter (· ≠ [])).flatMap fun s =>
  (List.range 8).filterMap fun l => some (s++[i,i+1],l)
def next (P : Pat) : List Pat := ((rowsAt (P.length+1)).map fun r => P++[r]).filter LogicUnity.CrossRepo.OmegaLinedSeeds.patternSyntax
def three := next base
def four := three.flatMap next
#eval (three.length,four.length)
def ans (k : ℕ) (P : Pat) : String := match askF k P with
  | none => "more" | some none => "no" | some (some _) => if (LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor P).isSome then "note" else "term"
#eval (three.map (ans 9))
#eval ((four.map (ans 9)).foldl (fun (m : List (String×ℕ)) s => match m.lookup s with | some n => (s,n+1)::m.filter (·.1≠s) | none => (s,1)::m) [])
#eval four.filter fun P => ans 9 P = "more"
#eval (three++four).filter fun P => ans 9 P = "term"
