import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.BOPathIndexSubstitution
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

def rd (s : String) : List (List (List ℕ × ℕ) × Bool) := (s.splitOn "\n").filter (· ≠ "") |>.map fun l =>
  let ps := l.splitOn "|"
  ((ps.drop 1).map fun r => let n := (r.splitOn " ").map (·.toNat!); (n.drop 1, n.head!), ps.head! == "1")
#eval show IO Unit from do
  let D : List (List (List ℕ × ℕ) × Bool) := rd (← IO.FS.readFile "dec.txt")
  let ok := D.filter fun (U, b) => (decode (BOPath.Above.Product.epsStep 5) U).isSome == b
  let acc := D.filter fun (U, _) => (decode (BOPath.Above.Product.epsStep 5) U).isSome
  let bd := acc.filter fun (U, _) => (U.drop 3).zipIdx.all fun ((x, m), n) => x.length ≤ 6 && m ≤ 3 && x.all (· ≤ n + 5)
  IO.println s!"{D.length} tapes, same answer {ok.length}, accepted {acc.length}, of these within the bound {bd.length}"
