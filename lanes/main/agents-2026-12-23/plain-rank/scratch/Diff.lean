import Plain
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.OmegaLinedSeeds LogicUnity.CrossRepo.CheckedRawCallOrder
def subs (n : ℕ) : List (List ℕ) := (List.range n).foldr (fun x L => L.map (x :: ·) ++ L) [[]]
def rk (f : Plain.Tape → ℕ) (c : Plain.Tape → Option Plain.Tape) : ℕ → Plain.Tape → ℕ → Option (ℕ × ℕ)
 | 0, _, _ => none
 | n+1, P, s => match f P with
   | 1 => some (0, s)
   | 3 => (rk f c n P.dropLast (s+1)).map fun r => (r.1+1, r.2)
   | 4 => none
   | _ => (c P).bind fun Q => rk f c n Q (s+1)
def kd (P : Plain.Tape) : ℕ := match Raw.case P with | .zero => 1 | .del => 2 | .successor => 3 | .limit => 4 | .M => 5
def cands : List Plain.Tape := (subs 6).flatMap fun s => [1,2,3].map fun l => Plain.two ++ [(s,l)]
def c2 : List Plain.Tape := (subs 7).flatMap fun s => [1,2,3].map fun l => Plain.two ++ [([0,1,2,3,4],2),(s,l)]
def dif (P : Plain.Tape) := (rk Plain.rule (Plain.call · 0) 40 P 0, rk kd (rawStep · 0) 40 P 0)
#eval (cands.filter fun P => (dif P).1 != (dif P).2 && (dif P).1.isSome && (dif P).2.isSome).map fun P => (P.drop 2, dif P)
#eval (c2.filter fun P => ((dif P).1.map (·.1)) != ((dif P).2.map (·.1)) && (dif P).1.isSome && (dif P).2.isSome).map fun P => (P.drop 3, dif P)
def ext (P : Plain.Tape) : List Plain.Tape := ((subs (P.length+1)).flatMap fun s => [1,2,3,4].map fun l => P ++ [(s++[P.length+1,P.length+2],l)]).filter patternSyntax
def all4 := (ext Plain.two).flatMap ext
#eval all4.length
def all5 := all4.flatMap ext
#eval all5.length
#eval ((all4 ++ all5).filter fun P => (List.range 2).any fun i => Plain.call P i != rawStep P i).length
