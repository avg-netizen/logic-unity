import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeQiCompletion
import LogicUnity.CrossRepo.JointPinsFullCriticalDeck
import LogicUnity.CrossRepo.AppFiniteCriticalAction
namespace WitnessProbe
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw
open RealizeTapeRecognition RealizeTapeMinimum RealizeTapePointwise

def P : Pat := RealizeQiCompletion.middle
def Q : Pat := RealizeQiCompletion.output

/-- all increasing lists of the given length with entries ≤ n passing the prefix test -/
def grow (R : Pat) (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | i+1 => (grow R n i).flatMap fun xs =>
      ((List.range (n+1)).filter fun c => match xs.getLast? with | none => true | some l => decide (l < c)).filterMap fun c =>
        if localCheck R (xs ++ [c]) then some (xs ++ [c]) else none

def charts (R : Pat) (n : ℕ) : List (List ℕ) := (grow R n (R.length+2)).filter (check R)

def below (ys xs : List ℕ) : Bool := (List.zipWith (fun a b => decide (a ≤ b)) ys xs).all id
def minimal (L : List (List ℕ)) : List (List ℕ) := L.filter fun x => L.all fun y => !(below y x) || y == x

#eval (P, P.length, Q, Q.length)
#eval RealizeQiTrace.requests P 3
#eval (charts P 8).length
#eval minimal (charts P 8)
end WitnessProbe
