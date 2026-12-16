import LogicUnity.CrossRepo.O9Gain2Replay

/-! Request-owned reading interface for the next action proof. -/
namespace LogicUnity.CrossRepo.O9Gain2
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Cap)
private abbrev O := Ordinal.{0}
abbrev frame (i : Items) : List Cap := [⟨none,i⟩]

inductive A (i : Items) : Items → O → Prop
  | nil : A i .nil 0
  | leaf {k y} : A i k y → A i (.node k .nil) (y+1)
  | move {k j y} : Term.Move (frame i) (some 0) k j → A i j y → A i k y
  | lim {k f y} (n : ℕ) : Term.Lim k f → A i (f n) y → A i k y
  | sup {k y} (v : ℕ → O) : y ≤ ⨆ n, v n → (∀ n, A i k (v n)) → A i k y

#print axioms massStrict
#print axioms Tree.read
#print axioms Tree.w
#print axioms W.weaken
#print axioms replayMove
#print axioms replayLim
end LogicUnity.CrossRepo.O9Gain2
