import LogicUnity.CrossRepo.JointPinsPairDiagonal

/-!
# A terminating test for return to the translated family

Two kinds of names suffice. A product outside the family returns none.
The finite tests below will show why no name can replace that answer.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
inductive Name where
  | j (n : ℕ)
  | r (n : ℕ)
  deriving DecidableEq, Repr

namespace Name

def cut : Name → ℕ
  | .j i | .r i => i

def jump : Name → ℕ
  | .j _ => 1
  | .r _ => 2

def acts : Name → ℕ → ℕ → Prop
  | .j i, n, m => (n < i ∧ m = n) ∨ (i ≤ n ∧ m = n+1)
  | .r i, n, m => (n < i ∧ m = n) ∨ (n = i ∧ m = i+2) ∨ (i+2 ≤ n ∧ m = n+1)

def prod : Name → Name → Option Name
  | .j i, .j n => if i ≤ n then some (.j (n+1)) else if i = n+1 then some (.r n) else none
  | .j i, .r n => if i ≤ n then some (.r (n+1)) else none
  | .r i, .j n => if i+2 ≤ n then some (.j (n+1)) else none
  | .r i, .r n => if i+2 ≤ n then some (.r (n+1)) else if i = n then some (.j (n+2)) else none

theorem cut_jump {a b : Name} (x : a.cut = b.cut) (y : a.jump = b.jump) : a = b := by
  cases a <;> cases b <;> simp [cut,jump] at x y ⊢ <;> assumption

theorem positive (a : Name) : 0 < a.jump := by cases a <;> simp [jump]

theorem arithmetic {a b c : Name} (h : a.acts b.cut c.cut)
    (u : a.acts (b.cut+b.jump) (c.cut+c.jump)) (l : a.cut ≤ b.cut+b.jump) :
    a.prod b = some c := by
  cases a <;> cases b <;> cases c <;>
    simp [prod,acts,cut,jump] at h u l ⊢
  all_goals try split_ifs
  all_goals try simp
  all_goals omega

theorem hit {a b c : Name} (e : a.prod b = some c) : a.acts b.cut c.cut := by
  cases a <;> cases b <;> simp only [prod] at e <;> split_ifs at e <;>
    cases e <;> simp [acts,cut] <;> omega

end Name


end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.cut_jump
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.arithmetic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Name.hit
