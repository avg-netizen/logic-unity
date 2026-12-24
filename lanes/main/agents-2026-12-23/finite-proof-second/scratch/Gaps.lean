import LogicUnity.CrossRepo.RoadFiniteProofSec
/-! Checks for the additions marked [3] in PROOF.md. -/
namespace Gaps
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.GeminiFiniteProofS2 LogicUnity.CrossRepo.RoadFiniteProof.Sec

/-- app is nested, like process; it is a fold over the same list of items. -/
theorem app_fold (x t : Script) : app x t = (items t).foldl Script.seq x := by
  induction t generalizing x with
  | nil => rfl
  | say p => rfl
  | seq s t u v => rw [app, items, List.foldl_append, u, v]
  | loop s a u _ =>
    simp only [app, items]
    split
    · rfl
    · exact u x

/-- (SK-APP) -/
theorem sk_app_congr {x y Z W : Script} (h : sk x = sk y) (k : sk Z = sk W) : sk (app x Z) = sk (app y W) := by
  rw [sk_app, sk_app, h, k]

/-- Lemma R′: a recursion with fuel, whose arguments get smaller. -/
def fuelled {X V : Type} (v : V) (h : X → (X → V) → V) : ℕ → X → V
  | 0, _ => v
  | n+1, x => h x (fuelled v h n)

theorem fuel_eq {X V : Type} (v : V) (h : X → (X → V) → V) (size : X → ℕ)
    (local_ : ∀ x f g, (∀ y, size y < size x → f y = g y) → h x f = h x g) :
    ∀ n x m, size x < n → size x < m → fuelled v h n x = fuelled v h m x := by
  intro n
  induction n with
  | zero => intro x m a; omega
  | succ n ih =>
    rintro x (_ | m) a b
    · omega
    exact local_ x _ _ fun y l => ih y m (by omega) (by omega)

theorem fuel_free {X V : Type} (v : V) (h : X → (X → V) → V) (size : X → ℕ)
    (local_ : ∀ x f g, (∀ y, size y < size x → f y = g y) → h x f = h x g) (x : X) :
    fuelled v h (size x + 1) x = h x (fun y => fuelled v h (size y + 1) y) :=
  local_ x _ _ fun y l => fuel_eq v h size local_ _ _ _ l (by omega)

#print axioms app_fold
#print axioms sk_app_congr
#print axioms fuel_free
end Gaps
