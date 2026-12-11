import LogicUnity.Lanes.AstraC2.Components

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2

/-- Three marked cuts at a fixed digit, with the marker-free contexts exposed. -/
structure ObservableCutData {d : ℕ} (I : MatrixInterp (d+1)) (s : Sym) where
  p : Fin 3 → List Sym
  x : Fin 3 → List Sym
  y : Fin 3 → List Sym
  prefix_shape (i : Fin 3) : ∃ w, (∀ a ∈ w, IsDigit a) ∧ p i = [.lmark] ++ w
  x_shape (i : Fin 3) : ∃ w, (∀ a ∈ w, IsDigit a) ∧ x i = w ++ [.rmark]
  y_shape (i : Fin 3) : ∃ w, (∀ a ∈ w, IsDigit a) ∧ y i = w ++ [.rmark]
  sep (i j : Fin 3) :
    let gap := I.eval ((p i ++ [s]) ++ x j) 0 (Fin.last (d+1)) -
      I.eval ((p i ++ [s]) ++ y j) 0 (Fin.last (d+1))
    if i = j then 0 < gap else gap ≤ 0

end LogicUnity.Lanes.AstraC4
