import LogicUnity.Lanes.AstraA.Named

/-! Orbit-index bookkeeping independent of forcing. Ordinary composition along a
single critical sequence uses one index shift in each row. Forest triples can
always be placed this way; the full Named prefixes cannot. -/

namespace LogicUnity.CrossRepo.ReflectionOrbitIndex
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA

/-- A row is realized by one common index shift along an increasing orbit. -/
def Affine (n : ℕ → ℕ) (r : Row × ℕ) : Prop :=
  ∃ d, ∀ i a b, r.1[i]? = some a → r.1[i + r.2]? = some b → n b = n a + d

theorem common_prefix_progression {n : ℕ → ℕ}
    (h₁ : Affine n ([0,1,2,3], 1))
    (h₂ : Affine n ([0,1,2,3,4,5], 2)) :
    ∃ d, n 1 = n 0 + d ∧ n 2 = n 0 + 2*d ∧ n 3 = n 0 + 3*d ∧
      n 4 = n 0 + 4*d ∧ n 5 = n 0 + 5*d := by
  obtain ⟨d, h⟩ := h₁
  obtain ⟨e, g⟩ := h₂
  have a := h 0 0 1 rfl rfl
  have b := h 1 1 2 rfl rfl
  have c := h 2 2 3 rfl rfl
  have d' := g 0 0 2 rfl rfl
  have e' := g 2 2 4 rfl rfl
  have f' := g 3 3 5 rfl rfl
  exact ⟨d, a, by omega, by omega, by omega, by omega⟩

theorem not_init_affine {n : ℕ → ℕ} (mono : StrictMono n) :
    ¬ ∀ r ∈ Named.init, Affine n r := by
  intro a
  obtain ⟨d, hd, _, p3, _, p5⟩ := common_prefix_progression
    (a _ (by decide : ([0,1,2,3],1) ∈ Named.init))
    (a _ (by decide : ([0,1,2,3,4,5],2) ∈ Named.init))
  obtain ⟨e, g⟩ := a _ (by decide : ([0,1,2,3,5,6],3) ∈ Named.init)
  have g0 := g 0 0 3 rfl rfl
  have g1 := g 1 1 5 rfl rfl
  have pos : n 0 < n 1 := mono (by decide)
  omega

theorem not_bo_affine {n : ℕ → ℕ} (mono : StrictMono n) :
    ¬ ∀ r ∈ Named.bo, Affine n r := by
  intro a
  obtain ⟨d, hd, p2, _, _, p5⟩ := common_prefix_progression
    (a _ (by decide : ([0,1,2,3],1) ∈ Named.bo))
    (a _ (by decide : ([0,1,2,3,4,5],2) ∈ Named.bo))
  obtain ⟨e, g⟩ := a _ (by decide : ([0,1,2,5,6],2) ∈ Named.bo)
  have g0 := g 0 0 2 rfl rfl
  have g1 := g 1 1 5 rfl rfl
  have pos : n 0 < n 1 := mono (by decide)
  omega

/-- Starting at zero, assign increasing indices for any assignment of parents.
Indices which do not point back get an ordinary increment. -/
def orbitIndex (parent : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if h : parent j < j then
      orbitIndex parent j + max 1 (orbitIndex parent j - orbitIndex parent (parent j))
    else
      orbitIndex parent j + 1
termination_by j => j
decreasing_by all_goals omega

theorem orbitIndex_mono (parent : ℕ → ℕ) : StrictMono (orbitIndex parent) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [orbitIndex]
  split <;> omega

/-- The triple at a nonroot pointer has equal index gaps of positive size. -/
theorem orbitIndex_edge (parent : ℕ → ℕ) {j : ℕ} (p : parent j < j) :
    ∃ d > 0, orbitIndex parent j = orbitIndex parent (parent j) + d ∧
      orbitIndex parent (j + 1) = orbitIndex parent (parent j) + 2*d := by
  have lt := orbitIndex_mono parent p
  use orbitIndex parent j - orbitIndex parent (parent j)
  rw [orbitIndex, dif_pos p]
  omega

end LogicUnity.CrossRepo.ReflectionOrbitIndex

#print axioms LogicUnity.CrossRepo.ReflectionOrbitIndex.not_init_affine
#print axioms LogicUnity.CrossRepo.ReflectionOrbitIndex.not_bo_affine
#print axioms LogicUnity.CrossRepo.ReflectionOrbitIndex.orbitIndex_edge
