import LogicUnity.CrossRepo.RealizeBranchCodes

/-!
# A universal property for elementary chains with varying stage types

Covers all formulas of the order and image-fact language, hence also the
two parts of a completion. The elementarity proof uses one common stage
for the finitely many entries occurring in a formula.
-/

namespace LogicUnity.CrossRepo.RealizeBranches
open FactLogic

universe u v w
variable {X : ℕ → Type u} {Y : Type v} {Z : Type w}
    {b : ∀ i, X i → X (i+1)} {l : ∀ i, X i → Y} {g : ∀ i, X i → Z}

def Compatible (b : ∀ i, X i → X (i+1)) (l : ∀ i, X i → Y) :=
  ∀ i x, l (i+1) (b i x) = l i x

namespace Compatible

theorem push (a : Compatible b l) (r : Compatible b g) {i j : ℕ} (h : i ≤ j) (x : X i) :
    ∃ y, l j y = l i x ∧ g j y = g i x := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨x,rfl,rfl⟩
  | succ k _ ih =>
    obtain ⟨y,p,q⟩ := ih
    exact ⟨b k y,(a _ _).trans p,(r _ _).trans q⟩

theorem match_at (a : Compatible b l) (r : Compatible b g) (inj : ∀ i, Function.Injective (l i))
    {i k : ℕ} {x : X i} {y : X k} (e : l i x = l k y) : g i x = g k y := by
  obtain ⟨p,t,u⟩ := a.push r (le_max_left i k) x
  obtain ⟨q,z,v⟩ := a.push r (le_max_right i k) y
  rw [←u,←v,inj _ (t.trans (e.trans z.symm))]

theorem glue (a : Compatible b l) (r : Compatible b g) (inj : ∀ i, Function.Injective (l i))
    (c : ∀ y, ∃ i x, l i x = y) : ∃! G : Y → Z, ∀ i x, G (l i x) = g i x := by
  choose n t e using c
  refine ⟨fun y => g (n y) (t y),fun i x => a.match_at r inj (e (l i x)),?_⟩
  intro H h
  funext y
  exact (congrArg H (e y).symm).trans (h _ _)

theorem directed (a : Compatible b l) : Directed (· ⊆ ·) (fun i => Set.range (l i)) := by
  have m (i j : ℕ) (h : i ≤ j) : Set.range (l i) ⊆ Set.range (l j) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,t,_⟩ := a.push a h x
    exact ⟨_,t⟩
  exact fun i j => ⟨_,m _ _ (le_max_left i j),m _ _ (le_max_right i j)⟩

theorem common (a : Compatible b l) [∀ i, Nonempty (X i)]
    (c : ∀ y, ∃ i x, l i x = y) (n : ℕ) (t : ℕ → Y) :
    ∃ (i : ℕ) (x : ℕ → X i), ∀ k < n, l i (x k) = t k := by
  classical
  choose j p e using fun k => c (t k)
  obtain ⟨i,h⟩ := a.directed.finset_le ((Finset.range n).image j)
  exact ⟨i,Function.invFun (l i) ∘ t,fun k hk => Function.invFun_eq
    (h (j k) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)) ⟨p k,e k⟩)⟩

variable [∀ i, LinearOrder (X i)] [∀ i, WellFoundedLT (X i)] [∀ i, Nonempty (X i)]
    [LinearOrder Y] [WellFoundedLT Y] [LinearOrder Z] [WellFoundedLT Z]

theorem factor (a : Compatible b l) (c : ∀ y, ∃ i x, l i x = y) (el : ∀ i, Elementary (l i))
    {G : Y → Z} (h : ∀ i, Elementary (G ∘ l i)) : Elementary G := by
  intro φ t
  obtain ⟨i,x,e⟩ := a.common c (bd φ) t
  have p := sat_congr φ (v := l i ∘ x) (w := t) e
  have q := sat_congr φ (v := (G ∘ l i) ∘ x) (w := G ∘ t) fun k hk => congrArg G (e k hk)
  exact q.symm.trans (((h i φ x).trans (el i φ x).symm).trans p)

theorem colimit (a : Compatible b l) (c : ∀ y, ∃ i x, l i x = y) (el : ∀ i, Elementary (l i))
    (r : Compatible b g) (eg : ∀ i, Elementary (g i)) :
    ∃! (G : Y → Z), Elementary G ∧ ∀ i x, G (l i x) = g i x := by
  obtain ⟨G,e,u⟩ := a.glue r (fun i => (el i).mono.injective) c
  refine ⟨G,⟨a.factor c el ?_,e⟩,fun F h => u F h.2⟩
  intro i
  rw [show G ∘ l i = g i from funext (e i)]
  exact eg i

end Compatible

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.Compatible.glue
#print axioms LogicUnity.CrossRepo.RealizeBranches.Compatible.common
#print axioms LogicUnity.CrossRepo.RealizeBranches.Compatible.factor
#print axioms LogicUnity.CrossRepo.RealizeBranches.Compatible.colimit
