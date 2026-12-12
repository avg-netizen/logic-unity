import LogicUnity.CrossRepo.FiniteReply
import LogicUnity.CrossRepo.FiniteObstruction

/-! The diagonal test bounds both tuples on each side of the game.
The full two-block relation at any single finite target fails. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {x y a b : O}

/-- The ordinary two-block test at one specified second-block arity. -/
def BoundedRound (x y : O) (l : ℕ) : Prop :=
  ∀ (n m : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) → (∀ j,w j<y) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ u : Fin l → O, (∀ j,u j<x) →
        ∃ g : Fin l → O, (∀ j,g j<y) ∧
          AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

/-- The test at level k keeps exactly the arities through k. -/
def LevelDiagonal (x : O) (k : ℕ) : Prop :=
  ∀ l≤k, BoundedRound x (nextEpsLevel hQ x k) l

theorem diagonal_of_extension (X : x∈allEpsLevels Q) (k : ℕ)
    (H : GlobalExtensionTest x (nextEpsLevel hQ x k)) : LevelDiagonal x k := by
  intro l lk n m v w hv hw
  obtain ⟨f,hf,F⟩ := H n m l v w hv hw
  refine ⟨f,hf,fun u _=>?_⟩
  obtain ⟨g,G⟩ := F u
  have xy := (nextEpsLevel_isLeast hQ x k).1.2
  obtain ⟨s,hs,_,A⟩ := level_reply hQ X k (push_below (fun i hi=>(hv i hi).trans xy) hw) g
  rw [max_eq_left lk] at hs
  exact ⟨s,hs,fun p hp=>(G p hp).trans (A p hp)⟩

/-- An off-diagonal arity l at level k needs only the diagonal at
max(k,l), or indeed any later passing diagonal. -/
theorem extension_of_cofinal_diagonal (X : x∈allEpsLevels Q)
    (H : ∀ i : ℕ, ∃ j≥i, LevelDiagonal x j) (k : ℕ) :
    GlobalExtensionTest x (nextEpsLevel hQ x k) := by
  intro n m l v w hv hw
  obtain ⟨j,ij,D⟩ := H (max k l)
  have kj := (le_max_left _ _).trans ij
  obtain ⟨f,hf,F⟩ := D l ((le_max_right _ _).trans ij) n m v w hv
    (fun i=>(hw i).trans_le ((nextEpsLevel_strictMono hQ x).monotone kj))
  refine ⟨f,hf,fun u=>?_⟩
  obtain ⟨s,hs,_,A⟩ := finite_reply hQ (closedBelow_intersection hQ X)
    (epsilon_pos (X 0)) le_rfl (X l) (push_below hv hf) u le_rfl
  obtain ⟨g,_,G⟩ := F s hs
  exact ⟨g,fun p hp=>(A p hp).trans (G p hp)⟩

theorem first_source_iff_cofinal_diagonal (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    a = firstIncomingLimit ↔ ∀ i : ℕ, ∃ j≥i, LevelDiagonal firstIncomingLimit j := by
  have X : firstIncomingLimit ∈ allEpsLevels Q := by
    have C := incomingLimits_iff.mp firstIncomingLimit_least.1
    exact all_levels_limit_closed (iv6_level_limit_closed hQ) _ C.1 C.2
  rw [first_source_iff_finite_levels hR P]
  exact ⟨fun H i=>⟨i,le_rfl,diagonal_of_extension X i (H i)⟩,
    extension_of_cofinal_diagonal X⟩

/-- A single first coordinate x defeats the arity k+2 test at every
finite ceiling, even though it passes the unrestricted-reply test at
every incoming limit. -/
theorem bounded_round_fails (X : x∈allEpsLevels Q) (k : ℕ) :
    ¬ BoundedRound x (nextEpsLevel hQ x k) (k+2) := by
  intro H
  obtain ⟨f,hf,F⟩ := H 0 1 (fun _=>x) (fun _=>x) (fun _ h=>(Nat.not_lt_zero _ h).elim)
    (fun _=>(nextEpsLevel_isLeast hQ x k).1.2)
  obtain ⟨u,_,small,force⟩ := finite_level_obstruction hQ (f 0) k
  have below := (nextEpsLevel_isLeast hQ (f 0) (k+1)).2 ⟨X _,hf 0⟩
  obtain ⟨g,hg,A⟩ := F u (fun j=>(small j).trans_le below)
  apply (hg 0).not_ge
  apply force x g
  intro r hr
  refine Iff.trans (matrix_eval_agrees _ _ _ r hr ?_)
    ((A r hr).trans (matrix_eval_agrees _ _ _ r hr ?_))
  · intro i hi
    by_cases h : i<k+2
    · simp [push,h]
    have eq : i=k+2 := by omega
    subst i
    simp [push]
  · intro i _
    simp only [push]
    split <;> simp

theorem full_finite_target_fails (X : x∈allEpsLevels Q) (k : ℕ) :
    ¬Rewitness₂ Q 1 true x (nextEpsLevel hQ x k) :=
  fun H=>bounded_round_fails X k (fun n m=>H n m (k+2))

end LogicUnity.CrossRepo
