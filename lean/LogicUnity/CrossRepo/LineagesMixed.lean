import LogicUnity.CrossRepo.LineagesClassification

/-!
# II-4 with the order varying along the sequence
-/

namespace LogicUnity.CrossRepo.Lineages

open OriginalProblems.Patterns
open RnKruskalCover RnRespectingForestWQO RnPatternWQODichotomy
open RnBoundedHeightInfEmbWQO
open scoped Classical

noncomputable section

universe u
variable {Q : Type u} {R : Q → Q → Prop} {n m h c d : ℕ}
open RnOrderNPatternWQO
variable {A B : ℕ → Prop} {C : ℕ → ℕ → Prop}
variable {D : ℕ → ℕ → Prop} {s t : ℕ → ℕ}


/-- The source specifies which named relations must be compared. -/
def Mixed (D : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (t s : ℕ → ℕ), (∀ i, 2 ≤ t i ∧ pattern (t i) (s i) ∧ D (t i) (s i)) →
    ∃ i j, i < j ∧ t i ≤ t j ∧ E (t i) (s i) (s j)

def Uniform (D : ℕ → ℕ → Prop) : Prop :=
  ∃ h, ∀ n c, 2 ≤ n → pattern n c → D n c → Height h c

def RowBound (D : ℕ → ℕ → Prop) : Prop :=
  ∃ l, ∀ n c, 2 ≤ n → pattern n c → D n c →
    ∀ k ≤ n, l < k → ∀ x < size c, depth k c x = 0

theorem le_wqo (α : Type u) [Preorder α] [WellQuasiOrderedLE α] :
    IsWQO (fun x y : α => x ≤ y) where
  refl := fun _ => le_rfl
  trans := fun a b => a.trans b
  pwo f := by
    obtain ⟨i,j,l,v⟩ := Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set α)
      (fun n => ⟨f n,Set.mem_univ _⟩)
    exact ⟨i,j,l,v⟩

def rankAt (n c y a : ℕ) : ℕ :=
  (Finset.range (n+1)).sup (fun k => if entry c y a k then k else 0)

theorem rankAt_spec (P : pattern n c) {k y a : ℕ} (v : y < size c) (p : 0 < k) :
    k ≤ rankAt n c y a ↔ k ≤ n ∧ entry c y a k := by
  constructor
  · intro r
    obtain ⟨l,w,z⟩ := (Finset.lt_sup_iff.mp (show k-1 < rankAt n c y a by omega))
    have b : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp w)
    split at z
    next e =>
      obtain ⟨x,u,d,t⟩ := e
      exact ⟨by omega,x,u,d,lower P (by omega) b (y := ⟨y,v⟩) t⟩
    next => omega
  · rintro ⟨b,e⟩
    have w : k ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le b)
    have H := Finset.le_sup (f := fun l => if entry c y a l then l else 0) w
    rw [if_pos e] at H
    exact H

def vector (h n c : ℕ) (y : Fin (size c)) : Fin (h+1) → ℕ :=
  fun a => rankAt n c y a

theorem transfer_up (u : 2 ≤ n) (v : 2 ≤ m) (P : pattern n c) (T : pattern m d)
    (B : Height h c) (e : Map2 c d)
    (V : ∀ x, vector h n c x ≤ vector h m d (e.f x)) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ x y : Fin (size c), rel c k x y → rel d k (e.f x) (e.f y) := by
  intro k p b x y r
  rcases show k = 1 ∨ 2 ≤ k by omega with z|a
  · subst k
    exact (e.first x y).mp r
  have i := lower P a b r
  have L := (rankAt_spec P y.isLt p).mpr ⟨b,(entry_at (restrict P u) i k).mpr r⟩
  have G : rankAt n c y (depth2 c x) ≤ rankAt m d (e.f y) (depth2 c x) :=
    V y ⟨depth2 c x,Nat.lt_succ_of_le (B x x.isLt)⟩
  have I := ((rankAt_spec T (e.f y).isLt p).mp (L.trans G)).2
  rw [e.depth x] at I
  exact (entry_at (restrict T v) ((e.second x y).mp i) k).mp I

theorem mixed_labelled (W : IsWQO R) (t s : ℕ → ℕ) (u : ∀ i, 2 ≤ t i)
    (P : ∀ i, pattern (t i) (s i)) (B : ∀ i, Height h (s i))
    (q : ∀ i, Fin (size (s i)) → Q) :
    ∃ i j, i < j ∧ t i ≤ t j ∧ ∃ e : Map2 (s i) (s j),
      (∀ x, R (q i x) (q j (e.f x))) ∧
      ∀ k, 1 ≤ k → k ≤ t i → ∀ x y : Fin (size (s i)),
        rel (s i) k x y → rel (s j) k (e.f x) (e.f y) := by
  have U := isWQO_prod (le_wqo ℕ) (isWQO_prod (le_wqo (Fin (h+1) → ℕ)) W)
  obtain ⟨i,j,l,e,E⟩ := compare_labels U s (fun i => restrict (P i) (u i)) B
    (fun i x => (t i,vector h (t i) (s i) x,q i x))
  exact ⟨i,j,l,(E ⟨0,(P i).1⟩).1,e,fun x => (E x).2.2,
    transfer_up (u i) (u j) (P i) (P j) (B i) e (fun x => (E x).2.1)⟩

#print axioms le_wqo
#print axioms rankAt_spec
#print axioms transfer_up
#print axioms mixed_labelled

end
end LogicUnity.CrossRepo.Lineages
