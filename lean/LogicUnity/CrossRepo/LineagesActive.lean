import LogicUnity.CrossRepo.LineagesHigher

/-!
# II-4. Only patterns with a strict third-row edge require a height budget for coverings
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

/-- A restriction can test all heights jointly, as well as the size of the code's domain. -/
def depth (k c y : ℕ) : ℕ :=
  ((Finset.range y).filter (fun x => rel c k x y)).card

def Active (n c : ℕ) : Prop := 3 ≤ n ∧ ∃ y < size c, 0 < depth 3 c y

def BoundedOn (A : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ h, ∀ c, pattern n c → A c → Height h c

theorem two_classes (H : ii4 n A C) (K : ii4 n B C) :
    ii4 n (fun c => A c ∨ B c) C := by
  intro s S
  by_cases L : ∀ N, ∃ i ≥ N, A (s i)
  · let f : ℕ → ℕ := Nat.rec (L 0).choose (fun _ i => (L (i+1)).choose)
    have F : StrictMono f := strictMono_nat_of_lt_succ fun i => (L (f i+1)).choose_spec.1
    have G : ∀ i, A (s (f i)) := by
      intro i
      cases i with
      | zero => exact (L 0).choose_spec.2
      | succ j => exact (L (f j+1)).choose_spec.2
    obtain ⟨i,j,l,e⟩ := H (s ∘ f) fun i => ⟨(S (f i)).1,G i⟩
    exact ⟨_,_,F l,e⟩
  push Not at L
  obtain ⟨N,L⟩ := L
  obtain ⟨i,j,l,e⟩ := K (fun i => s (N+i)) fun i =>
    ⟨(S _).1,(S _).2.resolve_left (L _ (Nat.le_add_right N i))⟩
  exact ⟨_,_,Nat.add_lt_add_left l N,e⟩

theorem depth_le (k c y : ℕ) : depth k c y ≤ y :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem depth_anti (P : pattern n c) {k l y : ℕ} (a : k ≤ l) (b : l ≤ n) (v : y < size c) :
    depth l c y ≤ depth k c y := by
  apply Finset.card_le_card
  intro x w
  obtain ⟨t,r⟩ := Finset.mem_filter.mp w
  exact Finset.mem_filter.mpr ⟨t,lower P a b (x := ⟨x, (Finset.mem_range.mp t).trans v⟩)
    (y := ⟨y,v⟩) r⟩

theorem quiet (P : pattern n c) (H : ¬ Active n c) {k : ℕ} (a : 3 ≤ k) (b : k ≤ n)
    {x y : Fin (size c)} (r : rel c k x y) : x = y := by
  have l : x ≤ y := (ofCode c (restrict P (by omega))).le1_le (lower P (s := 1) (by omega) b r)
  rcases l.eq_or_lt with e|t
  · exact e
  exact (H ⟨a.trans b,y,y.isLt,Finset.card_pos.mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t, lower P a b r⟩⟩⟩).elim

theorem quiet_positive (u : 2 ≤ n) : ii4 n (fun c => ¬ Active n c) (CodeCoversN n) := by
  intro s S
  obtain ⟨i,j,l,g,G,F⟩ := ii4_pattern2_coversN s fun i => ⟨restrict (S i).1 u,trivial⟩
  refine ⟨i,j,l,g,G,?_⟩
  intro k a b x y r
  by_cases t : k ≤ 2
  · exact F k a t x y r
  obtain rfl := quiet (S i).1 (S i).2 (by omega) b r
  cases k with
  | zero => omega
  | succ m =>
    have p := (g x).isLt
    exact ((S j).1.2 m b _ p _ p _ p).1

theorem active_suffices (u : 2 ≤ n) (B : BoundedOn (fun c => A c ∧ Active n c) n) :
    ii4 n A (CodeCoversN n) := by
  obtain ⟨h,H⟩ := B
  intro s S
  apply two_classes (ii4_positive u h) (quiet_positive u) s
  exact fun i => ⟨(S i).1, or_iff_not_imp_right.mpr fun t =>
    H _ (S i).1 ⟨(S i).2,not_not.mp t⟩⟩

#print axioms two_classes
#print axioms depth_anti
#print axioms quiet_positive
#print axioms active_suffices

end
end LogicUnity.CrossRepo.Lineages
