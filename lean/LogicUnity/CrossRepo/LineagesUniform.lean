import LogicUnity.CrossRepo.LineagesMixed

/-!
# Uniform comparison at varying orders, with no global arity ceiling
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


theorem mixed_bounded (B : Uniform D) : Mixed D CodeCoversN := by
  obtain ⟨h,H⟩ := B
  intro t s S
  obtain ⟨i,j,l,a,e,_,F⟩ := mixed_labelled isWQO_unit.{0} t s
    (fun i => (S i).1) (fun i => (S i).2.1)
    (fun i => H _ _ (S i).1 (S i).2.1 (S i).2.2) (fun _ _ => PUnit.unit)
  exact ⟨i,j,l,a,e.f,e.strict,F⟩

theorem mixed_quiet : Mixed (fun n c => ¬ Active n c) CodeCoversN := by
  intro t s S
  obtain ⟨g,G⟩ :=
    (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).exists_monotone_subseq
      (f := t) (fun _ => Set.mem_univ _)
  obtain ⟨i,j,l,e,E,F⟩ := ii4_pattern2_coversN (s ∘ g) fun i =>
    ⟨restrict (S (g i)).2.1 (S (g i)).1,trivial⟩
  have v : t (g i) ≤ t (g j) := G l.le
  refine ⟨_,_,g.strictMono l,v,e,E,?_⟩
  intro k a b x y r
  by_cases z : k ≤ 2
  · exact F k a z x y r
  obtain rfl := quiet (S (g i)).2.1 (S (g i)).2.2 (by omega) b r
  cases k with
  | zero => omega
  | succ m =>
    have p := (e x).isLt
    exact ((S (g j)).2.1.2 m (b.trans v) _ p _ p _ p).1

theorem mixed_positive (B : Uniform (fun n c => D n c ∧ Active n c)) :
    Mixed D CodeCoversN := by
  intro t s S
  by_cases L : ∀ N, ∃ i ≥ N, Active (t i) (s i)
  · let f : ℕ → ℕ := Nat.rec (L 0).choose (fun _ i => (L (i+1)).choose)
    have F : StrictMono f := strictMono_nat_of_lt_succ fun i => (L (f i+1)).choose_spec.1
    have G : ∀ i, Active (t (f i)) (s (f i)) := by
      intro i
      cases i with
      | zero => exact (L 0).choose_spec.2
      | succ j => exact (L (f j+1)).choose_spec.2
    obtain ⟨i,j,l,e⟩ := mixed_bounded B (t ∘ f) (s ∘ f) fun i =>
      ⟨(S (f i)).1,(S (f i)).2.1,(S (f i)).2.2,G i⟩
    exact ⟨_,_,F l,e⟩
  push Not at L
  obtain ⟨N,L⟩ := L
  obtain ⟨i,j,l,e⟩ := mixed_quiet (fun i => t (N+i)) (fun i => s (N+i)) fun i =>
    ⟨(S _).1,(S _).2.1,L _ (Nat.le_add_right N i)⟩
  exact ⟨_,_,Nat.add_lt_add_left l N,e⟩

theorem row_empty_iff (P : pattern n c) {k : ℕ} (a : 1 ≤ k) (b : k ≤ n)
    (H : ∀ x < size c, depth k c x = 0) (x y : Fin (size c)) :
    rel c k x y ↔ x = y := by
  constructor
  · intro r
    have l : x.val ≤ y.val := by simpa [rel] using lower P (Nat.zero_le k) b r
    rcases l.eq_or_lt with e|t
    · exact Fin.ext e
    have T : 0 < depth k c y :=
      Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t,r⟩⟩
    exact (T.ne' (H y y.isLt)).elim
  · rintro rfl
    cases k with
    | zero => omega
    | succ m => exact (P.2 m b x x.isLt x x.isLt x x.isLt).1

theorem mixed_exact (B : Uniform D) (L : RowBound D) : Mixed D CodeEmbN := by
  obtain ⟨h,H⟩ := B
  obtain ⟨l,T⟩ := L
  intro t s S
  have U (i : ℕ) := (S i).1
  have P (i : ℕ) := (S i).2.1
  have Z (i : ℕ) := T _ _ (U i) (P i) (S i).2.2
  have Y (i : ℕ) := H _ _ (U i) (P i) (S i).2.2
  have F := isWQO_prod (le_wqo ℕ) (eq_wqo (Fin (h+1) → Fin (l+1) → Bool))
  obtain ⟨i,j,g,e,E⟩ := compare_labels F s (fun i => restrict (P i) (U i)) Y
    (fun i x => (t i,profile h l (s i) x))
  have v : t i ≤ t j := (E ⟨0,(P i).1⟩).1
  refine ⟨i,j,g,v,e.f,e.strict,?_⟩
  intro k a b x y
  rcases lt_or_ge l k with r|r
  · rw [row_empty_iff (P i) a b (Z i k b r),
        row_empty_iff (P j) a (b.trans v) (Z j k (b.trans v) r),e.strict.injective.eq_iff]
  rcases show k = 1 ∨ 2 ≤ k by omega with z|p
  · subst k
    exact e.first x y
  by_cases u : rel (s i) 2 x y
  · have z := congrFun (congrFun (E y).2 ⟨_,Nat.lt_succ_of_le (Y i x x.isLt)⟩)
      ⟨k,Nat.lt_succ_of_le r⟩
    have w : entry (s i) y (depth2 (s i) x) k ↔ entry (s j) (e.f y) (depth2 (s i) x) k := by
      simpa [profile] using z
    rwa [entry_at (restrict (P i) (U i)) u,e.depth x,
      entry_at (restrict (P j) (U j)) ((e.second x y).mp u)] at w
  exact iff_of_false (fun w => u (lower (P i) p b w))
    (fun w => u ((e.second x y).mpr (lower (P j) p (b.trans v) w)))

#print axioms mixed_quiet
#print axioms mixed_positive
#print axioms mixed_exact

end
end LogicUnity.CrossRepo.Lineages
