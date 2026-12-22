import LogicUnity.CrossRepo.LineagesActive

/-!
# II-4. Sharp classification for all downward restrictions on size and row heights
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

/-- Comparison of the size and each separate maximum height. Witnesses can vary with the row. -/
def ProfileLE (n c d : ℕ) : Prop :=
  size c ≤ size d ∧ ∀ k, 1 ≤ k → k ≤ n → ∀ x < size c,
    ∃ y < size d, depth k c x ≤ depth k d y

def HeightIdeal (n : ℕ) (A : ℕ → Prop) : Prop :=
  ∀ ⦃c d⦄, pattern n c → pattern n d → ProfileLE n c d → A d → A c

theorem lift_depth_zero (u : m < h) (b : h ≤ n) {x : ℕ}
    (v : x < size (liftCodeN m n c)) : depth h (liftCodeN m n c) x = 0 := by
  rw [liftCodeN_size] at v
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y w
  obtain ⟨t,r⟩ := Finset.mem_filter.mp w
  have l := Finset.mem_range.mp t
  exact l.ne ((liftCodeN_rel_gt u b (l.trans v) v).mp r)

theorem low_profile (u : 2 ≤ n) (D : pattern n d) (L : ¬ Height (size c) d)
    (F : ∀ k, 3 ≤ k → k ≤ n → ∀ x < size c, ∃ y < size d, depth k c x ≤ depth k d y) :
    ProfileLE n c d := by
  unfold Height at L
  push Not at L
  obtain ⟨y,v,t⟩ := L
  change size c < depth 2 d y at t
  refine ⟨(t.trans_le (depth_le _ _ _)).le.trans v.le,?_⟩
  intro k a b x w
  by_cases k2 : k ≤ 2
  · exact ⟨y,v,(depth_le _ _ _).trans ((w.trans t).le.trans (depth_anti D k2 u v))⟩
  exact F k (by omega) b x w

theorem exact_obstruction (u : 2 ≤ n) (H : HeightIdeal n A) (B : ¬ BoundedOn A n) :
    ¬ ii4 n A (CodeEmbUnordered n) := by
  unfold BoundedOn at B
  push Not at B
  let s := fun i => liftCodeN 2 n (embBadCode i)
  have S (i : ℕ) : pattern n (s i) ∧ A (s i) := by
    have P : pattern n (s i) := liftCodeN_pattern u (embBadCode_pattern i)
    obtain ⟨d,D,T,L⟩ := B (size (s i))
    refine ⟨P,H P D (low_profile u D L ?_) T⟩
    intro k a b x w
    exact ⟨0,D.1,(lift_depth_zero a b w).le.trans (Nat.zero_le _)⟩
  intro W
  obtain ⟨i,j,l,e⟩ := W s S
  exact embBadCode_not_emb_unordered l (codeEmbUnordered_of_liftCodeN u e)

theorem covering_obstruction (u : 2 ≤ n) (H : HeightIdeal n A)
    (B : ¬ BoundedOn (fun c => A c ∧ Active n c) n) :
    ¬ ii4 n A (CodeCoversUnordered n) := by
  unfold BoundedOn at B
  push Not at B
  have U : 3 ≤ n := (B 0).choose_spec.2.1.2.1
  let s := fun i => liftCodeN 3 n (cov3BadCode i)
  have S (i : ℕ) : pattern n (s i) ∧ A (s i) := by
    have P : pattern n (s i) := liftCodeN_pattern U (cov3BadCode_pattern i)
    obtain ⟨d,D,⟨T,_,y,v,r⟩,L⟩ := B (size (s i))
    refine ⟨P,H P D (low_profile u D L ?_) T⟩
    intro k a b x w
    refine ⟨y,v,?_⟩
    rcases a.eq_or_lt with t|t
    · subst k
      change depth3 (liftCodeN 3 n (cov3BadCode i)) x ≤ _
      change x < size (liftCodeN 3 n (cov3BadCode i)) at w
      rw [liftCodeN_size] at w
      rw [liftCodeN_depth3_eq le_rfl U w]
      exact (cov3BadCode_depth3_le_one i x w).trans r
    · exact (lift_depth_zero t b w).le.trans (Nat.zero_le _)
  intro W
  obtain ⟨i,j,l,e⟩ := W s S
  exact cov3BadCode_not_covers_unordered l (codeCoversUnordered_of_liftCodeN U e)

theorem exact_iff (u : 2 ≤ n) (H : HeightIdeal n A) :
    ii4 n A (CodeEmbN n) ↔ BoundedOn A n := by
  constructor
  · intro W
    by_contra bad
    apply exact_obstruction u H bad
    intro s S
    obtain ⟨i,j,l,e⟩ := W s S
    exact ⟨i,j,l,codeEmbN_imp_unordered e⟩
  · rintro ⟨h,B⟩ s S
    exact ii4_exact u h s fun i => ⟨(S i).1,B _ (S i).1 (S i).2⟩

theorem covering_iff (u : 2 ≤ n) (H : HeightIdeal n A) :
    ii4 n A (CodeCoversN n) ↔ BoundedOn (fun c => A c ∧ Active n c) n := by
  refine ⟨fun W => ?_, active_suffices u⟩
  by_contra bad
  apply covering_obstruction u H bad
  intro s S
  obtain ⟨i,j,l,e⟩ := W s S
  exact ⟨i,j,l,codeCoversN_imp_unordered e⟩

#print axioms exact_obstruction
#print axioms covering_obstruction
#print axioms exact_iff
#print axioms covering_iff

end
end LogicUnity.CrossRepo.Lineages
