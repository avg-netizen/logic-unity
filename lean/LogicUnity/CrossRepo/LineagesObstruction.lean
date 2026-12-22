import LogicUnity.CrossRepo.LineagesUniform

/-!
# Varying orders still contain both Carlson obstructions when their height tests fail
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


/- Adapted from RnOrderNPatternWQO.codeEmbUnordered_of_liftCodeN and its covering counterpart,
   with distinct ambient orders on the two sides. -/
theorem codeEmbUnordered_varying {m n r c d : ℕ} (hmn : m ≤ n) (hmr : m ≤ r)
    (h : CodeEmbUnordered n (liftCodeN m n c) (liftCodeN m r d)) :
    CodeEmbUnordered m c d := by
  obtain ⟨g, hinj, hrel⟩ := h
  let ec : Fin (size c) ≃ Fin (size (liftCodeN m n c)) :=
    finCongr (liftCodeN_size m n c).symm
  let ed : Fin (size (liftCodeN m r d)) ≃ Fin (size d) :=
    finCongr (liftCodeN_size m r d)
  refine ⟨fun i => ed (g (ec i)), ed.injective.comp (hinj.comp ec.injective),
    fun k hk1 hkm i j => ?_⟩
  have h1 : rel (liftCodeN m n c) k (ec i).val (ec j).val ↔ rel c k i.val j.val := by
    simpa [ec] using liftCodeN_rel_le (c := c) hk1 hkm hmn i.isLt j.isLt
  have h2 : rel (liftCodeN m r d) k (g (ec i)).val (g (ec j)).val ↔
      rel d k (ed (g (ec i))).val (ed (g (ec j))).val := by
    have hgi : (ed (g (ec i))).val < size d := (ed (g (ec i))).isLt
    have hgj : (ed (g (ec j))).val < size d := (ed (g (ec j))).isLt
    simpa [ed] using liftCodeN_rel_le (c := d) hk1 hkm hmr hgi hgj
  exact h1.symm.trans ((hrel k hk1 (hkm.trans hmn) (ec i) (ec j)).trans h2)

theorem codeCoversUnordered_varying {m n r c d : ℕ} (hmn : m ≤ n) (hmr : m ≤ r)
    (h : CodeCoversUnordered n (liftCodeN m n c) (liftCodeN m r d)) :
    CodeCoversUnordered m c d := by
  obtain ⟨g, hinj, hrel⟩ := h
  let ec : Fin (size c) ≃ Fin (size (liftCodeN m n c)) :=
    finCongr (liftCodeN_size m n c).symm
  let ed : Fin (size (liftCodeN m r d)) ≃ Fin (size d) :=
    finCongr (liftCodeN_size m r d)
  refine ⟨fun i => ed (g (ec i)), ed.injective.comp (hinj.comp ec.injective),
    fun k hk1 hkm i j hr => ?_⟩
  have h1 : rel (liftCodeN m n c) k (ec i).val (ec j).val := by
    have := (liftCodeN_rel_le (c := c) hk1 hkm hmn i.isLt j.isLt).mpr hr
    simpa [ec] using this
  have h2 := hrel k hk1 (hkm.trans hmn) (ec i) (ec j) h1
  have hgi : (ed (g (ec i))).val < size d := (ed (g (ec i))).isLt
  have hgj : (ed (g (ec j))).val < size d := (ed (g (ec j))).isLt
  have h3 := (liftCodeN_rel_le (c := d) hk1 hkm hmr hgi hgj).mp (by simpa [ed] using h2)
  exact h3

def Ideals (D : ℕ → ℕ → Prop) : Prop := ∀ n, 2 ≤ n → HeightIdeal n (D n)

theorem uniform_of_exact (H : Ideals D) (W : Mixed D CodeEmbN) : Uniform D := by
  by_contra B
  unfold Uniform at B
  push Not at B
  have F (i : ℕ) : ∃ n, 2 ≤ n ∧ pattern n (liftCodeN 2 n (embBadCode i)) ∧
      D n (liftCodeN 2 n (embBadCode i)) := by
    obtain ⟨n,d,u,P,T,L⟩ := B (size (embBadCode i))
    have Q := liftCodeN_pattern u (embBadCode_pattern i)
    refine ⟨n,u,Q,H n u Q P (low_profile u P (by rwa [liftCodeN_size]) ?_) T⟩
    intro k a b x w
    exact ⟨0,P.1,(lift_depth_zero a b w).le.trans (Nat.zero_le _)⟩
  choose t M using F
  obtain ⟨i,j,l,_,e⟩ := W t (fun i => liftCodeN 2 (t i) (embBadCode i)) M
  exact embBadCode_not_emb_unordered l
    (codeEmbUnordered_varying (M i).1 (M j).1 (codeEmbN_imp_unordered e))

theorem mixed_positive_iff (H : Ideals D) :
    Mixed D CodeCoversN ↔ Uniform (fun n c => D n c ∧ Active n c) := by
  refine ⟨fun W => ?_,mixed_positive⟩
  by_contra B
  unfold Uniform at B
  push Not at B
  have F (i : ℕ) : ∃ n, 3 ≤ n ∧ pattern n (liftCodeN 3 n (cov3BadCode i)) ∧
      D n (liftCodeN 3 n (cov3BadCode i)) := by
    obtain ⟨n,d,u,P,⟨T,U,y,v,r⟩,L⟩ := B (size (cov3BadCode i))
    have Q := liftCodeN_pattern U (cov3BadCode_pattern i)
    refine ⟨n,U,Q,H n u Q P (low_profile u P (by rwa [liftCodeN_size]) ?_) T⟩
    intro k a b x w
    refine ⟨y,v,?_⟩
    rcases a.eq_or_lt with z|z
    · subst k
      change depth3 (liftCodeN 3 n (cov3BadCode i)) x ≤ _
      rw [liftCodeN_size] at w
      rw [liftCodeN_depth3_eq le_rfl U w]
      exact (cov3BadCode_depth3_le_one i x w).trans r
    · exact (lift_depth_zero z b w).le.trans (Nat.zero_le _)
  choose t M using F
  obtain ⟨i,j,l,_,e⟩ := W t (fun i => liftCodeN 3 (t i) (cov3BadCode i)) fun i =>
    ⟨le_trans (by decide : 2 ≤ 3) (M i).1,(M i).2⟩
  exact cov3BadCode_not_covers_unordered l
    (codeCoversUnordered_varying (M i).1 (M j).1 (codeCoversN_imp_unordered e))

#print axioms uniform_of_exact
#print axioms mixed_positive_iff

end
end LogicUnity.CrossRepo.Lineages
