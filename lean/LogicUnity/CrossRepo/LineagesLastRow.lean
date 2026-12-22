import LogicUnity.CrossRepo.LineagesObstruction

/-!
# A moving last strict row defeats exact comparison on just two vertices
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


/-- Two points with a strict edge in precisely the first r positive rows. -/
def pair (n r : ℕ) := encodePattern n 2 (fun k x y => decide (x = y ∨ (x < y ∧ k ≤ r)))

theorem pair_size (n r : ℕ) : size (pair n r) = 2 := encodePattern_size _ _ _

theorem pair_rel {r k x y : ℕ} (b : k ≤ n) (i : x < 2) (j : y < 2) :
    rel (pair n r) k x y ↔ x = y ∨ x < y ∧ k ≤ r := by
  cases k with
  | zero => simp [rel]; omega
  | succ k => simp [pair,encodePattern_rel (by omega : 1 ≤ k+1) b i j]

theorem pair_pattern (n r : ℕ) : pattern n (pair n r) := by
  refine ⟨by rw [pair_size]; decide,?_⟩
  intro k a x i y j z w
  rw [pair_size] at i j w
  simp only [pair_rel a i i,pair_rel a i j,pair_rel (Nat.le_of_lt a) i j,
    pair_rel a j w,pair_rel a i w,pair_rel (Nat.le_of_lt a) j w]
  refine ⟨Or.inl trivial,?_,?_,?_⟩ <;> omega

theorem pair_depth_zero (r k x : ℕ) (b : k ≤ n) (a : r < k) (v : x < 2) :
    depth k (pair n r) x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z w
  obtain ⟨t,e⟩ := Finset.mem_filter.mp w
  have l := Finset.mem_range.mp t
  rw [pair_rel b (l.trans v) v] at e
  omega

theorem pair_under (P : pattern n c) {k y : ℕ} (a : 1 ≤ k) (b : k ≤ n)
    (v : y < size c) (z : depth k c y ≠ 0) :
    ProfileLE n (pair n (k-1)) c := by
  have T : 0 < depth k c y := Nat.pos_of_ne_zero z
  refine ⟨by rw [pair_size]; have := depth_le k c y; omega,?_⟩
  intro i _ l x w
  rw [pair_size] at w
  refine ⟨y,v,?_⟩
  rcases lt_or_ge (k-1) i with r|r
  · rw [pair_depth_zero _ _ _ l r w]
    exact Nat.zero_le _
  have X := depth_anti P (by omega : i ≤ k) b v
  exact (depth_le _ _ _).trans (by omega)

theorem pair_bad {r q : ℕ} (l : r < q) (a : r < n) (b : q < m) :
    ¬ CodeEmbN n (pair n r) (pair m q) := by
  rintro ⟨g,G,E⟩
  let x : Fin (size (pair n r)) := ⟨0,by rw [pair_size]; decide⟩
  let y : Fin (size (pair n r)) := ⟨1,by rw [pair_size]; decide⟩
  have K (z : Fin (size (pair m q))) : z.val < 2 := (pair_size m q) ▸ z.isLt
  have S : (g x).val < (g y).val := G (show x < y from Nat.zero_lt_one)
  have J := E (r+1) (by omega) a x y
  rw [pair_rel a (show x.val < 2 by exact Nat.zero_lt_succ _)
    (show y.val < 2 by exact Nat.lt_succ_self _),
    pair_rel (by omega : r+1 ≤ m) (K _) (K _)] at J
  change (0 = 1 ∨ 0 < 1 ∧ r+1 ≤ r) ↔ _ at J
  omega

theorem rowBound_of_exact (H : Ideals D) (W : Mixed D CodeEmbN) : RowBound D := by
  by_contra B
  unfold RowBound at B
  push Not at B
  have F (l : ℕ) : ∃ r n, l ≤ r ∧ r < n ∧ 2 ≤ n ∧ D n (pair n r) := by
    obtain ⟨n,c,u,P,T,k,b,a,y,v,z⟩ := B l
    exact ⟨k-1,n,by omega,by omega,u,
      H n u (pair_pattern _ _) P (pair_under P (by omega) b v z) T⟩
  choose r t R using F
  let f : ℕ → ℕ := Nat.rec 0 (fun _ x => r x+1)
  have G : StrictMono (r ∘ f) := strictMono_nat_of_lt_succ fun i =>
    (R (r (f i)+1)).1
  obtain ⟨i,j,l,_,e⟩ := W (t ∘ f) (fun i => pair (t (f i)) (r (f i))) fun i =>
    ⟨(R _).2.2.1,pair_pattern _ _,(R _).2.2.2⟩
  exact pair_bad (G l) (R (f i)).2.1 (R (f j)).2.1 e

theorem mixed_exact_iff (H : Ideals D) :
    Mixed D CodeEmbN ↔ Uniform D ∧ RowBound D :=
  ⟨fun W => ⟨uniform_of_exact H W,rowBound_of_exact H W⟩,
    fun T => mixed_exact T.1 T.2⟩

#print axioms pair_under
#print axioms pair_bad
#print axioms rowBound_of_exact
#print axioms mixed_exact_iff

end
end LogicUnity.CrossRepo.Lineages
