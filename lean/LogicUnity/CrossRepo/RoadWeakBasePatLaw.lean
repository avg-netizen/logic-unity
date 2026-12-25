import LogicUnity.CrossRepo.RoadWeakBasePatRef

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 5: the words that code patterns, in every model of RCA₀

`Lw w`: the conditions on a code w that make it a pattern of order 2 whose ≤₂-height is at most 1 and in which each point has at most two <₂-successors. They are weaker than `Ok` in part 1 in one place: one successor of a point may lie in the ≤₁-block of the other. So all patterns of this kind are covered; on ℕ this is proved in part 9.
**`W_law`**: in each model of RCA₀ the word of a term over c, g, h, f is such a word.
-/

namespace LogicUnity.CrossRepo.WeakBase.PatM
open RCA0 Ktc Uni

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- The conditions at the point k, with a bound n for the end of its block. -/
def Pt (w k n : 𝔐.N) : Prop := 0 < An w k ∧ k + An w k ≤ n ∧ (∀ j, j < An w k → j + An w (k + j) ≤ An w k) ∧ (Bn w k < An w k ∧ Cn w k < An w k) ∧
  (¬ Bn w k = 0 → Bn w (k + Bn w k) = 0 ∧ Cn w (k + Bn w k) = 0) ∧ (¬ Cn w k = 0 → Bn w (k + Cn w k) = 0 ∧ Cn w (k + Cn w k) = 0) ∧
  (∀ j, j < Bn w k → 0 < j → ¬ j = Cn w k → j + An w (k + j) ≤ Bn w k) ∧ ∀ j, j < Cn w k → 0 < j → ¬ j = Bn w k → j + An w (k + j) ≤ Cn w k
/-- **The word w codes a pattern** of order 2 of the kind described above. -/
def Lw (w : 𝔐.N) : Prop := ∀ k, k < leng w → Pt w k (leng w)
theorem sig_pt : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Pt (v 0) (v 1) (v 2) := by unfold Pt; rdd [fn_An.app2, fn_Bn.app2, fn_Cn.app2]

/-- The conditions move with the word. -/
theorem Pt.move {u w k d : 𝔐.N} (o : Pt (W u) k (sz u)) (U : Sits u d w) (hk : k < sz u) : Pt w (d + k) (d + sz u) := by
  obtain ⟨o1, o2, o3, ⟨o4, o4'⟩, o5, o6, o7, o8⟩ := o
  have E (j : 𝔐.N) (l : j < An (W u) k) : nth w (d + k + j) = nth (W u) (k + j) := by rw [add_assoc]; exact U _ ((add_lt_add_right l k).trans_le o2)
  have E0 : nth w (d + k) = nth (W u) k := U k hk
  have a : An w (d + k) = An (W u) k := by rw [An, E0]; rfl
  have b : Bn w (d + k) = Bn (W u) k := by rw [Bn, E0]; rfl
  have c : Cn w (d + k) = Cn (W u) k := by rw [Cn, E0]; rfl
  have a' (j : 𝔐.N) (l : j < An (W u) k) : An w (d + k + j) = An (W u) (k + j) := by rw [An, E j l]; rfl
  have b' (j : 𝔐.N) (l : j < An (W u) k) : Bn w (d + k + j) = Bn (W u) (k + j) := by rw [Bn, E j l]; rfl
  have c' (j : 𝔐.N) (l : j < An (W u) k) : Cn w (d + k + j) = Cn (W u) (k + j) := by rw [Cn, E j l]; rfl
  unfold Pt
  rw [a, b, c, b' _ o4, c' _ o4, b' _ o4', c' _ o4']
  exact ⟨o1, by rw [add_assoc]; exact add_le_add_right o2 d, fun j l => by rw [a' j l]; exact o3 j l, ⟨o4, o4'⟩, o5, o6, fun j l h n => by rw [a' j (l.trans o4)]; exact o7 j l h n, fun j l h n => by rw [a' j (l.trans o4')]; exact o8 j l h n⟩
theorem Pt.mono {w k n m : 𝔐.N} (o : Pt w k n) (h : n ≤ m) : Pt w k m := ⟨o.1, o.2.1.trans h, o.2.2⟩
/-- A point without a successor, with a block of length l. -/
theorem pt_mark {w k n l : 𝔐.N} (e : nth w k = tr l 0 0) (l0 : 0 < l) (t : k + l ≤ n) (N : ∀ j, j < l → 0 < j → j + An w (k + j) ≤ l) : Pt w k n := by
  obtain ⟨a, b, c⟩ := abc e
  unfold Pt; rw [a, b, c]
  refine ⟨l0, t, fun j h => ?_, ⟨l0, l0⟩, fun h => absurd rfl h, fun h => absurd rfl h, fun j h => absurd h (RCA0.not_lt_zero _), fun j h => absurd h (RCA0.not_lt_zero _)⟩
  by_cases j0 : j = 0
  · rw [j0, _root_.add_zero, a, _root_.zero_add]
  · exact N j h (pos_iff_ne_zero.mpr j0)
/-- The first point of a term with a symbol. -/
theorem pt_root {w n b c m : 𝔐.N} (e : nth w 0 = tr n b c) (nm : n ≤ m) (bn : b < n) (cn : c < n) (N : ∀ j, j < n → 0 < j → j + An w j ≤ n) (eb : ¬ b = 0 → ∃ x, nth w b = tr x 0 0) (ec : ¬ c = 0 → ∃ x, nth w c = tr x 0 0)
    (Nb : ∀ j, j < b → 0 < j → j + An w j ≤ b) (Nc : ∀ j, j < c → 0 < j → j + An w j ≤ c) : Pt w 0 m := by
  obtain ⟨x, y, z⟩ := abc e
  unfold Pt; simp only [_root_.zero_add]; rw [x, y, z]
  refine ⟨lt_of_le_of_lt _root_.zero_le bn, nm, fun j h => ?_, ⟨bn, cn⟩, fun h => ?_, fun h => ?_, fun j a b _ => Nb j a b, fun j a b _ => Nc j a b⟩
  · by_cases j0 : j = 0
    · rw [j0, x, _root_.zero_add]
    · exact N j h (pos_iff_ne_zero.mpr j0)
  · obtain ⟨x, h⟩ := eb h; exact (abc h).2
  · obtain ⟨x, h⟩ := ec h; exact (abc h).2

set_option maxHeartbeats 2000000 in
/-- **The word of a term codes a pattern.** -/
theorem W_pt {t : 𝔐.N} (h : Fou t) : ∀ k, k < sz t → Pt (W t) k (sz t) := by
  refine strong1 (R := fun t => Fou t → ∀ k, k < sz t → Pt (W t) k (sz t)) (by rdd [sig_fo.ap1, fn_sz.app1, sig_pt.ap3, fn_W.app1]) (fun t ih h k hk => ?_) t h
  rcases fo_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · rw [sz_cc] at hk ⊢
    obtain rfl : k = 0 := by om hk
    exact pt_mark (sits_cc (sits_self (cc : 𝔐.N))) zero_lt_one' (by rw [_root_.zero_add]) fun j a b => (by om a b : False).elim
  · obtain ⟨e0, e1, S, e2⟩ := sits_gg (sits_self (gg x))
    rw [_root_.zero_add] at e1 S e2
    have T := fun j => seg (W_top hx) S (j := j)
    have A1 := (abc e1).1; have A2 := (abc e2).1
    rw [sz_gg] at hk ⊢
    by_cases k0 : k = 0
    · subst k0
      refine pt_root e0 le_rfl (by generalize sz x = p; om p) (by generalize sz x = p; om p) (fun j a b => ?_) (fun _ => ⟨_, e1⟩) (fun _ => ⟨_, e2⟩) (fun j a b => (by om a b : False).elim) fun j a b => ?_
      · by_cases j1 : j = 1; · rw [j1, A1]; generalize sz x = p; om p
        by_cases j2 : j = sz x + 1 + 1; · rw [j2, A2]
        have := T j (by om b j1) (by om a j2); om this
      · by_cases j1 : j = 1; · rw [j1, A1]; generalize sz x = p; om p
        have := T j (by om b j1) (by om a); om this
    by_cases k1 : k = 1
    · rw [k1]
      refine pt_mark e1 (by generalize sz x = p; om p) (by generalize sz x = p; om p) fun j a b => ?_
      have := T (1 + j) (by om b) (by om a); om this
    by_cases k2 : k = sz x + 1 + 1
    · rw [k2]; exact pt_mark e2 zero_lt_one' le_rfl fun j a b => (by om a b : False).elim
    obtain ⟨j, rfl⟩ := exists_add_of_le (show 1 + 1 ≤ k by om k0 k1)
    have hj : j < sz x := by om hk k2
    exact ((ih _ (lt_node _ _ _ _).2.2 hx j hj).move S hj).mono (by generalize sz x = p; om p)
  · obtain ⟨e0, S, e1, S'⟩ := sits_hh (sits_self (hh x y))
    rw [_root_.zero_add] at e1 S S'
    have T := fun j => seg (W_top hx) S (j := j); have T' := fun j => seg (W_top hy) S' (j := j)
    have A1 := (abc e1).1
    rw [sz_hh] at hk ⊢
    by_cases k0 : k = 0
    · subst k0
      refine pt_root e0 le_rfl (by generalize sz x = p; generalize sz y = q; om p q) (by generalize sz x = p; generalize sz y = q; om p q) (fun j a b => ?_) (fun _ => ⟨_, e1⟩) (fun h => absurd rfl h) (fun j a b => ?_) fun j a b => absurd a (RCA0.not_lt_zero _)
      · by_cases j1 : j = sz x + 1; · rw [j1, A1]; generalize sz x = p; generalize sz y = q; om p q
        by_cases j2 : j < sz x + 1
        · have := T j (by om b) (by om j2); om this
        · have := T' j (by om j1 j2) (by om a); om this
      · have := T j (by om b) (by om a); om this
    by_cases k1 : k = sz x + 1
    · rw [k1]
      refine pt_mark e1 (by generalize sz y = p; om p) (by generalize sz x = p; generalize sz y = q; om p q) fun j a b => ?_
      have := T' (sz x + 1 + j) (by om b) (by om a); om this
    by_cases k2 : k < sz x + 1
    · obtain ⟨j, rfl⟩ := exists_add_of_le (show 1 ≤ k by om k0)
      have hj : j < sz x := by om k2
      exact ((ih _ (lt_node _ _ _ _).1 hx j hj).move S hj).mono (by generalize sz x = p; generalize sz y = q; om p q)
    · obtain ⟨j, rfl⟩ := exists_add_of_le (show sz x + 1 + 1 ≤ k by om k1 k2)
      have hj : j < sz y := by om hk
      exact ((ih _ (lt_node _ _ _ _).2.1 hy j hj).move S' hj).mono (by generalize sz x = p; generalize sz y = q; om p q)
  · obtain ⟨e0, S, e1, S', e2, S''⟩ := sits_ff (sits_self (ff x y z))
    rw [_root_.zero_add] at e1 S S' e2 S''
    have T := fun j => seg (W_top hx) S (j := j); have T' := fun j => seg (W_top hy) S' (j := j); have T'' := fun j => seg (W_top hz) S'' (j := j)
    have A1 := (abc e1).1; have A2 := (abc e2).1
    rw [sz_ff] at hk ⊢
    by_cases k0 : k = 0
    · subst k0
      refine pt_root e0 le_rfl (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r) (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r) (fun j a b => ?_) (fun _ => ⟨_, e1⟩) (fun _ => ⟨_, e2⟩)
        (fun j a b => ?_) fun j a b => ?_
      · by_cases j1 : j = sz x + 1; · rw [j1, A1]; generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r
        by_cases j3 : j = sz x + sz y + 1 + 1; · rw [j3, A2]; generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r
        by_cases j2 : j < sz x + 1
        · have := T j (by om b) (by om j2); om this
        by_cases j4 : j < sz x + sz y + 1 + 1
        · have := T' j (by om j1 j2) (by om j4); om this
        · have := T'' j (by om j3 j4) (by om a); om this
      · have := T j (by om b) (by om a); om this
      · by_cases j1 : j = sz x + 1; · rw [j1, A1]; generalize sz x = p; generalize sz y = q; om p q
        by_cases j2 : j < sz x + 1
        · have := T j (by om b) (by om j2); om this
        · have := T' j (by om j1 j2) (by om a); om this
    by_cases k1 : k = sz x + 1
    · rw [k1]; exact pt_mark e1 zero_lt_one' (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r) fun j a b => (by om a b : False).elim
    by_cases k3 : k = sz x + sz y + 1 + 1
    · rw [k3]; exact pt_mark e2 zero_lt_one' (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r) fun j a b => (by om a b : False).elim
    by_cases k2 : k < sz x + 1
    · obtain ⟨j, rfl⟩ := exists_add_of_le (show 1 ≤ k by om k0)
      have hj : j < sz x := by om k2
      exact ((ih _ (lt_node _ _ _ _).1 hx j hj).move S hj).mono (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r)
    by_cases k4 : k < sz x + sz y + 1 + 1
    · obtain ⟨j, rfl⟩ := exists_add_of_le (show sz x + 1 + 1 ≤ k by om k1 k2)
      have hj : j < sz y := by om k4
      exact ((ih _ (lt_node _ _ _ _).2.1 hy j hj).move S' hj).mono (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r)
    · obtain ⟨j, rfl⟩ := exists_add_of_le (show sz x + sz y + 1 + 1 + 1 ≤ k by om k3 k4)
      have hj : j < sz z := by om hk
      exact ((ih _ (lt_node _ _ _ _).2.2 hz j hj).move S'' hj).mono (by generalize sz x = p; generalize sz y = q; generalize sz z = r; om p q r)
theorem W_law {t : 𝔐.N} (h : Fou t) : Lw (W t) := W_pt h
end
end LogicUnity.CrossRepo.WeakBase.PatM
