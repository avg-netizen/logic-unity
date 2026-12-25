import LogicUnity.CrossRepo.RoadWeakBaseCovUpName

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 3: each step on the names goes down

After `cover-order/PROOF.md`, Lemmas 2 to 4: here for each kind of name the value of the new name, from the values of the names of its parts. In every model of RCA₀.
* Lists: `V_one`, `V_two`, `V_drop` (one part of a list is replaced by a smaller one, by two smaller ones, or left out), `V_tail`.
* Words: `C_left`, `C_right` (one of two factors gets smaller), `L_down`, `B_down`, `B_bound` (a letter: the set gets smaller, or the bound), **`W_new`**: the set of the words over X that do not contain a·w is X₁* ∪ X₁*·X·Z, with X₁ = X/a and Z for the words that do not contain w; its value is below that of X*.
* Trees: `D_down`; **`S_same`, `S_less`, `E_less`** (Lemma 3: the cut, for r ≥ m, for r < m, and for E); **`S_new`** (Lemma 4: the quotient). `Cd u`: u is closed under all the operations below it (`cl0`, `cl1`); this holds for the values of S_F and E.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d X Y Z M T S X' Y' M' T' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob hiding V A V_def V_ne fn_V

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Lists -/

theorem V_one (h : cE (v c) (v b) = .lt) (X : 𝔐.N) : cC (V (cons c X)) (V (cons b X)) = .lt := by rw [V_cons, V_cons]; exact I_lt h _
theorem V_two (h : cE (v c) (v b) = .lt) (k : cE (v d) (v b) = .lt) (X : 𝔐.N) : cC (V (cons c (cons d X))) (V (cons b X)) = .lt := by
  rw [V_cons, V_cons, V_cons]; exact I_comm_lt h k _
theorem V_drop (b X : 𝔐.N) : cC (V X) (V (cons b X)) = .lt := by rw [V_cons]; exact I_drop _ _
theorem V_tail (b : 𝔐.N) (h : cC (V X') (V X) = .lt) : cC (V (cons b X')) (V (cons b X)) = .lt := by rw [V_cons, V_cons, I_cmp]; exact h
theorem lt_tr {s t u : 𝔐.N} (h : cC s t = .lt) (k : cC t u = .lt) : cC s u = .lt := (cC_T3 s t u).2.1 h (by rw [k]; simp)
/-- A smaller part, or the same, in front of a list that goes down. -/
theorem V_front (h : c = b ∨ cE (v c) (v b) = .lt) (k : cC (V X') (V X) = .lt) : cC (V (cons c X')) (V (cons b X)) = .lt := by
  rcases h with rfl | h
  · exact V_tail _ k
  · exact lt_tr (V_tail c k) (V_one h X)
theorem bd_V_cons : Bd (V (cons b X)) u ↔ cE (v b) u = .lt ∧ Bd (V X) u := by rw [V_cons, bd_I]

/-! ### Words -/

theorem C_left (h : cC (V X') (V X) = .lt) (Y : 𝔐.N) : cE (v (nC X' Y)) (v (nC X Y)) = .lt := by
  rw [v_nC, v_nC, H_cmp]; exact I_lt (by rw [H_cmp, h]) _
theorem C_right (X : 𝔐.N) (h : cC (V Y') (V Y) = .lt) : cE (v (nC X Y')) (v (nC X Y)) = .lt := by
  rw [v_nC, v_nC, H_cmp, I_cmp]; exact I_lt (by rw [H_cmp, h]) _
theorem L_down (h : cE (v T') (v T) = .lt) : cE (v (nL T')) (v (nL T)) = .lt := by rw [v_nL, v_nL, H_cmp]; exact I_lt h _
theorem B_down (h : cE (v T') (v T) = .lt) (n : 𝔐.N) : cE (v (nB T' n)) (v (nB T n)) = .lt := by rw [v_nB, v_nB, H_cmp]; exact I_lt h _
/-- The number d is below the bound n: n = 0, or n = k + 1 and d < k. -/
def Bl (d n : 𝔐.N) : Prop := n = 0 ∨ d + 1 < n
theorem nu_lt (h : Bl d n) : cE (nu (d + 1)) (nu n) = .lt := by
  rw [nu, if_neg (succ_ne_zero _), pd_succ, nu]
  rcases h with rfl | h
  · rw [if_pos rfl, H, Nj, F_same]
    exact (cC_T3 _ (cons (at' (F 0 0)) 0) _).2.1 (bd_rs (F_ne _ _) d) (by rw [I, Wob.ins_nil, Wob.lt_ins]; simp)
  · obtain ⟨k, rfl⟩ := (zero_or_succ n).resolve_left (fun e => not_lt_zero _ (e ▸ h))
    rw [if_neg (succ_ne_zero _), pd_succ]
    exact nj_lt (lt_of_add_lt_add_right h)
theorem B_bound (T : 𝔐.N) (h : Bl d n) : cE (v (nB T (d + 1))) (v (nB T n)) = .lt := by
  rw [v_nB, v_nB, H_cmp, I_cmp]; exact I_lt (nu_lt h) _

/-! ### Values that are closed under the operations below them -/

/-- u is closed: u = F q s with q > N₁. -/
def Cd (u : 𝔐.N) : Prop := ∃ q s, u = F q s ∧ cE (Nj 0) q = .lt
theorem nj0 : cE (0 : 𝔐.N) (Nj 0) = .lt := cE_seed (nj_ne _)
theorem cl0 (h : Cd u) (k : Bd s u) : cE (H 0 s) u = .lt := by
  obtain ⟨q, s', rfl, l⟩ := h; exact H_less (cE_lt_trans nj0 l) k
theorem cl1 (h : Cd u) (k : Bd s u) : cE (H (Nj 0) s) u = .lt := by
  obtain ⟨q, s', rfl, l⟩ := h; exact H_less l k
theorem cl_nu (h : Cd u) (n : 𝔐.N) : cE (nu n) u = .lt := by
  unfold nu; split_ifs
  · refine cl0 h (bd_I.mpr ⟨?_, bd_nil _⟩)
    obtain ⟨q, s', rfl, l⟩ := h; exact F_less (cE_lt_trans nj0 l) (bd_nil _)
  · obtain ⟨q, s', rfl, l⟩ := h; exact F_less (cE_lt_trans nj0 l) (bd_rs (F_ne _ _) _)
section
variable (h : Cd u)
include h
theorem cl_C (k : Bd (V X) u) (l : Bd (V Y) u) : cE (v (nC X Y)) u = .lt := by
  rw [v_nC]; exact cl0 h (bd_I.mpr ⟨cl0 h k, bd_I.mpr ⟨cl0 h l, bd_nil _⟩⟩)
theorem cl_L (k : cE (v T) u = .lt) : cE (v (nL T)) u = .lt := by rw [v_nL]; exact cl0 h (bd_I.mpr ⟨k, bd_nil _⟩)
theorem cl_B (k : cE (v T) u = .lt) (n : 𝔐.N) : cE (v (nB T n)) u = .lt := by rw [v_nB]; exact cl0 h (bd_I.mpr ⟨k, bd_I.mpr ⟨cl_nu h n, bd_nil _⟩⟩)
theorem cl_W (k : Bd (V X) u) : cE (v (nW X)) u = .lt := by rw [v_nW]; exact cl1 h k
theorem cl_D (k : Bd (V X) u) : cE (v (nD X)) u = .lt := by rw [v_nD]; exact cl0 h k
end

/-! ### All words over a set -/

/-- The words over X without a·w: X₁* ∪ X₁*·X·Z, with X₁ for X/a and Z for the words without w. -/
def nw (X X₁ Z : 𝔐.N) : 𝔐.N := cons (nW X₁) (cons (nC (cons (nW X₁) 0) (cons (nC X Z) 0)) 0)
/-- **The step in X\*.** -/
theorem W_new {X₁ : 𝔐.N} (h : cC (V X₁) (V X) = .lt) (k : Bd (V Z) (v (nW X))) : Bd (V (nw X X₁ Z)) (v (nW X)) := by
  have a : cE (v (nW X₁)) (v (nW X)) = .lt := by rw [v_nW, v_nW, H_cmp, h]
  have b : Bd (V X) (v (nW X)) := by rw [v_nW]; exact bd_H (ks_V X) _
  have z {s : 𝔐.N} (h : Bd s (v (nW X))) : cE (H 0 s) (v (nW X)) = .lt := by rw [v_nW] at h ⊢; exact H_less nj0 h
  rw [nw, bd_V_cons, bd_V_cons, V_nil]
  refine ⟨a, ?_, bd_nil _⟩
  rw [v_nC, V_cons, V_nil, V_cons, V_nil, v_nC]
  exact z (bd_I.mpr ⟨z (bd_I.mpr ⟨a, bd_nil _⟩), bd_I.mpr ⟨z (bd_I.mpr ⟨z (bd_I.mpr ⟨z b, bd_I.mpr ⟨z k, bd_nil _⟩⟩), bd_nil _⟩), bd_nil _⟩⟩)

/-! ### Trees -/

theorem D_down (h : cC (V X') (V X) = .lt) : cE (v (nD X')) (v (nD X)) = .lt := by rw [v_nD, v_nD, H_cmp, h]
theorem cd_S (m M : 𝔐.N) : Cd (v (nS m M)) := ⟨Nj (m + 1), _, by rw [v_nS]; rfl, nj_lt (_root_.zero_le.trans_lt (lt_succ_self m))⟩
theorem cd_E : Cd (v (0 : 𝔐.N)) := ⟨Cml.Om, 0, by rw [v_E]; rfl, nj_om _⟩
/-- The segments of S_F are below S_F. -/
theorem bd_S (m M : 𝔐.N) : Bd (V M) (v (nS m M)) := by rw [v_nS]; exact bd_H (ks_V M) _
/-- The set of a segment is below the segment. -/
theorem seg_lt (h : cE (v (nB T n)) u = .lt) : cE (v T) u = .lt := by
  refine cE_lt_trans ?_ h
  rw [v_nB]; exact (bd_I.mp (bd_H (ks_I (kx_v T) (ks_I (kx_nu n) ks_nil)) 0)).1
/-- **Lemma 3, r ≥ m.** The number m stays, and the segments go down. -/
theorem S_same (m : 𝔐.N) (h : cC (V M') (V M) = .lt) : cE (v (nS m M')) (v (nS m M)) = .lt := by rw [v_nS, v_nS, H_cmp, h]
/-- **Lemma 3, r < m.** The new segments may be anything below v(S_F). -/
theorem S_less (h : r < m) (k : Bd (V M') (v (nS m M))) : cE (v (nS r M')) (v (nS m M)) = .lt := by
  rw [v_nS] at k; rw [v_nS, v_nS]; exact H_less (nj_lt (add_lt_add_left h 1)) k
/-- Lemma 3 for E. -/
theorem E_less (r : 𝔐.N) (k : Bd (V M') (v 0)) : cE (v (nS r M')) (v 0) = .lt := by
  rw [v_E] at k; rw [v_nS, v_E]; exact H_less (nj_om _) k
/-- The segment that contains r is cut into two. -/
theorem seg_cut (h : cE (v T') (v T) = .lt) (k : Bl r n) (M : 𝔐.N) : cC (V (cons (nB T' n) (cons (nB T (r + 1)) M))) (V (cons (nB T n) M)) = .lt := V_two (B_down h n) (B_bound T k) M
/-- The words of S_F/t, with C for the cut and B for S_F/t₂, read from the root: blocks "letters of C, then a label of B"; at the end letters of C. -/
def nq (B C : 𝔐.N) : 𝔐.N := nD (cons (nC (cons (nW (cons (nC (cons (nW (cons (nL C) 0)) 0) (cons (nB B 0) 0)) 0)) 0) (cons (nW (cons (nL C) 0)) 0)) 0)
/-- **Lemma 4**: the value of S_F/t is below that of S_F, or of E. -/
theorem S_new {B C : 𝔐.N} (h : Cd u) (b : cE (v B) u = .lt) (c : cE (v C) u = .lt) : cE (v (nq B C)) u = .lt := by
  have o {x : 𝔐.N} (k : cE (v x) u = .lt) : Bd (V (cons x 0)) u := bd_V_cons.mpr ⟨k, by rw [V_nil]; exact bd_nil _⟩
  have q := o (cl_W h (o (cl_L h c)))
  exact cl_D h (o (cl_C h (o (cl_W h (o (cl_C h q (o (cl_B h b 0)))))) q))

end LogicUnity.CrossRepo.WeakBase.Cup
