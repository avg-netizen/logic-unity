import LogicUnity.CrossRepo.RoadWeakBaseKpiCap
import LogicUnity.CrossRepo.RoadWeakBaseFnlMain

/-!
# WEAK BASE: a bound for the finite sequences of tapes, in every model of RCA₀

* `Rp c m`: the list of m times c, a function of the model. **`le_rp`**: a list with at most m entries, all ≤ c, has a code ≤ Rp c m. No comprehension beyond RCA₀ is used; `list_cap` of `RoadWeakBaseKpiCap` used Σ⁰₁ comprehension for the weaker statement that there is a bound.
* `cap N`: an explicit function. **`le_cap`**: a recognized tape with at most N rows has a code ≤ cap N.
* **`good_iff`**: for a bound b(i) ≤ M on the number of rows of the member number i < n, "each sequence of n tapes within the bound has a good pair" is equivalent to the same for the lists with a code ≤ Rp (cap M) n. So the quantifier over the sequences is bounded.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Kpi RCA0 Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical in
theorem Rp_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ c m, A c m = if m = 0 then 0 else cons c (A c (pd m)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c m s => if m = 0 then 0 else cons c (ent s (pair c (pd m)))) (.ite (by rdd) (.const _) (by gdd))
  refine ⟨F, hF, fun c m => ?_⟩
  obtain ⟨s, h, val⟩ := e c m
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) c)]
/-- **The list of m times c.** -/
noncomputable def Rp (c m : 𝔐.N) : 𝔐.N := Rp_ex.choose c m
theorem fn_Rp : Fn fun v : Fin 2 → 𝔐.N => Rp (v 0) (v 1) := Rp_ex.choose_spec.1
open Classical in
theorem Rp_def (c m : 𝔐.N) : Rp c m = if m = 0 then 0 else cons c (Rp c (pd m)) := Rp_ex.choose_spec.2 c m
theorem Rp_succ (c m : 𝔐.N) : Rp c (m + 1) = cons c (Rp c m) := by rw [Rp_def, if_neg (succ_ne_zero _), pd_succ]

/-- **Lists with at most m entries, all ≤ c, have a code ≤ Rp c m.** -/
theorem le_rp {c m Z : 𝔐.N} (h : Ls Z) (l : leng Z ≤ m) (k : ∀ n, n < leng Z → nth Z n ≤ c) : Z ≤ Rp c m := by
  refine strong2 (R := fun m Z => Ls Z → leng Z ≤ m → (∀ n, n < leng Z → nth Z n ≤ c) → Z ≤ Rp c m) (by rdd [sig_ls.ap1, fn_leng.app1, fn_nth.app2, fn_Rp.app2]) (fun m ih Z h l k => ?_) m Z h l k
  by_cases Z0 : Z = 0
  · rw [Z0]; exact _root_.zero_le
  have e := leng_ne Z0
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact absurd (leng_eq_zero.mp (le_antisymm l _root_.zero_le)) Z0
  rw [Rp_succ, (ls_ne h Z0).1]
  refine cons_mono ?_ (ih m (lt_succ_self m) _ (ls_ne h Z0).2 (le_of_add_le_add_right (e ▸ l)) fun n hn => ?_)
  · rw [← Skl.nth_hd Z0]; exact k 0 (by rw [e]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
  · rw [← nth_ne Z0]; exact k _ (by rw [e]; exact add_lt_add_left hn 1)

/-- **The bound for the tapes with at most N rows.** -/
noncomputable def cap (N : 𝔐.N) : 𝔐.N := app stm (Rp (cons (Rp (nu 5 + N) (nu 6)) (nu 3)) N)
/-- **A recognized tape with at most N rows has a code ≤ cap N.** -/
theorem le_cap {N U : 𝔐.N} (l : Ls U) (h : Rcg U) (k : leng U ≤ N) : U ≤ cap N := by
  have e := (Rco.rcg_rows l h).1
  have B := sb_RR (srcT U) (srcT_leg U) 0
  have q : leng (RR 0 (srcT U)) ≤ N := by
    refine le_trans ?_ k
    conv_rhs => rw [← e, Skl.leng_app]
    exact le_add_self
  have m {Z : 𝔐.N} (h : Z ≤ Rp (cons (Rp (nu 5 + N) (nu 6)) (nu 3)) N) : app stm Z ≤ cap N := by
    have c (x : 𝔐.N) {y y' : 𝔐.N} (h : y ≤ y') : cons x y ≤ cons x y' := cons_mono le_rfl h
    simp only [cap, stm, li, app_cons, app_nil]
    exact c _ (c _ (c _ h))
  conv_lhs => rw [← e]
  refine m (le_rp B.1 q fun n hn => ?_)
  obtain ⟨w, h1, h2, h3⟩ := B.2 n hn
  rw [w.1]
  exact cons_mono (le_rp w.2 h2 fun i hi => (h3 i hi).trans (add_le_add_right (hn.le.trans q) _)) h1

/-- The first n values ≤ c of a sequence, as a list. -/
theorem list_of (s c n : 𝔐.N) (h : ∀ i, i < n → ent s i ≤ c) : ∃ L, L ≤ Rp c n ∧ ∀ i, i < n → nth L i = ent s i := by
  have key : ∀ m, m ≤ n → ∃ L, L < Rp c m + 1 ∧ (Ls L ∧ leng L = m ∧ ∀ i, i < m → nth L i = ent s i) := by
    refine strong1 (R := fun m => m ≤ n → ∃ L, L < Rp c m + 1 ∧ (Ls L ∧ leng L = m ∧ ∀ i, i < m → nth L i = ent s i)) (by rdd [fn_Rp.app2, sig_ls.ap1, fn_leng.app1, fn_nth.app2]) fun m ih l => ?_
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · exact ⟨0, (lt_succ_le _ _).mpr _root_.zero_le, ls_nil, leng_nil, fun i hi => absurd hi (not_lt_zero _)⟩
    have lm : m < n := lt_of_lt_of_le (lt_succ_self m) l
    obtain ⟨L, -, a, b, e⟩ := ih m (lt_succ_self m) lm.le
    have a' : Ls (snc L (ent s m)) := by rw [snc]; exact ls_app a (ls_cons.mpr ls_nil)
    have b' : leng (snc L (ent s m)) = m + 1 := by rw [leng_snc, b]
    have e' : ∀ i, i < m + 1 → nth (snc L (ent s m)) i = ent s i := fun i hi => by
      rw [snc]
      rcases ((lt_succ_le _ _).mp hi).lt_or_eq with q | rfl
      · rw [nth_app1 (by rw [b]; exact q)]; exact e i q
      · have := nth_app2 L (cons (ent s i) 0) 0
        rw [_root_.add_zero, b, nth_zero] at this; exact this
    exact ⟨_, (lt_succ_le _ _).mpr (le_rp a' b'.le fun i hi => by rw [b'] at hi; rw [e' i hi]; exact h i (hi.trans_le l)), a', b', e'⟩
  obtain ⟨L, l, -, -, e⟩ := key n le_rfl
  exact ⟨L, (lt_succ_le _ _).mp l, e⟩

/-- **Each sequence of n tapes with at most b(i) rows has a good pair**, with a bounded quantifier for the sequence. -/
def Good (b : 𝔐.N → 𝔐.N) (M n : 𝔐.N) : Prop :=
  ∀ L, L < Rp (cap M) n + 1 → (∀ i, i < n → Ls (nth L i) ∧ Rcg (nth L i) ∧ leng (nth L i) ≤ b i) → ∃ i, i < n ∧ ∃ j, j < n ∧ (i < j ∧ Cov (nth L i) (nth L j))
theorem good_iff {b : 𝔐.N → 𝔐.N} {M n : 𝔐.N} (hM : ∀ i, i < n → b i ≤ M) :
    (∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ b i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j)) ↔ Good b M n := by
  constructor
  · intro H L _ h
    have sp := mkS_spec (𝔐 := 𝔐) (g := fun i => nth L i) (by rdd [fn_nth.app2]) n
    obtain ⟨i, j, l, l', c⟩ := H (mkS n fun i => nth L i) fun i hi => by rw [sp.2.2 i hi]; exact h i hi
    rw [sp.2.2 i (l.trans l'), sp.2.2 j l'] at c
    exact ⟨i, l.trans l', j, l', l, c⟩
  · intro H s h
    obtain ⟨L, l, e⟩ := list_of s (cap M) n fun i hi => le_cap (h i hi).1 (h i hi).2.1 ((h i hi).2.2.trans (hM i hi))
    obtain ⟨i, hi, j, hj, l', c⟩ := H L ((lt_succ_le _ _).mpr l) fun i hi => by rw [e i hi]; exact h i hi
    rw [e i hi, e j hj] at c
    exact ⟨i, j, l', hj, c⟩

/-- The two bounds of the finite forms are bounded for i < n. -/
theorem lin_top (k n i : 𝔐.N) (h : i < n) : k + i ≤ k + n := add_le_add_right h.le k
theorem exp_top (k n i : 𝔐.N) (h : i < n) : pw (1 + 1) (pw k (i + 1)) ≤ pw (1 + 1) (pw (k + 1) n) :=
  pw_le le_add_self ((pw_base le_self_add _).trans (pw_le le_add_self ((succ_le _ _).mpr h)))
/-- **The finite form with k + i rows, and the one with 2^(k^(i+1)) rows, with bounded quantifiers behind ∀k ∃n.** -/
theorem flm_iff : Fnl.Flm 𝔐 ↔ ∀ k : 𝔐.N, ∃ n : 𝔐.N, Good (fun i => k + i) (k + n) n := forall_congr' fun k => exists_congr fun n => good_iff (lin_top k n)
theorem ffm_iff : Ffm 𝔐 ↔ ∀ k : 𝔐.N, ∃ n : 𝔐.N, Good (fun i => pw (1 + 1) (pw k (i + 1))) (pw (1 + 1) (pw (k + 1) n)) n := forall_congr' fun k => exists_congr fun n => good_iff (exp_top k n)

end LogicUnity.CrossRepo.WeakBase.Fnf.Pit
