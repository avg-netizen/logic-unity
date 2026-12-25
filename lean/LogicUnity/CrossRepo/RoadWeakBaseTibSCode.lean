import LogicUnity.CrossRepo.RoadWeakBaseRasRed
import LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsTree

/-!
# WEAK BASE, the system S + TI along canonical codes, with clauses for the order: sizes of codes, in every model of RCA₀

`RoadWeakBaseTibCode` for the system of `RoadWeakBaseRasDrv`. Made by a script, with the same names, in the namespace `Ras.Tib`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ras.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gts.Fns (bB pw_two cons_sq three_sq cons_P sq_ge ndN_P cz L_le)
open LogicUnity.CrossRepo.WeakBase.Gts (le_pd)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The table of the clauses is bounded by a power of its argument -/

open LogicUnity.CrossRepo.WeakBase.Ras.Pg (evl)
/-- The degree of an expression. -/
def dg : Pg → ℕ
  | .a => 1 | .n k => k + 1 | .s e => dg e + 1 | .p e => dg e | .c e q => 2 * max (dg e) (dg q) + 2 | .h e => dg e | .t e => dg e | .l _ _ c d => max (dg c) (dg d) | .f _ _ => 1
theorem pgs_dg : ∀ e ∈ pgs, dg e ≤ 31 := by decide +kernel
section
variable {P A B : 𝔐.N}
theorem P1 (h : 1 + 1 + 1 ≤ P) : 1 ≤ P := ((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans h
theorem np_one (h : 1 ≤ P) (d : ℕ) : 1 ≤ P ^ d := by
  induction d with
  | zero => rw [pow_zero]
  | succ d i => rw [pow_succ]; exact (mul_one (1 : 𝔐.N)).symm.le.trans (mul_le _ _ _ _ i h)
theorem np_le (h : 1 ≤ P) {a b : ℕ} (l : a ≤ b) : P ^ a ≤ P ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add]; exact (mul_one _).symm.le.trans (mul_le _ _ _ _ le_rfl (np_one h d))
theorem np_three (h : 1 + 1 + 1 ≤ P) {m : ℕ} (a : A ≤ P ^ m) (b : B ≤ P ^ m) : A + B + 1 ≤ P ^ (m + 1) := by
  refine (add_le_add (add_le_add a b) (np_one (P1 h) m)).trans ?_
  rw [pow_succ]; exact (by ring : P ^ m + P ^ m + P ^ m = P ^ m * (1 + 1 + 1)).le.trans (mul_le _ _ _ _ le_rfl h)
theorem np_succ (h : 1 + 1 + 1 ≤ P) {m : ℕ} (a : A ≤ P ^ m) : A + 1 ≤ P ^ (m + 1) := (add_le_add_left (le_self_add : A ≤ A + A) 1).trans (np_three h a a)
theorem onum_le (r : Ordering) : (onum r : 𝔐.N) ≤ 1 + 1 := by cases r <;> simp only [onum] <;> first | exact zero_le | exact le_self_add | exact le_rfl
theorem ind_le (Q : Prop) : (ind Q : 𝔐.N) ≤ 1 + 1 := by unfold ind; split_ifs; exacts [le_self_add, zero_le]
theorem Fs_le (j : ℕ) (x : 𝔐.N) : Fs j x ≤ 1 + 1 := by unfold Fs; split <;> first | exact onum_le _ | exact ind_le _ | exact zero_le
/-- **An expression has at x at most the value P^d**, d its degree, for x ≤ P and 3 ≤ P. -/
theorem evl_dg (h : 1 + 1 + 1 ≤ P) {x : 𝔐.N} (hx : x ≤ P) (e : Pg) : evl Fs x e ≤ P ^ dg e := by
  have o := P1 h
  induction e with
  | a => simpa only [evl, dg, pow_one] using hx
  | n k =>
    simp only [evl, dg]
    induction k with
    | zero => rw [L0]; exact zero_le
    | succ k i => rw [show (L (k + 1) : 𝔐.N) = L k + 1 by simp only [L]; push_cast; rfl]; exact np_succ h i
  | s e i => simp only [evl, dg]; exact np_succ h i
  | p e i => simp only [evl, dg]; exact (pd_le _).trans i
  | h e i => simp only [evl, dg]; exact (hd_le _).trans i
  | t e i => simp only [evl, dg]; exact (tl_le _).trans i
  | c e q i j =>
    simp only [evl, dg]
    have t := np_three h (i.trans (np_le o (le_max_left _ (dg q)))) (j.trans (np_le o (le_max_right (dg e) _)))
    refine (cons_sq _ _).trans ((mul_le _ _ _ _ t t).trans (le_of_eq ?_))
    rw [← pow_add]; congr 1; omega
  | l x1 x2 x3 x4 _ _ i j => simp only [evl, dg]; split_ifs; exacts [i.trans (np_le o (le_max_left _ _)), j.trans (np_le o (le_max_right _ _))]
  | f j e _ => simp only [evl, dg, pow_one]; exact (Fs_le j _).trans (le_self_add.trans h)
theorem tbl_le (h : 1 + 1 + 1 ≤ P) {y : 𝔐.N} (hy : y ≤ P) : ∀ l : List Pg, (∀ e ∈ l, dg e ≤ 31) → tbl l y ≤ P ^ 31 := by
  intro l
  induction l with
  | nil => intro _; exact zero_le
  | cons e l i =>
    intro w; rw [tbl]; split_ifs
    · exact (evl_dg h ((tl_le _).trans hy) e).trans (np_le (P1 h) (w e (List.mem_cons_self ..)))
    · exact i fun q m => w q (List.mem_cons_of_mem _ m)
theorem tab_le (h : 1 + 1 + 1 ≤ P) {y : 𝔐.N} (hy : y ≤ P) : tab y ≤ P ^ 31 := tbl_le h hy pgs pgs_dg
theorem np_bB (P : 𝔐.N) : P ^ 32 = pw P bB := by rw [bB, ← pw_mul, ← pw_mul, ← pw_mul, ← pw_mul, pw_two, pw_two, pw_two, pw_two, pw_two]; ring
/-- **The function of the order is bounded by a power of its first argument.** -/
theorem chi_le (h : 1 + 1 + 1 ≤ P) {a : 𝔐.N} (ha : a ≤ P) (b : 𝔐.N) : chi a b + 1 ≤ P ^ 32 := by
  have o := P1 h
  have T : (1 : 𝔐.N) + 1 + 1 ≤ P ^ 31 := h.trans ((pow_one P).symm.le.trans (np_le o (by norm_num)))
  have k : chi a b ≤ tab a + (1 + 1) := by unfold chi; split_ifs; exacts [(le_self_add : (1 : 𝔐.N) ≤ 1 + 1).trans le_add_self, le_rfl, zero_le]
  refine (add_le_add_left k 1).trans ((by ring : tab a + (1 + 1) + 1 = tab a + (1 + 1 + 1)).le.trans ((add_le_add (tab_le h ha) T).trans ?_))
  rw [pow_succ]
  exact (by ring : P ^ 31 + P ^ 31 = P ^ 31 * (1 + 1)).le.trans (mul_le _ _ _ _ le_rfl (le_self_add.trans h))
end

/-! ### Codes of nodes -/

section
variable {P M l x y a b c e k v w C ρ : 𝔐.N}
/-- The same with the values of closed terms. -/
theorem mk_P (h : 1 + 1 + 1 ≤ P) (hl : l ≤ P) (hx : x ≤ P) (hy : y ≤ P) : mk l x y ≤ pw (pw P bB) bB := by
  have s := sq_ge h
  have px {z : 𝔐.N} (e : z = cst (p1 z)) (k : z ≤ P) : p1 z ≤ P := (p1_lt (by rw [e]; exact nd_ne _ _ _)).le.trans k
  have q {c : 𝔐.N} (hc : c ≤ P * P) : (cst c : 𝔐.N) ≤ pw P bB := by
    refine (ndN_P (h.trans s) zero_le hc zero_le (l := 0) |>.2 |> fun k => (show (cst c : 𝔐.N) = ndN 0 c 0 by change ndN (L 0) c 0 = _; simp [L]).le.trans k).trans (le_of_eq ?_)
    rw [bB, ← pw_mul, ← pw_mul, ← pw_mul, ← pw_mul, pw_two, pw_two, pw_two, pw_two, pw_two]
  have o : 1 ≤ P := ((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans h
  have T2 : (1 : 𝔐.N) + 1 ≤ 1 + 1 + 1 := le_self_add
  have U {c : 𝔐.N} (hc : c ≤ pw P bB) : c ≤ pw (pw P bB) bB := by
    have w : 1 ≤ pw P bB := one_le_pw o _
    refine hc.trans ((pw_one _).symm.le.trans (pw_le w ?_))
    exact (le_iff _ _).mpr ⟨(1 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1) + 1)) + (1 + 1 + 1), by unfold bB; ring⟩
  unfold mk; split_ifs with h1 h2 h3 h4
  · exact U (q ((add_le_add_left (_root_.add_zero _).symm.le 1).trans (three_sq h (px h1.2 hx) zero_le)))
  · exact U (q (le_self_add.trans (three_sq h (px h2.2.1 hx) (px h2.2.2 hy))))
  · exact U (q (mul_le _ _ _ _ (px h3.2.1 hx) (px h3.2.2 hy)))
  · have c := (le_self_add.trans (chi_le h (px h4.2.1 hx) (p1 y)))
    rw [np_bB] at c
    have o' : (1 : 𝔐.N) + 1 + 1 ≤ pw P bB := h.trans (by rw [← np_bB]; exact (pow_one P).symm.le.trans (np_le o (by norm_num)))
    exact (show (cst _ : 𝔐.N) = ndN 0 _ 0 by change ndN (L 0) _ 0 = _; simp [L]).le.trans (ndN_P o' zero_le c zero_le).1
  · exact U (ndN_P h hl hx hy).1

/-! ### Values -/

theorem lab_le (h : Lf l ∨ Bin l ∨ Qu l) : l ≤ L 20 := by
  rcases h with h | h | h <;> obtain ⟨j, rfl, h⟩ := h.lab <;> exact L_le (by omega)
theorem nrm_le (h : emp ≤ M) (k : y ≤ M) : nrm y ≤ M := by unfold nrm; split_ifs; exacts [k, h]
/-- **The value of x under ρ is at most (mx ρ + c₀)^(32^x)**, for terms, set terms and formulas. -/
theorem ev_leS (ρ x : 𝔐.N) : ev ρ x ≤ pw (mx ρ + cz) (pw bB x) := by
  have M3 : 1 + 1 + 1 ≤ mx ρ + cz := le_add_self.trans le_add_self
  have ML : L 20 ≤ mx ρ + cz := (le_self_add.trans le_self_add).trans le_add_self
  have Me : emp ≤ mx ρ + cz := (le_add_self.trans le_self_add).trans le_add_self
  have M1 : 1 ≤ mx ρ + cz := ((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans M3
  have M2 : 1 + 1 ≤ mx ρ + cz := (le_self_add : (1 : 𝔐.N) + 1 ≤ 1 + 1 + 1).trans M3
  have B2 : (1 : 𝔐.N) + 1 ≤ bB := (le_iff _ _).mpr ⟨(1 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1) + 1)) + (1 + 1), by unfold bB; ring⟩
  have B1 : (1 : 𝔐.N) ≤ bB := le_self_add.trans B2
  have hg (a : 𝔐.N) : get ρ a ≤ mx ρ + cz := (get_le ρ a).trans le_self_add
  generalize mx ρ + cz = M at *
  have MP {e : 𝔐.N} (h : 1 ≤ e) : M ≤ pw M e := (pw_one M).symm.le.trans (pw_le M1 h)
  -- one step: parts up to M^e, e ≤ 32^y with y + 1 ≤ x
  have up {e x z : 𝔐.N} (x0 : x ≠ 0) (he : e ≤ pw bB (pd x)) (h : z ≤ pw (pw M e) bB) : z ≤ pw M (pw bB x) := by
    refine h.trans ?_
    rw [pw_mul]; refine pw_le M1 ?_
    conv_rhs => rw [← pd_add x0, pw_succ]
    exact mul_le _ _ _ _ he le_rfl
  have below {x y : 𝔐.N} (x0 : x ≠ 0) (h : y < x) : pw bB y ≤ pw bB (pd x) := pw_le B1 (le_pd h)
  have E1 (y : 𝔐.N) : 1 ≤ pw bB y := one_le_pw B1 y
  refine strong1 (R := fun x => ev ρ x ≤ pw M (pw bB x)) (by gdd [fn_ev.app2, fn_pw.app2]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, ev_zero]; exact zero_le
  have i1 := (ih _ (p1_lt x0)).trans (pw_le M1 (below x0 (p1_lt x0)))
  have i2 := (ih _ (p2_lt x0)).trans (pw_le M1 (below x0 (p2_lt x0)))
  have Q := MP (E1 (pd x))
  by_cases h1 : Lf (hd x)
  · have e : x ≤ pw bB (pd x) := by conv_lhs => rw [← pd_add x0]
                                    exact lt_pw B2 _
    have x1 : 1 ≤ x := one_le_of x0
    have W := MP x1
    have px : p1 x ≤ pw M x := (p1_lt x0).le.trans (le_self_add.trans (lt_pw M2 x))
    have nodes (j : ℕ) (hj : j < 20) {c : 𝔐.N} (hc : c ≤ pw M x) : nd j c 0 ≤ pw M (pw bB x) := up x0 e (ndN_P (M3.trans W) (((L_le hj).trans ML).trans W) hc zero_le).1
    rw [ev_lf x0 h1, evG]; split_ifs
    · exact nodes 0 (by omega) px
    · exact nodes 0 (by omega) ((hg _).trans W)
    · exact nodes 2 (by omega) px
    · exact (nrm_le Me (hg _)).trans (MP (E1 x))
    · exact nodes 14 (by omega) px
  by_cases h2 : Bin (hd x)
  · rw [ev_bin x0 h2]; refine up x0 le_rfl ?_
    have hp : hd x ≤ pd x := fst_le _
    have p0 : pd x ≠ 0 := fun e => by
      rw [e] at hp
      obtain ⟨j, e', h⟩ := h2.lab
      rw [e', ← L0] at hp
      exact absurd hp (not_le.mpr (by obtain ⟨d, rfl⟩ : ∃ d, j = 0 + d + 1 := ⟨j - 1, by omega⟩; exact L_lt 0 d))
    have tp : tl x ≤ pd x := snd_le _
    have b1 : p1 x ≤ pd (pd x) := by
      by_cases t0 : tl x = 0
      · unfold p1; rw [t0]; exact (hd_le _).trans zero_le
      · exact le_pd ((hd_lt t0).trans_le tp)
    have b2 : Gtz.p2 x ≤ pd (pd x) := by
      by_cases t0 : tl x = 0
      · unfold Gtz.p2; rw [t0]; exact (tl_le _).trans zero_le
      · exact le_pd ((tl_lt t0).trans_le tp)
    have Q' := MP (E1 (pd (pd x)))
    have k := mk_P (M3.trans Q') (((lab_le (.inr (.inl h2))).trans ML).trans Q') ((ih _ (p1_lt x0)).trans (pw_le M1 (pw_le B1 b1))) ((ih _ (p2_lt x0)).trans (pw_le M1 (pw_le B1 b2)))
    have w : pw bB (pd (pd x)) * bB = pw bB (pd x) := by rw [← pw_succ, pd_add p0]
    exact k.trans (le_of_eq (congrArg (fun z => pw z bB) ((pw_mul _ _ _).trans (congrArg (pw M) w))))
  by_cases h3 : Qu (hd x)
  · rw [ev_qu x0 h3]; exact up x0 le_rfl (ndN_P (M3.trans Q) (((lab_le (.inr (.inr h3))).trans ML).trans Q) i1 zero_le).1
  · rw [ev_junk h1 h2 h3]; exact zero_le

/-! ### Ranks -/

/-- The rank is at most the code. -/
theorem fr_le (x : 𝔐.N) : fr x ≤ x := by
  refine strong1 (R := fun x => fr x ≤ x) (by gdd [fn_fr.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, fr_zero]
  have i1 := (ih _ (p1_lt x0)).trans_lt (p1_lt x0)
  have i2 := (ih _ (p2_lt x0)).trans_lt (p2_lt x0)
  rw [fr_def x0, frT]; split_ifs
  exacts [(lt_succ_le _ _).mp (add_lt_add_left i2 1), (lt_succ_le _ _).mp (add_lt_add_left i1 1), (lt_succ_le _ _).mp (add_lt_add_left i1 1), i1.le, (lt_succ_le _ _).mp (add_lt_add_left i2 1), zero_le]
/-- **A value in place of a variable adds at most its own rank.** -/
theorem fr_rep_le (b : Bool) (v x k : 𝔐.N) : fr (rep b v k x) ≤ fr x + fr v := by
  have s {a c : 𝔐.N} (h : a ≤ c + fr v) : a + 1 ≤ c + 1 + fr v := (add_le_add_left h 1).trans (by rw [add_right_comm])
  refine sb_ind (R := fun x k => fr (rep b v k x) ≤ fr x + fr v) (by gdd [(fn_rep b).app3, fn_fr.app1]) ?_ ?_ ?_ ?_ ?_ x k
  · intro k; rw [rep_zero, fr_zero]; exact zero_le
  · intro x k x0 h
    obtain ⟨j, e, h'⟩ := h.lab
    rw [rep_lf x0 h, insG]; split_ifs
    · rw [snd_pair]; exact le_add_self
    · exact le_self_add
  · intro x k x0 h i i'
    rw [rep_bin x0 h]; obtain ⟨j, e, h⟩ := h.lab
    by_cases l : j < 6 ∨ j = 19
    · obtain ⟨i, li, hi⟩ := lab_mk (rep b v k (p1 x)) (rep b v k (Gtz.p2 x)) l
      rw [e, fr_lab hi (by omega)]; exact zero_le
    · rw [fr_def x0, frT, e, mk_ndN (by omega), fr_def (nd_ne _ _ _), frT]
      simp only [hd_nd, p1_nd, p2_nd]
      split_ifs
      all_goals first
        | exact zero_le
        | exact s i'
        | exact s i
        | exact i
        | exact s (i'.trans (add_le_add_left (le_of_lt (not_le.mp ‹_›)) _))
        | exact s (i.trans (add_le_add_left ‹_› _))
  · intro x k x0 h i
    rw [rep_qu x0 h]; obtain ⟨j, e, h⟩ := h.lab
    rw [fr_def x0, frT, e, ndN_L, fr_def (nd_ne _ _ _), frT]
    simp only [hd_nd, p1_nd, p2_nd, L_inj]
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exacts [s (i _), s (i _), i _, s (i _), s (i _)]
  · intro x k h1 h2 h3; rw [rep_junk h1 h2 h3, fr_zero]; exact zero_le
theorem fr_nrm (y : 𝔐.N) : fr (nrm y) ≤ y := by unfold nrm; split_ifs; exacts [fr_le y, by rw [emp, fr_Cm, fr_Ne]; exact zero_le]
/-- **The rank of the part number w of C** is at most fr C + w. -/
theorem fr_Sub (h : Cj C ∨ Dj C) (w : 𝔐.N) : fr (Sub C w) ≤ fr C + w := by
  have a {x y z : 𝔐.N} (h : z = x ∨ z = y) : z ≤ max x y + 1 + w := (h.elim (fun h => h ▸ le_max_left _ _) fun h => h ▸ le_max_right _ _ : z ≤ max x y).trans (le_self_add.trans le_self_add)
  have b (F : 𝔐.N) : fr F ≤ fr F + 1 + w := le_self_add.trans le_self_add
  have d (F : 𝔐.N) : fr (rep true (nrm w) 0 F) ≤ fr F + 1 + w := (fr_rep_le _ _ _ _).trans (add_le_add le_self_add (fr_nrm w))
  rcases h with h | h
  · rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> rw [h]
    · rw [sub_An, fr_An]; split_ifs; exacts [a (.inl rfl), a (.inr rfl)]
    · rw [sub_Al, fr_Al, fr_rep (fr_cst _)]; exact b _
    · rw [sub_As, fr_As]; exact d _
    · rw [sub_El, fr_El, fr_Cm, fr_rep (fr_cst _)]; exact b _
  · rcases dj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -, k'⟩ <;> rw [h]
    · rw [sub_Or, fr_Or]; split_ifs; exacts [a (.inl rfl), a (.inr rfl)]
    · rw [sub_Ex, fr_Ex, fr_rep (fr_cst _)]; exact b _
    · rw [sub_Es, fr_Es]; exact d _
    · rw [sub_Nl, fr_Nl, fr_Cm, (w_ng _ _ _ (cl_part _ k')).2.2.2, fr_rep (fr_cst _)]; exact b _
end
end LogicUnity.CrossRepo.WeakBase.Ras.Tib
