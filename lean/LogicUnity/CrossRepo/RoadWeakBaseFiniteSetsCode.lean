import LogicUnity.CrossRepo.RoadWeakBaseGtsRed
import LogicUnity.CrossRepo.RoadWeakBaseFnfTree

/-!
# WEAK BASE, the system S with set variables: bounds for the values of terms, set terms and formulas, in every model of RCA₀

The values here are codes, also those of set variables: the value of a set variable is a set term {x : A}, and a substitution puts it into a formula.
* **`ev_leS`**: the value of x under ρ is at most (mx ρ + c₀)^(32^x), for every number x. The exponent does not depend on ρ. `mx ρ` is the largest entry of ρ, `cz` the constant c₀.
* `fr_le`: the rank of x is at most x. **`fr_rep_le`**: a value v in place of a variable adds at most fr v to the rank. `fr_Sub`: the part number w of a formula C has at most the rank fr C + w.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Fnf RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Codes of nodes -/

/-- The number 32. -/
abbrev bB : 𝔐.N := (1 + 1) * ((1 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1))))
section
variable {P M l x y a b c e k v w C ρ : 𝔐.N}
theorem pw_two (P : 𝔐.N) : pw P (1 + 1) = P * P := by rw [pw_succ, pw_one]
theorem cons_sq (x y : 𝔐.N) : cons x y ≤ (x + y + 1) * (x + y + 1) := by unfold cons pair; exact (le_iff _ _).mpr ⟨x + y + y, by ring⟩
theorem three_sq (h : 1 + 1 + 1 ≤ P) (hx : x ≤ P) (hy : y ≤ P) : x + y + 1 ≤ P * P := by
  have p1 : 1 ≤ P := ((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans h
  exact (add_le_add (add_le_add hx hy) p1).trans (((by ring : P + P + P = (1 + 1 + 1) * P)).le.trans (mul_le _ _ _ _ h le_rfl))
theorem cons_P (h : 1 + 1 + 1 ≤ P) (hx : x ≤ P) (hy : y ≤ P) : cons x y ≤ P * P * (P * P) := (cons_sq x y).trans (mul_le _ _ _ _ (three_sq h hx hy) (three_sq h hx hy))
theorem sq_ge (h : 1 + 1 + 1 ≤ P) : P ≤ P * P := (mul_one P).symm.le.trans (mul_le _ _ _ _ le_rfl (((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans h))
/-- A node with a label and parts up to P. -/
theorem ndN_P (h : 1 + 1 + 1 ≤ P) (hl : l ≤ P) (hx : x ≤ P) (hy : y ≤ P) : ndN l x y ≤ pw P (bB) ∧ ndN l x y ≤ (P * P * (P * P)) * (P * P * (P * P)) * ((P * P * (P * P)) * (P * P * (P * P))) := by
  have q := (sq_ge h).trans (sq_ge (h.trans (sq_ge h)))
  have a := cons_P (h.trans q) (hl.trans q) (cons_P h hx hy)
  refine ⟨a.trans ?_, a⟩
  rw [bB, ← pw_mul, ← pw_mul, ← pw_mul, ← pw_mul, pw_two, pw_two, pw_two, pw_two, pw_two]
  exact sq_ge (h.trans (q.trans ((sq_ge (h.trans q)).trans (sq_ge (h.trans (q.trans (sq_ge (h.trans q))))))))
/-- The same with the values of closed terms. -/
theorem mk_P (h : 1 + 1 + 1 ≤ P) (hl : l ≤ P) (hx : x ≤ P) (hy : y ≤ P) : Gtz.mk l x y ≤ pw P bB := by
  have s := sq_ge h
  have px {z : 𝔐.N} (e : z = cst (Gtz.p1 z)) (k : z ≤ P) : Gtz.p1 z ≤ P := (p1_lt (by rw [e]; exact nd_ne _ _ _)).le.trans k
  have q {c : 𝔐.N} (hc : c ≤ P * P) : (cst c : 𝔐.N) ≤ pw P bB := by
    refine (ndN_P (h.trans s) zero_le hc zero_le (l := 0) |>.2 |> fun k => (show (cst c : 𝔐.N) = ndN 0 c 0 by change ndN (L 0) c 0 = _; simp [L]).le.trans k).trans (le_of_eq ?_)
    rw [bB, ← pw_mul, ← pw_mul, ← pw_mul, ← pw_mul, pw_two, pw_two, pw_two, pw_two, pw_two]
  have o : 1 ≤ P := ((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans h
  unfold Gtz.mk; split_ifs with h1 h2 h3
  · exact q ((add_le_add_left (_root_.add_zero _).symm.le 1).trans (three_sq h (px h1.2 hx) zero_le))
  · exact q (le_self_add.trans (three_sq h (px h2.2.1 hx) (px h2.2.2 hy)))
  · exact q (mul_le _ _ _ _ (px h3.2.1 hx) (px h3.2.2 hy))
  · exact (ndN_P h hl hx hy).1

/-! ### Values -/

/-- The constant c₀. -/
noncomputable def cz : 𝔐.N := L 20 + emp + (1 + 1 + 1)
theorem L_le {j : ℕ} (h : j < 20) : (L j : 𝔐.N) ≤ L 20 := by obtain ⟨d, e⟩ := Nat.exists_eq_add_of_lt h; rw [e]; exact (L_lt j d).le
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
    have px : Gtz.p1 x ≤ pw M x := (p1_lt x0).le.trans (le_self_add.trans (lt_pw M2 x))
    have nodes (j : ℕ) (hj : j < 20) {c : 𝔐.N} (hc : c ≤ pw M x) : nd j c 0 ≤ pw M (pw bB x) := up x0 e (ndN_P (M3.trans W) (((L_le hj).trans ML).trans W) hc zero_le).1
    rw [ev_lf x0 h1, evG]; split_ifs
    · exact nodes 0 (by omega) px
    · exact nodes 0 (by omega) ((hg _).trans W)
    · exact nodes 2 (by omega) px
    · exact (nrm_le Me (hg _)).trans (MP (E1 x))
    · exact nodes 14 (by omega) px
  by_cases h2 : Bin (hd x)
  · rw [ev_bin x0 h2]; exact up x0 le_rfl (mk_P (M3.trans Q) (((lab_le (.inr (.inl h2))).trans ML).trans Q) i1 i2)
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
    by_cases l : j < 6
    · obtain ⟨i, li, hi⟩ := lab_mk (rep b v k (Gtz.p1 x)) (rep b v k (Gtz.p2 x)) l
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
end LogicUnity.CrossRepo.WeakBase.Gts.Fns
