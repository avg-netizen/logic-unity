import LogicUnity.CrossRepo.RoadWeakBaseGtzRed
import LogicUnity.CrossRepo.RoadWeakBaseRcmTree

/-!
# WEAK BASE: powers, and a bound for the values of terms, in every model of RCA₀

* `pw M t`: the power M^t, a function of the model. `pw_add`, `pw_mul`, `pw_le`, `pw_base`: its laws. `lt_pw`: t + 1 ≤ M^t for M ≥ 2.
* `mx ρ`: the largest number in the assignment ρ. `get_le`: the value of each variable is at most that. `mx_upd`.
* **`ev_le`**: the value of a closed term t under ρ is at most (mx ρ + 2)^t.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

instance : MulLeftMono 𝔐.N := ⟨fun a _ _ h => mul_le a a _ _ le_rfl h⟩
instance : MulRightMono 𝔐.N := ⟨fun a _ _ h => mul_le _ _ a a h le_rfl⟩

/-! ### Powers -/

open Classical in
theorem pw_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ M t, A M t = if t = 0 then 1 else A M (pd t) * M := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun M t s => if t = 0 then 1 else ent s (pair M (pd t)) * M) (.ite (by rdd) (.const _) (.mul (by gdd) (.var 0)))
  refine ⟨F, hF, fun M t => ?_⟩
  obtain ⟨s, h, val⟩ := e M t
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) M)]
/-- **The power M^t.** -/
noncomputable def pw (M t : 𝔐.N) : 𝔐.N := pw_ex.choose M t
theorem fn_pw : Fn fun v : Fin 2 → 𝔐.N => pw (v 0) (v 1) := pw_ex.choose_spec.1
section
variable {M K a b c t : 𝔐.N}
@[simp] theorem pw_zero (M : 𝔐.N) : pw M 0 = 1 := by rw [pw, pw_ex.choose_spec.2, if_pos rfl]
theorem pw_succ (M t : 𝔐.N) : pw M (t + 1) = pw M t * M := by rw [pw, pw_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
theorem pw_one (M : 𝔐.N) : pw M 1 = M := by have := pw_succ M 0; rwa [_root_.zero_add, pw_zero, one_mul] at this
theorem pw_add (M a b : 𝔐.N) : pw M (a + b) = pw M a * pw M b := by
  refine strong1 (R := fun b => pw M (a + b) = pw M a * pw M b) (by rdd [fn_pw.app2, Fn.mul]) (fun b ih => ?_) b
  rcases zero_or_succ b with rfl | ⟨b, rfl⟩
  · rw [_root_.add_zero, pw_zero, mul_one]
  · rw [← add_assoc, pw_succ, pw_succ, ih b (lt_succ_self b), mul_assoc]
theorem pw_mul (M a b : 𝔐.N) : pw (pw M a) b = pw M (a * b) := by
  refine strong1 (R := fun b => pw (pw M a) b = pw M (a * b)) (by rdd [fn_pw.app2, Fn.mul]) (fun b ih => ?_) b
  rcases zero_or_succ b with rfl | ⟨b, rfl⟩
  · rw [MulZeroClass.mul_zero, pw_zero, pw_zero]
  · rw [pw_succ, ih b (lt_succ_self b), mul_add, mul_one, pw_add]
theorem one_le_succ (a : 𝔐.N) : 1 ≤ a + 1 := le_add_self
theorem one_le_iff : 1 ≤ a ↔ a ≠ 0 := ⟨fun h k => by rw [k] at h; exact absurd (lt_of_lt_of_le Rcm.o_ps h) (lt_irrefl _), one_le_of⟩
theorem mul_one_le (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := (mul_one (1 : 𝔐.N)).symm.le.trans (mul_le _ _ _ _ ha hb)
theorem one_le_pw (h : 1 ≤ M) (t : 𝔐.N) : 1 ≤ pw M t := by
  refine strong1 (R := fun t => 1 ≤ pw M t) (by rdd [fn_pw.app2]) (fun t ih => ?_) t
  rcases zero_or_succ t with rfl | ⟨t, rfl⟩
  · rw [pw_zero]
  · rw [pw_succ]; exact mul_one_le (ih t (lt_succ_self t)) h
theorem pw_le (h : 1 ≤ M) (k : a ≤ b) : pw M a ≤ pw M b := by
  obtain ⟨c, rfl⟩ := (le_iff _ _).mp k
  rw [pw_add]; exact (mul_one _).symm.le.trans (mul_le _ _ _ _ le_rfl (one_le_pw h c))
theorem pw_base (h : M ≤ K) (t : 𝔐.N) : pw M t ≤ pw K t := by
  refine strong1 (R := fun t => pw M t ≤ pw K t) (by rdd [fn_pw.app2]) (fun t ih => ?_) t
  rcases zero_or_succ t with rfl | ⟨t, rfl⟩
  · rw [pw_zero, pw_zero]
  · rw [pw_succ, pw_succ]; exact mul_le _ _ _ _ (ih t (lt_succ_self t)) h
/-- One factor M ≥ 2 leaves room for one more. -/
theorem pw_room (h : 1 + 1 ≤ M) (t : 𝔐.N) : pw M t + 1 ≤ pw M (t + 1) := by
  have a := one_le_pw (le_self_add.trans h) t
  calc pw M t + 1 ≤ pw M t + pw M t := add_le_add_right a _
    _ = pw M t * (1 + 1) := by ring
    _ ≤ _ := by rw [pw_succ]; exact mul_le _ _ _ _ le_rfl h
/-- **t < M^t** for M ≥ 2. -/
theorem lt_pw (h : 1 + 1 ≤ M) (t : 𝔐.N) : t + 1 ≤ pw M t := by
  refine strong1 (R := fun t => t + 1 ≤ pw M t) (by rdd [fn_pw.app2]) (fun t ih => ?_) t
  rcases zero_or_succ t with rfl | ⟨t, rfl⟩
  · rw [pw_zero, _root_.zero_add]
  · exact (add_le_add_left (ih t (lt_succ_self t)) 1).trans (pw_room h t)
theorem add_le_mul_succ (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  obtain ⟨c, rfl⟩ := (le_iff _ _).mp ha; obtain ⟨d, rfl⟩ := (le_iff _ _).mp hb
  exact (le_iff _ _).mpr ⟨c * d, by ring⟩
end

/-! ### The largest number of an assignment -/

open Classical in
theorem mx_ex : ∃ A : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => A (v 0)) ∧ ∀ x, A x = if x = 0 then 0 else max (snd (hd x)) (A (tl x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else max (snd (hd x)) (ent s (tl x))) (by gdd [Fn.max])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (tl_lt h)]
/-- **The largest number of ρ.** -/
noncomputable def mx (ρ : 𝔐.N) : 𝔐.N := mx_ex.choose ρ
theorem fn_mx : Fn fun v : Fin 1 → 𝔐.N => mx (v 0) := mx_ex.choose_spec.1
@[simp] theorem mx_zero : mx (0 : 𝔐.N) = 0 := by rw [mx, mx_ex.choose_spec.2, if_pos rfl]
theorem mx_ne {ρ : 𝔐.N} (h : ρ ≠ 0) : mx ρ = max (snd (hd ρ)) (mx (tl ρ)) := by rw [mx, mx_ex.choose_spec.2, if_neg h]; rfl
@[simp] theorem mx_upd (ρ a m : 𝔐.N) : mx (upd ρ a m) = max m (mx ρ) := by rw [upd, mx_ne (cons_ne _ _), hd_cons, tl_cons, snd_pair]
theorem get_le (ρ a : 𝔐.N) : get ρ a ≤ mx ρ := by
  refine list_ind (R := fun ρ => get ρ a ≤ mx ρ) (by gdd [fn_get.app2, fn_mx.app1]) ?_ (fun ρ h ih => ?_) ρ
  · rw [Gtz.get, get_ex.choose_spec.2, if_pos rfl]; exact zero_le
  · rw [Gtz.get, get_ex.choose_spec.2, if_neg h, mx_ne h]; split_ifs
    exacts [le_max_left _ _, ih.trans (le_max_right _ _)]

/-! ### Values -/

theorem nd_ge (j : ℕ) (x y : 𝔐.N) : x + y + 1 ≤ nd j x y := by
  have p (x y : 𝔐.N) : x + y ≤ pair x y := by
    unfold pair
    rcases zero_or_succ (x + y) with h | ⟨z, h⟩
    · rw [h]; exact zero_le
    · rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1) + x, by ring⟩
  exact (add_le_add_left (p x y) 1).trans (((show pair x y + 1 = cons x y from rfl).le.trans le_add_self).trans ((p (L j) (cons x y)).trans le_self_add))
/-- **The value of a closed term t under ρ is at most (mx ρ + 2)^t.** -/
theorem ev_le {ρ t : 𝔐.N} (h : Tm 0 t) : p1 (ev ρ t) ≤ pw (mx ρ + (1 + 1)) t := by
  have B : 1 + 1 ≤ mx ρ + (1 + 1) := le_add_self
  have B1 : 1 ≤ mx ρ + (1 + 1) := le_self_add.trans B
  revert h
  refine strong1 (R := fun t => Tm 0 t → p1 (ev ρ t) ≤ pw (mx ρ + (1 + 1)) t) (by gdd [fn_ev.app2, sig_tm.ap2, fn_pw.app2]) (fun t ih h => ?_) t
  by_cases t0 : t = 0
  · subst t0; rw [tm_iff] at h; simp [eq_comm (a := (0 : 𝔐.N))] at h
  have i1 := ih _ (p1_lt t0)
  have i2 := ih _ (p2_lt t0)
  rcases tm_iff.mp h with e | e | ⟨-, e⟩ | ⟨e, h1⟩ | ⟨e | e, h1, h2⟩
  · rw [e]; simp
  · rw [e, ev_fv, p1_nd]
    refine (get_le _ _).trans (le_self_add.trans ((pw_one _).symm.le.trans (pw_le B1 ?_)))
    exact le_add_self.trans (nd_ge _ _ _)
  · exact absurd e (not_lt_zero _)
  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) h1
    have i := i1 h1; rw [hv, p1_nd] at i
    rw [e, ev_Sc hv, p1_nd]
    exact (add_le_add_left i 1).trans ((pw_room B _).trans (pw_le B1 ((add_le_add_left le_self_add 1).trans (nd_ge _ _ _))))
  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) h1
    obtain ⟨w, hw⟩ := ev_tm (ρ := ρ) h2
    have i := i1 h1; rw [hv, p1_nd] at i
    have j := i2 h2; rw [hw, p1_nd] at j
    rw [e, ev_Ad hv hw, p1_nd]
    refine (add_le_add i j).trans ((add_le_mul_succ (one_le_pw B1 _) (one_le_pw B1 _)).trans ?_)
    rw [← pw_add]; exact (pw_room B _).trans (pw_le B1 (nd_ge _ _ _))
  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) h1
    obtain ⟨w, hw⟩ := ev_tm (ρ := ρ) h2
    have i := i1 h1; rw [hv, p1_nd] at i
    have j := i2 h2; rw [hw, p1_nd] at j
    rw [e, ev_Mu hv hw, p1_nd]
    refine (mul_le _ _ _ _ i j).trans ?_
    rw [← pw_add]; exact pw_le B1 (le_self_add.trans (nd_ge _ _ _))
end LogicUnity.CrossRepo.WeakBase.Fnf
