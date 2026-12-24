import LogicUnity.CrossRepo.RoadWeakBaseLopNot

/-!
# WEAK BASE, from the covering to the next epsilon number, part 1: nested Cantor normal forms over the canonical codes and one point above them, in every model of RCA₀

Notations: 0; an atom `aA (U+1)` = ε_U for each canonical code U; one more atom `aA 0` = K above all of these; sums `sm x r` = ω^x + r.
* `cW`: the comparison (`cW_ne`, `cW_atom`): two atoms are compared as their codes, with K on top; else the leading exponents and then the rests, lexicographically, where an atom ε has the exponent ε and the rest 0, since ε = ω^ε.
* `NFW`: normal form (`nfw_iff`), hereditarily: the exponents of a sum do not increase, and ω^ε alone is excluded for an atom ε, since it is ε.
* **`nfw_lin`: the notations in normal form are a linear order of the model.** This is the order N of the note; its part below K is N₀ (`N0`), and **`n0_iff`: that part consists of the notations in which K does not occur.** So N₀ is the
  same system over the canonical codes alone.
* `ee_below`, `rr_below`: the leading exponent of a sum and the rest are below the sum.

No order type is stated here.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.NxE
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z a b c r s w w' w'' : 𝔐.N}
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Codes of notations -/

theorem o0 : ((1 : 𝔐.N) = 0) = False := eq_false one_ne
/-- The atoms: ε_U for w = U + 1, and K for w = 0. -/
def aA (w : 𝔐.N) : 𝔐.N := cons 0 w
/-- ω^x + r. -/
def sm (x r : 𝔐.N) : 𝔐.N := cons (x + 1) r
open Classical in
/-- The leading exponent; ε = ω^ε for an atom. -/
noncomputable def ee (a : 𝔐.N) : 𝔐.N := if hd a = 0 then a else pd (hd a)
open Classical in
/-- What follows the leading term. -/
noncomputable def rr (a : 𝔐.N) : 𝔐.N := if hd a = 0 then 0 else tl a
@[simp] theorem hd_aA : hd (aA w) = 0 := by simp [aA]
@[simp] theorem tl_aA : tl (aA w) = w := by simp [aA]
@[simp] theorem hd_sm : hd (sm x r) = x + 1 := by simp [sm]
@[simp] theorem tl_sm : tl (sm x r) = r := by simp [sm]
@[simp] theorem aA_ne : aA w ≠ 0 := cons_ne _ _
@[simp] theorem sm_ne : sm x r ≠ 0 := cons_ne _ _
@[simp] theorem ee_aA : ee (aA w) = aA w := by simp [ee]
@[simp] theorem rr_aA : rr (aA w) = 0 := by simp [rr]
@[simp] theorem ee_sm : ee (sm x r) = x := by simp [ee, o0, pd_succ]
@[simp] theorem rr_sm : rr (sm x r) = r := by simp [rr, o0]
theorem ee_atom (h : hd a = 0) : ee a = a := by rw [ee, if_pos h]
theorem rr_atom (h : hd a = 0) : rr a = 0 := by rw [rr, if_pos h]
theorem ee_lt (h : a ≠ 0) (k : hd a ≠ 0) : ee a < a := by rw [ee, if_neg k]; exact (pd_lt k).trans (hd_lt h)
theorem ee_le (h : a ≠ 0) : ee a ≤ a := by
  by_cases k : hd a = 0
  · rw [ee_atom k]
  · exact (ee_lt h k).le
theorem rr_lt (h : a ≠ 0) : rr a < a := by
  by_cases k : hd a = 0
  · rw [rr_atom k]; exact pos_iff_ne_zero.mpr h
  · rw [rr, if_neg k]; exact tl_lt h
theorem fn_ee : Fn fun v : Fin 1 → 𝔐.N => ee (v 0) := by unfold ee; tdd
theorem fn_rr : Fn fun v : Fin 1 → 𝔐.N => rr (v 0) := by unfold rr; tdd

/-! ### The comparison -/

/-- The value of the source of the code U, for w = U + 1. -/
@[irreducible] noncomputable def vA (w : 𝔐.N) : 𝔐.N := cp 0 (srcT (pd w))
theorem fn_vA : Fn fun v : Fin 1 → 𝔐.N => vA (v 0) := by unfold vA; exact fn_cp.app2 (.const 0) (fn_srcT.app1 (.pd (.var 0)))
open Classical in
/-- The order of the atoms: K on top, the others as their codes. -/
@[irreducible] noncomputable def cAt (w w' : 𝔐.N) : Ordering := if w = 0 then (if w' = 0 then .eq else .gt) else if w' = 0 then .lt else cE (vA w) (vA w')
theorem ofn_cAt : OFn fun v : Fin 2 → 𝔐.N => cAt (v 0) (v 1) := by unfold cAt; odd [ofn_cE.app2, fn_vA.app1]
theorem cAt_swap (w w' : 𝔐.N) : cAt w w' = (cAt w' w).swap := by
  unfold cAt
  by_cases h : w = 0 <;> by_cases k : w' = 0 <;> simp only [h, k, if_true, if_false]
  · rfl
  · rfl
  · rfl
  · exact cE_swap _ _
theorem cAt_T3 (w w' w'' : 𝔐.N) : T3 (cAt w w') (cAt w' w'') (cAt w w'') := by
  have key (w w' w'' : 𝔐.N) : cAt w w' ≠ .gt → cAt w' w'' ≠ .gt → cAt w w'' ≠ .gt := by
    unfold cAt
    by_cases h : w = 0 <;> by_cases k : w' = 0 <;> by_cases l : w'' = 0 <;> simp only [h, k, l, if_true, if_false]
    any_goals simp
    exact (cE_T3 _ _ _).1
  exact T3.of cAt_swap (key _ _ _) (key _ _ _) (key _ _ _) (key _ _ _)
/-- **Two atoms of codes are compared as the codes.** -/
theorem cAt_cod {U V : 𝔐.N} : cAt (U + 1) (V + 1) = .lt ↔ cLt U V := by
  rw [cAt, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), vA, vA, pd_succ, pd_succ, cLt_iff]; rfl
theorem cAt_K (U : 𝔐.N) : cAt (U + 1) 0 = .lt := by rw [cAt, if_neg (succ_ne_zero _), if_pos rfl]

open Classical in
/-- One step of the comparison. -/
noncomputable def CW (E : 𝔐.N → 𝔐.N → Ordering) (a b : 𝔐.N) : Ordering :=
  if a = 0 then (if b = 0 then .eq else .lt) else if b = 0 then .gt else if hd a = 0 ∧ hd b = 0 then cAt (tl a) (tl b) else sel (E (ee a) (ee b)) .lt (E (rr a) (rr b)) .gt
theorem ee_sum (a0 : a ≠ 0) (b0 : b ≠ 0) (h : ¬ (hd a = 0 ∧ hd b = 0)) : ee a + ee b < a + b := by
  by_cases k : hd a = 0
  · exact add_lt_add_of_le_of_lt (ee_le a0) (ee_lt b0 fun l => h ⟨k, l⟩)
  · exact add_lt_add_of_lt_of_le (ee_lt a0 k) (ee_le b0)
theorem CW_congr {E E' : 𝔐.N → 𝔐.N → Ordering} (h : ∀ x y, x + y < a + b → E x y = E' x y) : CW E a b = CW E' a b := by
  unfold CW
  split_ifs with a0 b0 b0 k
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [h _ _ (ee_sum a0 b0 k), h _ _ (add_lt_add (rr_lt a0) (rr_lt b0))]
theorem cW_ex : ∃ E : 𝔐.N → 𝔐.N → Ordering, OFn (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧ ∀ x y, E x y = CW E x y := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun x y w => onum (CW (fun a b => ofnum (ent w (pair a b))) x y)) (by simp only [CW]; odd [ofn_cAt.app2, fn_ee.app1, fn_rr.app1])
  refine ⟨fun a b => ofnum (F a b), by odd [hF.app2], fun x y => ?_⟩
  obtain ⟨w, hw, val⟩ := e x y
  beta_reduce
  rw [hw, ofnum_onum]
  exact CW_congr fun a b l => by rw [val a b l]
/-- **The comparison of notations.** -/
noncomputable def cW (x y : 𝔐.N) : Ordering := cW_ex.choose x y
theorem ofn_cW : OFn fun v : Fin 2 → 𝔐.N => cW (v 0) (v 1) := cW_ex.choose_spec.1
theorem cW_def (x y : 𝔐.N) : cW x y = CW cW x y := cW_ex.choose_spec.2 x y
@[simp] theorem cW_zero : cW (0 : 𝔐.N) 0 = .eq := by rw [cW_def, CW, if_pos rfl, if_pos rfl]
theorem cW_left (h : b ≠ 0) : cW 0 b = .lt := by rw [cW_def, CW, if_pos rfl, if_neg h]
theorem cW_right (h : a ≠ 0) : cW a 0 = .gt := by rw [cW_def, CW, if_neg h, if_pos rfl]
theorem cW_zero_le (b : 𝔐.N) : cW 0 b ≠ .gt := by
  by_cases h : b = 0
  · rw [h, cW_zero]; simp
  · rw [cW_left h]; simp
/-- The clause for two atoms. -/
theorem cW_at (a0 : a ≠ 0) (b0 : b ≠ 0) (h : hd a = 0) (k : hd b = 0) : cW a b = cAt (tl a) (tl b) := by rw [cW_def, CW, if_neg a0, if_neg b0, if_pos ⟨h, k⟩]
theorem cW_atom (w w' : 𝔐.N) : cW (aA w) (aA w') = cAt w w' := by rw [cW_at aA_ne aA_ne hd_aA hd_aA, tl_aA, tl_aA]
/-- **The clause for notations other than 0**: leading exponents, then the rests. -/
theorem cW_ne (a0 : a ≠ 0) (b0 : b ≠ 0) : cW a b = sel (cW (ee a) (ee b)) .lt (cW (rr a) (rr b)) .gt := by
  by_cases k : hd a = 0 ∧ hd b = 0
  · rw [ee_atom k.1, ee_atom k.2, rr_atom k.1, rr_atom k.2, cW_zero]; cases cW a b <;> rfl
  · rw [cW_def, CW, if_neg a0, if_neg b0, if_neg k]

theorem cW_swap (a b : 𝔐.N) : cW a b = (cW b a).swap := by
  refine ind_sum2 (R := fun a b => cW a b = (cW b a).swap) (by odd [ofn_cW.app2]) (fun a b ih => ?_) a b
  by_cases a0 : a = 0
  · by_cases b0 : b = 0
    · rw [a0, b0, cW_zero]; rfl
    · rw [a0, cW_left b0, cW_right b0]; rfl
  by_cases b0 : b = 0
  · rw [b0, cW_left a0, cW_right a0]; rfl
  by_cases k : hd a = 0 ∧ hd b = 0
  · rw [cW_at a0 b0 k.1 k.2, cW_at b0 a0 k.2 k.1, cAt_swap]
  rw [cW_ne a0 b0, cW_ne b0 a0, ih _ _ (ee_sum a0 b0 k), ih _ _ (add_lt_add (rr_lt a0) (rr_lt b0))]
  cases cW (ee b) (ee a) <;> rfl
theorem cW_refl (a : 𝔐.N) : cW a a = .eq := by have := cW_swap a a; revert this; cases cW a a <;> simp
/-- **The comparison is a total preorder.** -/
theorem cW_T3 (a b c : 𝔐.N) : T3 (cW a b) (cW b c) (cW a c) := by
  have key : ∀ a b c : 𝔐.N, cW a b ≠ .gt → cW b c ≠ .gt → cW a c ≠ .gt := by
    refine ind_sum3 (by simp only [ne_eq]; repeat' first | apply OFn.sig | odd [ofn_cW.app2]) fun a b c ih => ?_
    have T {x y z : 𝔐.N} (l : x + y + z < a + b + c) : T3 (cW x y) (cW y z) (cW x z) :=
      T3.of cW_swap (ih _ _ _ l) (ih _ _ _ (lt_of_eq_of_lt (by ring) l)) (ih _ _ _ (lt_of_eq_of_lt (by ring) l)) (ih _ _ _ (lt_of_eq_of_lt (by ring) l))
    by_cases a0 : a = 0
    · intro _ _; rw [a0]; exact cW_zero_le _
    by_cases b0 : b = 0
    · intro h; rw [b0, cW_right a0] at h; exact absurd rfl h
    by_cases c0 : c = 0
    · intro _ h; rw [c0, cW_right b0] at h; exact absurd rfl h
    by_cases k : hd a = 0 ∧ hd b = 0 ∧ hd c = 0
    · rw [cW_at a0 b0 k.1 k.2.1, cW_at b0 c0 k.2.1 k.2.2, cW_at a0 c0 k.1 k.2.2]; exact (cAt_T3 _ _ _).1
    have l : ee a + ee b + ee c < a + b + c := by
      by_cases k' : hd a = 0 ∧ hd b = 0
      · exact add_lt_add_of_le_of_lt (add_le_add (ee_le a0) (ee_le b0)) (ee_lt c0 fun h => k ⟨k'.1, k'.2, h⟩)
      · exact add_lt_add_of_lt_of_le (ee_sum a0 b0 k') (ee_le c0)
    rw [cW_ne a0 b0, cW_ne b0 c0, cW_ne a0 c0]
    exact ((T l).sel (T (add_lt_add (add_lt_add (rr_lt a0) (rr_lt b0)) (rr_lt c0)))).1
  exact T3.of cW_swap (key _ _ _) (key _ _ _) (key _ _ _) (key _ _ _)

/-! ### Normal forms -/

open Classical in
theorem nfw_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ a, P a ↔ a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Cod (pd (tl a)))) ∨
    (hd a ≠ 0 ∧ a = sm (ee a) (rr a) ∧ (P (ee a) ∧ P (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ cW (ee (rr a)) (ee a) ≠ .gt)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun a s => if a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Cod (pd (tl a)))) ∨
    (¬ hd a = 0 ∧ a = sm (ee a) (rr a) ∧ (ent s (ee a) = 1 ∧ ent s (rr a) = 1) ∧ (rr a = 0 → ee a = 0 ∨ ¬ hd (ee a) = 0) ∧ (rr a = 0 ∨ ¬ cW (ee (rr a)) (ee a) = .gt)) then 1 else 0)
    (by unfold aA sm; odd [fn_ee.app1, fn_rr.app1, sig_cod.ap1, OFn.sig, ofn_cW.app2])
  refine ⟨fun x => F x = 1, by rdd [hF.app1], fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  beta_reduce
  by_cases x0 : x = 0
  · rw [h, if_pos (.inl x0)]; exact iff_of_true rfl (.inl x0)
  by_cases k0 : hd x = 0
  · rw [h]; simp only [x0, k0, not_true_eq_false, ne_eq, false_and, or_false, false_or, true_and]
    split_ifs with k
    · exact iff_of_true rfl k
    · exact iff_of_false one_ne.symm k
  rw [h, ← val _ (ee_lt x0 k0), ← val _ (rr_lt x0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **a is a notation in normal form.** -/
def NFW (a : 𝔐.N) : Prop := nfw_ex.choose a
theorem sig_nfw : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => NFW (v 0) := nfw_ex.choose_spec.1
theorem nfw_def : NFW a ↔ a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Cod (pd (tl a)))) ∨
    (hd a ≠ 0 ∧ a = sm (ee a) (rr a) ∧ (NFW (ee a) ∧ NFW (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ cW (ee (rr a)) (ee a) ≠ .gt)) := nfw_ex.choose_spec.2 a
theorem nfw_zero : NFW (0 : 𝔐.N) := nfw_def.mpr (.inl rfl)
theorem nfw_K : NFW (aA 0 : 𝔐.N) := nfw_def.mpr (.inr (.inl ⟨hd_aA, by rw [tl_aA], .inl tl_aA⟩))
theorem nfw_cod {U : 𝔐.N} : NFW (aA (U + 1)) ↔ Cod U := by rw [nfw_def]; simp [o0, pd_succ]
theorem nfw_sm : NFW (sm x r) ↔ (NFW x ∧ NFW r) ∧ (r = 0 → x = 0 ∨ hd x ≠ 0) ∧ (r = 0 ∨ cW (ee r) x ≠ .gt) := by
  rw [nfw_def]; simp only [sm_ne, hd_sm, succ_ne_zero, ee_sm, rr_sm, false_and, false_or, ne_eq, not_false_eq_true, true_and]
/-- **The four forms of a notation in normal form.** -/
theorem nfw_cases (h : NFW a) : a = 0 ∨ a = aA 0 ∨ (∃ U, a = aA (U + 1) ∧ Cod U) ∨ ∃ x r, a = sm x r ∧ NFW x ∧ NFW r ∧ (r = 0 → x = 0 ∨ hd x ≠ 0) ∧ (r = 0 ∨ cW (ee r) x ≠ .gt) := by
  rcases nfw_def.mp h with h | ⟨-, e, h⟩ | ⟨-, e, ⟨h1, h2⟩, h3, h4⟩
  · exact .inl h
  · by_cases k : tl a = 0
    · rw [k] at e; exact .inr (.inl e)
    · exact .inr (.inr (.inl ⟨pd (tl a), by rw [pd_add k]; exact e, h.resolve_left k⟩))
  · exact .inr (.inr (.inr ⟨_, _, e, h1, h2, h3, h4⟩))

/-- **The leading exponent of a sum is below the sum.** -/
theorem ee_below (h : NFW a) (a0 : a ≠ 0) (k : hd a ≠ 0) : cW (ee a) a = .lt := by
  refine strong1 (R := fun a => NFW a → a ≠ 0 → hd a ≠ 0 → cW (ee a) a = .lt) (by simp only [ne_eq]; odd [sig_nfw.ap1, OFn.sig, ofn_cW.app2, fn_ee.app1]) (fun a ih h a0 k => ?_) a h a0 k
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, h2, h3, -⟩
  · exact absurd rfl a0
  · exact absurd hd_aA k
  · exact absurd hd_aA k
  rw [ee_sm]
  by_cases x0 : x = 0
  · rw [x0]; exact cW_left sm_ne
  rw [cW_ne x0 sm_ne, ee_sm, rr_sm]
  by_cases kx : hd x = 0
  · rw [ee_atom kx, rr_atom kx, cW_refl]
    exact cW_left fun r0 => (h3 r0).elim x0 (· kx)
  · have l : x < sm x r := by have := ee_lt (a := sm x r) sm_ne k; rwa [ee_sm] at this
    rw [ih x l h1 x0 kx]; rfl
/-- **The rest is below the notation.** -/
theorem rr_below (h : NFW a) (a0 : a ≠ 0) : cW (rr a) a = .lt := by
  refine strong1 (R := fun a => NFW a → a ≠ 0 → cW (rr a) a = .lt) (by simp only [ne_eq]; odd [sig_nfw.ap1, OFn.sig, ofn_cW.app2, fn_rr.app1]) (fun a ih h a0 => ?_) a h a0
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, h2, -, h4⟩
  · exact absurd rfl a0
  · rw [rr_aA]; exact cW_left a0
  · rw [rr_aA]; exact cW_left a0
  rw [rr_sm]
  by_cases r0 : r = 0
  · rw [r0]; exact cW_left sm_ne
  have l : r < sm x r := by have := rr_lt (a := sm x r) sm_ne; rwa [rr_sm] at this
  rw [cW_ne r0 sm_ne, ee_sm, rr_sm, ih r l h2 r0]
  have := h4.resolve_left r0
  revert this; cases cW (ee r) x <;> simp

/-- **On normal forms ≡ is equality.** -/
theorem eq_of_cW (h : NFW a) (k : NFW b) (e : cW a b = .eq) : a = b := by
  revert h k e
  refine ind_sum2 (R := fun a b => NFW a → NFW b → cW a b = .eq → a = b) (by odd [sig_nfw.ap1, OFn.sig, ofn_cW.app2]) (fun a b ih h k e => ?_) a b
  by_cases a0 : a = 0
  · by_contra b0; rw [a0, cW_left fun h => b0 (a0.trans h.symm)] at e; cases e
  by_cases b0 : b = 0
  · rw [b0, cW_right a0] at e; cases e
  -- an atom is not ≡ to a sum
  have mix {a b : 𝔐.N} (ih : ee a + ee b < a + b → NFW (ee a) → NFW (ee b) → cW (ee a) (ee b) = .eq → ee a = ee b) (h : NFW a) (k : NFW b) (a0 : a ≠ 0) (b0 : b ≠ 0) (ha : hd a = 0) (hb : hd b ≠ 0) : cW a b ≠ .eq := fun e => by
    have l := ee_sum a0 b0 fun h => hb h.2
    obtain ⟨-, -, ⟨k1, -⟩, k3, -⟩ := ((nfw_def.mp k).resolve_left b0).resolve_left fun h => hb h.1
    rw [ee_atom ha] at ih l
    rw [cW_ne a0 b0, ee_atom ha, rr_atom ha] at e
    have t : cW a (ee b) = .eq ∧ cW 0 (rr b) = .eq := by revert e; cases cW a (ee b) <;> simp
    have r0 : rr b = 0 := by by_contra r0; rw [cW_left r0] at t; cases t.2
    have := ih l h k1 t.1
    rcases k3 r0 with h | h
    · exact a0 (this.trans h)
    · rw [← this] at h; exact h ha
  by_cases ha : hd a = 0 <;> by_cases hb : hd b = 0
  · obtain ⟨-, p, h⟩ := ((nfw_def.mp h).resolve_left a0).resolve_right fun h => h.1 ha
    obtain ⟨-, q, k⟩ := ((nfw_def.mp k).resolve_left b0).resolve_right fun h => h.1 hb
    rw [cW_at a0 b0 ha hb, cAt, vA, vA] at e
    rw [p, q]
    by_cases a1 : tl a = 0 <;> by_cases b1 : tl b = 0 <;> simp only [a1, b1, if_true, if_false] at e ⊢
    · cases e
    · cases e
    · have h := h.resolve_left a1; have k := k.resolve_left b1
      rw [← pd_add a1, ← pd_add b1, cod_eq h k (can_unique (srcT_leg _) (srcT_leg _) e)]
  · exact absurd e (mix (ih _ _) h k a0 b0 ha hb)
  · rw [cW_swap] at e
    refine absurd (by revert e; cases cW b a <;> simp) (mix (fun l h k e => (ih _ _ (by rwa [add_comm a b, add_comm (ee a)]) k h (by rw [cW_swap, e]; rfl)).symm) k h b0 a0 hb ha)
  · obtain ⟨-, p, ⟨h1, h2⟩, -⟩ := ((nfw_def.mp h).resolve_left a0).resolve_left fun h => ha h.1
    obtain ⟨-, q, ⟨k1, k2⟩, -⟩ := ((nfw_def.mp k).resolve_left b0).resolve_left fun h => hb h.1
    rw [cW_ne a0 b0] at e
    have t : cW (ee a) (ee b) = .eq ∧ cW (rr a) (rr b) = .eq := by revert e; cases cW (ee a) (ee b) <;> simp
    rw [p, q, ih _ _ (ee_sum a0 b0 fun h => ha h.1) h1 k1 t.1, ih _ _ (add_lt_add (rr_lt a0) (rr_lt b0)) h2 k2 t.2]

/-! ### The two orders -/

/-- The order of the notations. -/
def nLt (a b : 𝔐.N) : Prop := cW a b = .lt
theorem sig_nLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => nLt (v 0) (v 1) := ofn_cW.sig .lt
theorem less_nLt : Less (relSet fun a b : 𝔐.N => nLt a b) a b ↔ nLt a b := mem_relSet
/-- **N is a linear order of the model.** -/
theorem nfw_lin : Lin {a : 𝔐.N | NFW a} (relSet fun a b : 𝔐.N => nLt a b) where
  dom := set0 sig_nfw
  graph := relSet_mem sig_nLt
  irr x _ k := by have := less_nLt.mp k; rw [nLt, cW_refl] at this; cases this
  tr x y z _ _ _ p q := less_nLt.mpr ((cW_T3 x y z).2.1 (less_nLt.mp p) (by rw [show cW y z = .lt from less_nLt.mp q]; simp))
  tot x y h k := by
    cases e : cW x y
    · exact .inl (less_nLt.mpr e)
    · exact .inr (.inl (eq_of_cW h k e))
    · exact .inr (.inr (less_nLt.mpr (by rw [nLt, cW_swap, e]; rfl)))
/-- **N₀**: the notations below K. -/
def N0 (a : 𝔐.N) : Prop := NFW a ∧ nLt a (aA 0)
theorem sig_n0 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => N0 (v 0) := by unfold N0 aA; rdd [sig_nfw.ap1, sig_nLt.ap2]
/-- N₀ is a linear order of the model. -/
theorem n0_lin : Lin {a : 𝔐.N | N0 a} (relSet fun a b : 𝔐.N => nLt a b) where
  dom := set0 sig_n0
  graph := nfw_lin.graph
  irr x h := nfw_lin.irr x h.1
  tr x y z h k l := nfw_lin.tr x y z h.1 k.1 l.1
  tot x y h k := nfw_lin.tot x y h.1 k.1

open Classical in
theorem nk_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ a, P a ↔ a = 0 ∨ (hd a = 0 ∧ tl a ≠ 0) ∨ (hd a ≠ 0 ∧ P (ee a) ∧ P (rr a)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun a s => if a = 0 ∨ (hd a = 0 ∧ ¬ tl a = 0) ∨ (¬ hd a = 0 ∧ ent s (ee a) = 1 ∧ ent s (rr a) = 1) then 1 else 0) (by tdd [fn_ee.app1, fn_rr.app1])
  refine ⟨fun x => F x = 1, by rdd [hF.app1], fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  beta_reduce
  by_cases x0 : x = 0
  · rw [h, if_pos (.inl x0)]; exact iff_of_true rfl (.inl x0)
  by_cases k0 : hd x = 0
  · rw [h]; by_cases k : tl x = 0 <;> simp [x0, k0, k, one_ne.symm]
  rw [h, ← val _ (ee_lt x0 k0), ← val _ (rr_lt x0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **K does not occur in a.** -/
def NoK (a : 𝔐.N) : Prop := nk_ex.choose a
theorem sig_noK : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => NoK (v 0) := nk_ex.choose_spec.1
theorem noK_def : NoK a ↔ a = 0 ∨ (hd a = 0 ∧ tl a ≠ 0) ∨ (hd a ≠ 0 ∧ NoK (ee a) ∧ NoK (rr a)) := nk_ex.choose_spec.2 a
theorem noK_zero : NoK (0 : 𝔐.N) := noK_def.mpr (.inl rfl)
theorem noK_aA : NoK (aA w) ↔ w ≠ 0 := by rw [noK_def]; simp
theorem noK_sm : NoK (sm x r) ↔ NoK x ∧ NoK r := by rw [noK_def]; simp [o0]
/-- **A notation in normal form is below K iff K does not occur in it.** So N₀ is the same system over the canonical codes alone. -/
theorem n0_iff (h : NFW a) : nLt a (aA 0) ↔ NoK a := by
  refine strong1 (R := fun a => NFW a → (nLt a (aA 0) ↔ NoK a)) (by unfold aA; rdd [sig_nfw.ap1, sig_nLt.ap2, sig_noK.ap1]) (fun a ih h => ?_) a h
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, h2, -, h4⟩
  · exact iff_of_true (cW_left aA_ne) noK_zero
  · rw [noK_aA, nLt, cW_refl]; simp
  · rw [noK_aA, nLt, cW_atom, cAt_K]; simp [o0]
  have lx : x < sm x r := by have := ee_lt (a := sm x r) sm_ne (by simp [o0]); rwa [ee_sm] at this
  have lr : r < sm x r := by have := rr_lt (a := sm x r) sm_ne; rwa [rr_sm] at this
  have e : nLt (sm x r) (aA 0) ↔ nLt x (aA 0) := by
    rw [nLt, cW_ne sm_ne aA_ne, ee_sm, ee_aA, rr_sm, rr_aA, nLt]
    by_cases r0 : r = 0
    · rw [r0, cW_zero]; cases cW x (aA 0) <;> simp
    · rw [cW_right r0]; cases cW x (aA 0) <;> simp
  rw [e, noK_sm, ← ih x lx h1, ← ih r lr h2]
  refine ⟨fun k => ⟨k, ?_⟩, And.left⟩
  by_cases r0 : r = 0
  · rw [r0]; exact cW_left aA_ne
  · rw [nLt, cW_ne r0 aA_ne, ee_aA, (cW_T3 _ x _).2.2.1 (h4.resolve_left r0) k]; rfl
end LogicUnity.CrossRepo.WeakBase.NxE
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.nfw_lin
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.n0_iff
