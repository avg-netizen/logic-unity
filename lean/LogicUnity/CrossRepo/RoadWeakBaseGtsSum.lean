import LogicUnity.CrossRepo.RoadWeakBaseLopNot

/-!
# WEAK BASE: the natural sum and two functions on the notations with the binary Veblen function, in every model of RCA₀

The notations are those of `RoadWeakBaseLopNot` with all first arguments 0: `Vn x`. A notation is a list of terms φ_b(c) that do not increase; `cons p r` has the first term p. The order is `vLt`.
* `vs a b`: **the natural sum**, by merging the two lists. `vn_vs`: it is a notation. **`vs_l`, `vs_r`: it is strictly monotone in both arguments.**
* `vw a` = φ_0(a+1) = ω^(a+1); `ve a` = φ_1(a+1) = ε_(a+1). With the +1 the argument is never a fixed point, so both are normal forms for each notation a (`vn_vw`, `vn_ve`).
* **`vw_lt`: a < b gives vw a < vw b. `below_vw`: the notations below vw c are closed under #. `lt_vw_vs`: a and b are below vw (a#b).**
* **`vw_lt_ve`, `ve_lt`: the notations below ve c are closed under # and vw, and a < c gives ve a < ve c.**
* `vk n`: the notation of the number n; `vom` = ω; `vk_lt`, `vk_om`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The order by the first terms -/

theorem cV_zero_cons : cV 0 (cons q s) = .lt := by classical rw [cV_def, CV, if_pos rfl, if_neg (cons_ne _ _)]
theorem cV_cons_zero : cV (cons p r) 0 = .gt := by classical rw [cV_def, CV, if_neg (cons_ne _ _), if_pos rfl]
theorem cV_cons : cV (cons p r) (cons q s) = sel (cV (cons p 0) (cons q 0)) .lt (cV r s) .gt := by
  classical
  have h := cV_pt (cons p r) (cons q s)
  rw [pt, pt, hd_cons, hd_cons] at h
  rw [cV_ne (cons_ne _ _) (cons_ne _ _), h, tl_cons, tl_cons]
theorem vLt_tr (h : vLt x y) (k : vLt y z) : vLt x z := (cV_T3 x y z).2.1 h (by rw [show cV y z = .lt from k]; simp)
theorem vLt_le (h : vLt x y) (k : cV y z ≠ .gt) : vLt x z := (cV_T3 x y z).2.1 h k
theorem le_vLt (h : cV x y ≠ .gt) (k : vLt y z) : vLt x z := (cV_T3 x y z).2.2.1 h k
theorem cV_le_tr (h : cV x y ≠ .gt) (k : cV y z ≠ .gt) : cV x z ≠ .gt := (cV_T3 x y z).1 h k
theorem vLt_irr : ¬ vLt x x := by rw [vLt, cV_refl]; simp
theorem cV_gt : cV x y = .gt ↔ vLt y x := by rw [cV_swap, vLt]; cases cV y x <;> simp
theorem vLt.le (h : vLt x y) : cV x y ≠ .gt := by rw [show cV x y = .lt from h]; simp
theorem cV_total (x y : 𝔐.N) : cV x y ≠ .gt ∨ vLt y x := by by_cases h : cV x y = .gt; exacts [.inr (cV_gt.mp h), .inl h]
theorem vLt_cons : vLt (cons p r) (cons q s) ↔ vLt (cons p 0) (cons q 0) ∨ (cV (cons p 0) (cons q 0) = .eq ∧ vLt r s) := by
  unfold vLt; rw [cV_cons]; cases cV (cons p 0) (cons q 0) <;> simp
theorem vLt_same : vLt (cons p r) (cons p s) ↔ vLt r s := by rw [vLt_cons, cV_refl]; exact ⟨fun h => h.elim (fun h => absurd h vLt_irr) And.right, fun h => .inr ⟨rfl, h⟩⟩
theorem zero_vLt : vLt 0 (cons q s) := cV_zero_cons
/-- The first term of x is at most p; it is smaller than p. For x = 0 both hold. -/
def Hle (x p : 𝔐.N) : Prop := x = 0 ∨ cV (cons (hd x) 0) (cons p 0) ≠ .gt
def Hlt (x p : 𝔐.N) : Prop := x = 0 ∨ vLt (cons (hd x) 0) (cons p 0)
@[simp] theorem hle_zero : Hle 0 p := .inl rfl
@[simp] theorem hlt_zero : Hlt 0 p := .inl rfl
@[simp] theorem hle_cons : Hle (cons q r) p ↔ cV (cons q 0) (cons p 0) ≠ .gt := by simp [Hle]
@[simp] theorem hlt_cons : Hlt (cons q r) p ↔ vLt (cons q 0) (cons p 0) := by simp [Hlt]
theorem Hle.tr (h : Hle x p) (k : cV (cons p 0) (cons q 0) ≠ .gt) : Hle x q := h.imp id fun h => cV_le_tr h k
/-- For lists: below a list with first term p, or below the term p alone. -/
theorem Hlt.vlt (h : Hlt x p) (d : x = 0 ∨ ∃ q r, x = cons q r) : vLt x (cons p s) := by
  rcases d with rfl | ⟨q, r, rfl⟩
  · exact zero_vLt
  · exact vLt_cons.mpr (.inl (hlt_cons.mp h))

/-! ### Notations -/

/-- **x is a notation**: a normal form with all first arguments 0. -/
def Vn (x : 𝔐.N) : Prop := NFV x ∧ Z1 x
theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := sig_nfv.and sig_zo
theorem vn_zero : Vn (0 : 𝔐.N) := ⟨nfv_zero, zo_iff.mpr (.inl rfl)⟩
theorem vn_tv : Vn (tv 0 b c r) ↔ Vn b ∧ Vn c ∧ Vn r ∧ vLt b (tv 0 b c 0) ∧ vLt c (tv 0 b c 0) ∧ Hle r (cons 0 (cons b c)) := by
  have e : pt r = cons (hd r) 0 := rfl
  have z : Z1 (tv 0 b c r) ↔ Z1 b ∧ Z1 c ∧ Z1 r := by rw [zo_iff]; simp
  have p : cV 0 (tv 0 b c 0) = .lt := cV_zero_cons
  rw [Vn, nfv_tv, z, e]
  constructor
  · rintro ⟨⟨⟨-, h1, h2, h3⟩, ⟨-, h4, h5⟩, h6⟩, h7, h8, h9⟩; exact ⟨⟨h1, h7⟩, ⟨h2, h8⟩, ⟨h3, h9⟩, h4, h5, h6⟩
  · rintro ⟨⟨h1, h7⟩, ⟨h2, h8⟩, ⟨h3, h9⟩, h4, h5, h6⟩; exact ⟨⟨⟨nfv_zero, h1, h2, h3⟩, ⟨p, h4, h5⟩, h6⟩, h7, h8, h9⟩
theorem vn_out (h : Vn x) : x = 0 ∨ ∃ b c r, x = tv 0 b c r := by
  rcases nfv_iff.mp h.1 with e | ⟨e, -⟩
  · exact .inl e
  · rcases zo_iff.mp h.2 with e' | ⟨e', -⟩
    · exact .inl e'
    · exact .inr ⟨_, _, _, by rw [e'] at e; exact e⟩
/-- A notation is 0 or `cons p r`. -/
theorem vn_cases (h : Vn x) : x = 0 ∨ ∃ p r, x = cons p r ∧ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  rcases vn_out h with e | ⟨b, c, r, rfl⟩
  · exact .inl e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := vn_tv.mp h
    exact .inr ⟨_, r, rfl, vn_tv.mpr ⟨h1, h2, vn_zero, h4, h5, .inl rfl⟩, h3, h6⟩
theorem vn_cons (h : Vn (cons p 0)) (k : Vn r) (l : Hle r p) : Vn (cons p r) := by
  rcases vn_out h with e | ⟨b, c, r', e⟩
  · exact absurd e (cons_ne _ _)
  · obtain ⟨rfl, rfl⟩ := cons_inj.mp e
    obtain ⟨h1, h2, -, h4, h5, -⟩ := vn_tv.mp h
    exact vn_tv.mpr ⟨h1, h2, k, h4, h5, l⟩
theorem vn_list (h : Vn x) : x = 0 ∨ ∃ q r, x = cons q r := (vn_cases h).imp id fun ⟨p, r, e, _⟩ => ⟨p, r, e⟩
theorem lt_cons_r (p r : 𝔐.N) : r < cons p r := by simpa using tl_lt (cons_ne p r)
/-- Below a term, for notations: the first term is below it. -/
theorem vlt_iff (h : Vn x) : vLt x (cons p 0) ↔ Hlt x p := by
  rcases vn_cases h with rfl | ⟨q, r, rfl, -, k, l⟩
  · exact iff_of_true zero_vLt (.inl rfl)
  · rw [vLt_cons, hlt_cons]
    refine ⟨fun h => h.elim id fun h => absurd h.2 ?_, .inl⟩
    rcases vn_list k with rfl | ⟨q, r, rfl⟩
    · exact vLt_irr
    · unfold vLt; rw [cV_cons_zero]; simp
/-- **The rest of a notation is smaller.** -/
theorem tail_lt : ∀ r p : 𝔐.N, Vn r → Hle r p → vLt r (cons p r) := by
  refine strong2 (R := fun r p => Vn r → Hle r p → vLt r (cons p r)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, sig_vLt.ap2]) fun r ih p h l => ?_
  rcases vn_cases h with rfl | ⟨q, s, rfl, -, k, m⟩
  · exact zero_vLt
  · rw [hle_cons] at l
    rw [vLt_cons]
    cases e : cV (cons q 0) (cons p 0)
    · exact .inl e
    · exact .inr ⟨rfl, ih _ (lt_cons_r _ _) q k m⟩
    · exact absurd e l

/-! ### The natural sum -/

open Classical in
theorem vs_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ a b, A a b = if a = 0 then b else if b = 0 then a else
    if cV (cons (hd a) 0) (cons (hd b) 0) = .lt then cons (hd b) (A a (tl b)) else cons (hd a) (A (tl a) b) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a b s => if a = 0 then b else if b = 0 then a else
    if cV (cons (hd a) 0) (cons (hd b) 0) = .lt then cons (hd b) (ent s (pair a (tl b))) else cons (hd a) (ent s (pair (tl a) b))) (by odd [OFn.sig, ofn_cV.app2])
  refine ⟨F, hF, fun a b => ?_⟩
  obtain ⟨s, h, val⟩ := e a b
  rw [h]; split_ifs with h1 h2
  · rfl
  · rfl
  · rw [val _ _ (add_lt_add_right (tl_lt h2) a)]
  · rw [val _ _ (add_lt_add_left (tl_lt h1) b)]
/-- **The natural sum**, on all numbers: two lists are merged. -/
noncomputable def vs (a b : 𝔐.N) : 𝔐.N := vs_ex.choose a b
theorem fn_vs : Fn fun v : Fin 2 → 𝔐.N => vs (v 0) (v 1) := vs_ex.choose_spec.1
@[simp] theorem vs_zl (b : 𝔐.N) : vs 0 b = b := by classical rw [vs, vs_ex.choose_spec.2, if_pos rfl]
@[simp] theorem vs_zr (a : 𝔐.N) : vs a 0 = a := by
  classical
  by_cases h : a = 0
  · rw [h, vs_zl]
  · rw [vs, vs_ex.choose_spec.2, if_neg h, if_pos rfl]
/-- The larger first term comes first. -/
theorem vs_left (h : Hle b p) : vs (cons p a) b = cons p (vs a b) := by
  classical
  by_cases b0 : b = 0
  · rw [b0, vs_zr, vs_zr]
  rw [vs, vs_ex.choose_spec.2, if_neg (cons_ne _ _), if_neg b0, hd_cons, tl_cons, if_neg]; · rfl
  intro c; exact h.resolve_left b0 (cV_gt.mpr c)
theorem vs_right_lt (h : Hlt a p) : vs a (cons p b) = cons p (vs a b) := by
  classical
  by_cases a0 : a = 0
  · rw [a0, vs_zl, vs_zl]
  rw [vs, vs_ex.choose_spec.2, if_neg a0, if_neg (cons_ne _ _), hd_cons, tl_cons, if_pos (show cV _ _ = .lt from h.resolve_left a0)]; rfl
/-- The same on the right, also for equal first terms. -/
theorem vs_right (hb : Hle b p) (hp : Vn (cons p 0)) : ∀ a : 𝔐.N, Vn a → Hle a p → vs a (cons p b) = cons p (vs a b) := by
  refine strong1 (R := fun a => Vn a → Hle a p → vs a (cons p b) = cons p (vs a b)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, fn_vs.app2]) fun a ih h l => ?_
  rcases vn_cases h with rfl | ⟨q, a', rfl, hq, k, m⟩
  · rw [vs_zl, vs_zl]
  · rw [hle_cons] at l
    cases e : cV (cons q 0) (cons p 0)
    · exact vs_right_lt (hlt_cons.mpr e)
    · obtain ⟨rfl, -⟩ := cons_inj.mp (eq_of_cV hq.1 hp.1 e)
      rw [vs_left (hle_cons.mpr l), ih _ (lt_cons_r _ _) k m, vs_left hb]
    · exact absurd e l
/-- **The sum of two notations is a notation**; its first term is the larger one. -/
theorem vn_vs' : ∀ a b : 𝔐.N, Vn a → Vn b → Vn (vs a b) ∧ (vs a b = 0 ∨ vs a b = cons (hd a) (tl (vs a b)) ∧ a ≠ 0 ∨ vs a b = cons (hd b) (tl (vs a b)) ∧ b ≠ 0) := by
  refine ind_sum2 (R := fun a b => Vn a → Vn b → Vn (vs a b) ∧ (vs a b = 0 ∨ vs a b = cons (hd a) (tl (vs a b)) ∧ a ≠ 0 ∨ vs a b = cons (hd b) (tl (vs a b)) ∧ b ≠ 0)) (by simp only [ne_eq]; odd [sig_vn.ap1, fn_vs.app2]) fun a b ih ha hb => ?_
  rcases vn_cases ha with rfl | ⟨p, a', rfl, hp, ha', la⟩
  · rw [vs_zl]; refine ⟨hb, ?_⟩
    rcases vn_list hb with rfl | ⟨q, r, rfl⟩; exacts [.inl rfl, .inr (.inr (by simp))]
  rcases vn_cases hb with rfl | ⟨q, b', rfl, hq, hb', lb⟩
  · rw [vs_zr]; exact ⟨ha, .inr (.inl (by simp))⟩
  rcases cV_total (cons q 0) (cons p 0) with l | l
  · obtain ⟨i1, i2⟩ := ih a' (cons q b') (add_lt_add_left (lt_cons_r _ _) _) ha' hb
    rw [vs_left (hle_cons.mpr l)]
    refine ⟨vn_cons hp i1 ?_, .inr (.inl (by simp))⟩
    rcases i2 with e | ⟨e, a0⟩ | ⟨e, -⟩
    · rw [e]; exact hle_zero
    · rw [e, hle_cons]; exact la.resolve_left a0
    · rw [e, hle_cons, hd_cons]; exact l
  · obtain ⟨i1, i2⟩ := ih (cons p a') b' (add_lt_add_right (lt_cons_r _ _) _) ha hb'
    rw [vs_right_lt (hlt_cons.mpr l)]
    refine ⟨vn_cons hq i1 ?_, .inr (.inr (by simp))⟩
    rcases i2 with e | ⟨e, -⟩ | ⟨e, b0⟩
    · rw [e]; exact hle_zero
    · rw [e, hle_cons, hd_cons]; exact l.le
    · rw [e, hle_cons]; exact lb.resolve_left b0
theorem vn_vs (h : Vn a) (k : Vn b) : Vn (vs a b) := (vn_vs' a b h k).1
theorem hlt_vs (h : Vn a) (k : Vn b) (l : Hlt a p) (m : Hlt b p) : Hlt (vs a b) p := by
  rcases (vn_vs' a b h k).2 with e | ⟨e, a0⟩ | ⟨e, b0⟩
  · exact .inl e
  · rw [e, hlt_cons]; exact l.resolve_left a0
  · rw [e, hlt_cons]; exact m.resolve_left b0
/-- **Below a single term the notations are closed under the sum.** -/
theorem below_vs (h : Vn a) (k : Vn b) (l : vLt a (cons p 0)) (m : vLt b (cons p 0)) : vLt (vs a b) (cons p 0) :=
  (vlt_iff (vn_vs h k)).mpr (hlt_vs h k ((vlt_iff h).mp l) ((vlt_iff k).mp m))

/-- **The sum is strictly monotone in both arguments.** -/
theorem vs_mono : ∀ a c b : 𝔐.N, Vn a → Vn c → Vn b → vLt a c → vLt (vs a b) (vs c b) ∧ vLt (vs b a) (vs b c) := by
  refine ind_sum3 (R := fun a c b => Vn a → Vn c → Vn b → vLt a c → vLt (vs a b) (vs c b) ∧ vLt (vs b a) (vs b c)) (by unfold vLt; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, fn_vs.app2]) fun a c b ih ha hc hb l => ?_
  rcases vn_cases hc with rfl | ⟨q, c', rfl, hq, hc', lc⟩
  · rcases vn_list ha with rfl | ⟨p, r, rfl⟩
    · exact absurd l vLt_irr
    · rw [vLt, cV_cons_zero] at l; cases l
  rcases vn_cases hb with rfl | ⟨f, b', rfl, hf, hb', lb⟩
  · simpa using l
  -- the first term of a is at most q
  have aq : Hle a q := by
    rcases vn_list ha with rfl | ⟨p, r, rfl⟩
    · exact hle_zero
    · rw [hle_cons]; rcases vLt_cons.mp l with h | h; exacts [h.le, by rw [h.1]; simp]
  rcases cV_total (cons q 0) (cons f 0) with m | m
  · -- the first term of b is the largest
    have i := ih a (cons q c') b' (add_lt_add_right (lt_cons_r _ _) _) ha hc hb' l
    rw [vs_right lb hf a ha (aq.tr m), vs_right lb hf _ hc (hle_cons.mpr m), vs_left (aq.tr m), vs_left (hle_cons.mpr m), vLt_same, vLt_same]
    exact i
  · -- the first term of c is the largest
    rw [vs_left (hle_cons.mpr m.le), vs_right lc hq _ hb (hle_cons.mpr m.le)]
    have small (h : Hlt a q) : vLt (vs a (cons f b')) (cons q (vs c' (cons f b'))) ∧ vLt (vs (cons f b') a) (cons q (vs (cons f b') c')) :=
      ⟨(hlt_vs ha hb h (hlt_cons.mpr m)).vlt (vn_list (vn_vs ha hb)), (hlt_vs hb ha (hlt_cons.mpr m) h).vlt (vn_list (vn_vs hb ha))⟩
    rcases vn_cases ha with rfl | ⟨p, a', rfl, hp, ha', la⟩
    · exact small hlt_zero
    · rcases vLt_cons.mp l with h | ⟨h, h'⟩
      · exact small (hlt_cons.mpr h)
      · obtain ⟨rfl, -⟩ := cons_inj.mp (eq_of_cV hp.1 hq.1 h)
        rw [vs_left (hle_cons.mpr m.le), vs_right la hp _ hb (hle_cons.mpr m.le), vLt_same, vLt_same]
        exact ih a' c' _ (add_lt_add_left (add_lt_add (lt_cons_r _ _) (lt_cons_r _ _)) _) ha' hc' hb h'
theorem vs_l (ha : Vn a) (hb : Vn b) (hc : Vn c) (h : vLt a c) : vLt (vs a b) (vs c b) := (vs_mono a c b ha hc hb h).1
theorem vs_r (ha : Vn a) (hb : Vn b) (hc : Vn c) (h : vLt a c) : vLt (vs b a) (vs b c) := (vs_mono a c b ha hc hb h).2
theorem zero_le_vn (h : Vn a) : cV 0 a ≠ .gt := by rcases vn_list h with rfl | ⟨p, r, rfl⟩; exacts [by rw [cV_refl]; simp, by rw [cV_zero_cons]; simp]
theorem pos_vn (h : Vn a) (a0 : a ≠ 0) : vLt 0 a := by rcases vn_list h with rfl | ⟨p, r, rfl⟩; exacts [absurd rfl a0, zero_vLt]
theorem lt_pos (ha : Vn a) (hb : Vn b) (h : vLt 0 a) : vLt b (vs a b) := by have := vs_l vn_zero hb ha h; rwa [vs_zl] at this
theorem lt_pos' (ha : Vn a) (hb : Vn b) (h : vLt 0 b) : vLt a (vs a b) := by have := vs_r vn_zero ha hb h; rwa [vs_zr] at this
theorem le_vs (ha : Vn a) (hb : Vn b) : cV a (vs a b) ≠ .gt := by
  by_cases b0 : b = 0
  · rw [b0, vs_zr, cV_refl]; simp
  · exact (lt_pos' ha hb (pos_vn hb b0)).le
theorem le_vs' (ha : Vn a) (hb : Vn b) : cV b (vs a b) ≠ .gt := by
  by_cases a0 : a = 0
  · rw [a0, vs_zl, cV_refl]; simp
  · exact (lt_pos ha hb (pos_vn ha a0)).le

/-! ### Successors, ω^(a+1) and ε_(a+1) -/

/-- 1 = φ_0(0). -/
def one' : 𝔐.N := tv 0 0 0 0
/-- a + 1. -/
noncomputable def vS (a : 𝔐.N) : 𝔐.N := vs a one'
/-- **φ_0(a+1) = ω^(a+1)** and **φ_1(a+1) = ε_(a+1)**. -/
noncomputable def vw (a : 𝔐.N) : 𝔐.N := tv 0 0 (vS a) 0
noncomputable def ve (a : 𝔐.N) : 𝔐.N := tv 0 one' (vS a) 0
theorem fn_vS : Fn fun v : Fin 1 → 𝔐.N => vS (v 0) := by unfold vS; rdd [fn_vs.app2]
theorem fn_vw : Fn fun v : Fin 1 → 𝔐.N => vw (v 0) := by unfold vw; rdd [fn_vS.app1, Fn.tv]
theorem fn_ve : Fn fun v : Fin 1 → 𝔐.N => ve (v 0) := by unfold ve; rdd [fn_vS.app1, Fn.tv]
theorem vn_one : Vn (one' : 𝔐.N) := vn_tv.mpr ⟨vn_zero, vn_zero, vn_zero, zero_vLt, zero_vLt, hle_zero⟩
theorem vn_vS (h : Vn a) : Vn (vS a) := vn_vs h vn_one
theorem lt_vS (h : Vn a) : vLt a (vS a) := lt_pos' h vn_one zero_vLt
theorem pos_vS (h : Vn a) : vLt 0 (vS a) := le_vLt (zero_le_vn h) (lt_vS h)
theorem vS_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vS a) (vS b) := vs_l h vn_one k l
/-- The comparison of two terms: with the same function, and with a smaller one. -/
theorem tv_same {b c c' : 𝔐.N} : cV (tv 0 b c 0) (tv 0 b c' 0) = cV c c' := by
  classical
  have h := cV_pt (tv 0 b c 0) (tv 0 b c' 0); rw [pt_tv, pt_tv] at h
  rw [h, TV]; simp [cV_refl]
theorem tv_less {b b' c c' : 𝔐.N} (l : vLt b b') (h : vLt c (tv 0 b' c' 0)) : vLt (tv 0 b c 0) (tv 0 b' c' 0) := by
  classical
  have e := cV_pt (tv 0 b c 0) (tv 0 b' c' 0); rw [pt_tv, pt_tv] at e
  rw [vLt, e, TV]; simp [cV_refl, show cV b b' = .lt from l, show cV c (tv 0 b' c' 0) = .lt from h]
theorem tv_more {b b' c c' : 𝔐.N} (l : vLt b' b) (h : vLt (tv 0 b c 0) c') : vLt (tv 0 b c 0) (tv 0 b' c' 0) := by
  classical
  have e := cV_pt (tv 0 b c 0) (tv 0 b' c' 0); rw [pt_tv, pt_tv] at e
  have h' : cV c' (tv 0 b c 0) = .gt := cV_gt.mpr h
  rw [vLt, e, TV]; simp [cV_refl, cV_gt.mpr l, h']
/-- a + 1 is no single term with a function other than φ_0. -/
theorem vS_term (h : Vn a) {b c r : 𝔐.N} (e : vS a = tv 0 b c r) : b = 0 ∨ vLt (tv 0 b c 0) (vS a) := by
  by_cases r0 : r = 0
  · left
    rcases vn_cases h with rfl | ⟨p, a', rfl, hp, ha, l⟩
    · rw [vS, vs_zl, one', r0] at e; simp only [tv, cons_inj] at e; exact e.1.2.1.symm
    · have o : Hle (one' : 𝔐.N) p := by
        rcases vn_out hp with e | ⟨b, c, r, e⟩
        · exact absurd e (cons_ne _ _)
        · obtain ⟨rfl, -⟩ := cons_inj.mp e
          rw [one', tv, hle_cons]
          by_cases b0 : b = 0
          · rw [b0]; change cV (tv 0 0 0 0) (tv 0 0 c 0) ≠ .gt; rw [tv_same]; exact zero_le_vn (vn_tv.mp hp).2.1
          · exact (tv_less (pos_vn (vn_tv.mp hp).1 b0) zero_vLt).le
      rw [vS, vs_left o] at e
      have k := (cons_inj.mp e).2
      have := pos_vS ha; rw [vS, k, r0] at this; exact absurd this vLt_irr
  · right
    have v := vn_vS h; rw [e] at v ⊢
    exact vLt_same.mpr (pos_vn (vn_tv.mp v).2.2.1 r0)
/-- **Each notation up to a+1 is below φ_b(a+1).** -/
theorem lt_tv {b : 𝔐.N} (hb : Vn b) (h : Vn a) : ∀ x, Vn x → cV x (vS a) ≠ .gt → vLt x (tv 0 b (vS a) 0) := by
  have hs := vn_vS h
  refine strong1 (R := fun x => Vn x → cV x (vS a) ≠ .gt → vLt x (tv 0 b (vS a) 0)) (by odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, sig_vLt.ap2]) fun x ih hx l => ?_
  rcases vn_out hx with rfl | ⟨b', c', r, rfl⟩
  · exact zero_vLt
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := vn_tv.mp hx
  have t : cV (tv 0 b' c' 0) (tv 0 b' c' r) ≠ .gt := by rw [tv, tv, cV_cons, cV_refl]; exact zero_le_vn v3
  have c1 : vLt c' (vS a) := vLt_le v5 (cV_le_tr t l)
  have k : vLt (tv 0 b' c' 0) (tv 0 b (vS a) 0) := by
    cases e : cV b' b
    · refine tv_less e (ih c' ?_ v2 c1.le)
      have := a3_lt (tv_ne 0 b' c' r); rwa [a3_tv] at this
    · rw [eq_of_cV v1.1 hb.1 e]; rw [vLt, tv_same]; exact c1
    · refine tv_more (cV_gt.mp e) ?_
      have g := cV_le_tr t l
      cases e' : cV (tv 0 b' c' 0) (vS a)
      · exact e'
      · have h2 := eq_of_cV (vn_tv.mpr ⟨v1, v2, vn_zero, v4, v5, hle_zero⟩).1 hs.1 e'
        rcases vS_term h h2.symm with b0 | m
        · rw [b0] at e; exact absurd e (zero_le_vn hb)
        · exact m
      · exact absurd e' g
  exact vLt_cons.mpr (.inl k)
theorem vn_vw (h : Vn a) : Vn (vw a) := vn_tv.mpr ⟨vn_zero, vn_vS h, vn_zero, zero_vLt, lt_tv vn_zero h _ (vn_vS h) (by rw [cV_refl]; simp), hle_zero⟩
theorem vn_ve (h : Vn a) : Vn (ve a) :=
  vn_tv.mpr ⟨vn_one, vn_vS h, vn_zero, tv_less (show vLt 0 one' from zero_vLt) zero_vLt, lt_tv vn_one h _ (vn_vS h) (by rw [cV_refl]; simp), hle_zero⟩
theorem pos_vw (a : 𝔐.N) : vLt 0 (vw a) := zero_vLt
theorem pos_ve (a : 𝔐.N) : vLt 0 (ve a) := zero_vLt
theorem lt_vw (h : Vn a) : vLt a (vw a) := lt_tv vn_zero h a h (lt_vS h).le
theorem lt_ve (h : Vn a) : vLt a (ve a) := lt_tv vn_one h a h (lt_vS h).le
/-- **The notations below ω^(c+1) are closed under the sum.** -/
theorem below_vw (h : Vn a) (k : Vn b) (l : vLt a (vw c)) (m : vLt b (vw c)) : vLt (vs a b) (vw c) := below_vs h k l m
theorem below_ve (h : Vn a) (k : Vn b) (l : vLt a (ve c)) (m : vLt b (ve c)) : vLt (vs a b) (ve c) := below_vs h k l m
/-- **a and b are below ω^(a#b+1).** -/
theorem lt_vw_vs (h : Vn a) (k : Vn b) : vLt a (vw (vs a b)) ∧ vLt b (vw (vs a b)) := ⟨le_vLt (le_vs h k) (lt_vw (vn_vs h k)), le_vLt (le_vs' h k) (lt_vw (vn_vs h k))⟩
theorem vw_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vw a) (vw b) := by rw [vLt, vw, vw, tv_same]; exact vS_lt h k l
theorem ve_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (ve a) (ve b) := by rw [vLt, ve, ve, tv_same]; exact vS_lt h k l
/-- **The notations below ε_(c+1) are closed under a ↦ ω^(a+1).** -/
theorem vw_lt_ve (h : Vn a) (l : vLt a (ve c)) : vLt (vw a) (ve c) :=
  tv_less zero_vLt (below_ve h vn_one l (tv_less zero_vLt zero_vLt))

/-! ### Numbers -/

theorem vk_ex : ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ G 0 = 0 ∧ ∀ n, G (n + 1) = tv 0 0 0 (G n) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else tv 0 0 0 (ent s (pd x))) (by tdd [Fn.tv])
  refine ⟨F, hF, ?_, fun n => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e (n + 1)
    rw [h, if_neg (RCA0.succ_ne_zero _), pd_succ, val _ (lt_succ_self n)]
/-- **The notation of the number n.** -/
noncomputable def vk (n : 𝔐.N) : 𝔐.N := vk_ex.choose n
theorem fn_vk : Fn fun v : Fin 1 → 𝔐.N => vk (v 0) := vk_ex.choose_spec.1
theorem vk_zero : vk (0 : 𝔐.N) = 0 := vk_ex.choose_spec.2.1
theorem vk_succ (n : 𝔐.N) : vk (n + 1) = tv 0 0 0 (vk n) := vk_ex.choose_spec.2.2 n
theorem vn_vk (n : 𝔐.N) : Vn (vk n) ∧ Hle (vk n) (cons 0 (cons 0 0)) := by
  refine strong1 (R := fun n => Vn (vk n) ∧ Hle (vk n) (cons 0 (cons 0 0))) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, fn_vk.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero]; exact ⟨vn_zero, hle_zero⟩
  · rw [vk_succ, tv, hle_cons, cV_refl]
    exact ⟨vn_cons vn_one (ih n (lt_succ_self n)).1 (ih n (lt_succ_self n)).2, by simp⟩
theorem vk_lt_succ (n : 𝔐.N) : vLt (vk n) (vk (n + 1)) := by rw [vk_succ]; exact tail_lt _ _ (vn_vk n).1 (vn_vk n).2
/-- **The order of the numbers.** -/
theorem vk_lt {n m : 𝔐.N} (h : n < m) : vLt (vk n) (vk m) := by
  revert h
  refine strong1 (R := fun m => n < m → vLt (vk n) (vk m)) (by unfold vLt; odd [OFn.sig, ofn_cV.app2, fn_vk.app1]) (fun m ih h => ?_) m
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact absurd h (not_lt_zero _)
  · rcases ((lt_succ_le _ _).mp h).lt_or_eq with l | rfl
    · exact vLt_tr (ih m (lt_succ_self m) l) (vk_lt_succ m)
    · exact vk_lt_succ n
/-- **ω = φ_0(1)**, above each number. -/
def vom : 𝔐.N := tv 0 0 one' 0
theorem vn_vom : Vn (vom : 𝔐.N) := vn_tv.mpr ⟨vn_zero, vn_one, vn_zero, zero_vLt, by rw [vLt, one', tv_same]; exact zero_vLt, hle_zero⟩
theorem vk_om (n : 𝔐.N) : vLt (vk n) vom := (vlt_iff (vn_vk n).1).mpr ((vn_vk n).2.elim .inl fun h => .inr (le_vLt h (show vLt (tv 0 0 0 0) (tv 0 0 one' 0) by rw [vLt, tv_same]; exact zero_vLt)))
end LogicUnity.CrossRepo.WeakBase
