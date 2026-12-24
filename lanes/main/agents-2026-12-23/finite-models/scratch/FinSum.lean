import FinSource

/-!
# WEAK BASE, finite objects: the operations on sums in every model of RCA₀ (section 6 of the paper proof)

* `cA c d`: the comparison of the first atoms (none is below each expression); `ST_eq`: the comparison of the first terms is that of the atoms, then that of the exponents.
* `Go x`: x is literally a list of terms, it is sorted, and its exponents are in normal form. `go_son`, `go_smul`, `go_sm`: the operations keep this.
* (5a) `tl_lt_self`; (5c) `le_sadd_l`; (5d) `le_sadd_r`; (5e) `sadd_mono`; `sadd_assoc`, `smul_smul`; (5f) `le_smul`, `smul_mono`; (5g) `sm_live`, `sm_mono`.
* (6) `PB x a`; `pb_sadd`, `pb_smul`, `pb_le`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### First terms -/

open Classical in
noncomputable def cA (c d : 𝔐.N) : Ordering := if op c = 0 then (if op d = 0 then .eq else .lt) else if op d = 0 then .gt else cE (ato c) (ato d)
theorem ST_eq (c d : 𝔐.N) : ST cE c d = sel (cA c d) .lt (cN (xp c) (xp d)) .gt := by unfold ST cA; split_ifs <;> simp
theorem ST_T3 (x y z : 𝔐.N) : T3 (ST cE x y) (ST cE y z) (ST cE x z) := by
  have A := (cE_T3 (ato x) (ato y) (ato z)).sel (cN_T3 (xp x) (xp y) (xp z))
  have B := cN_T3 (xp x) (xp y) (xp z)
  unfold ST
  by_cases a : op x = 0 <;> by_cases b : op y = 0 <;> by_cases c : op z = 0 <;> simp only [a, b, c, if_true, if_false] <;> first | exact A | exact B | (simp [T3])
theorem ST_swap (x y : 𝔐.N) : ST cE x y = (ST cE y x).swap := by
  unfold ST
  by_cases a : op x = 0 <;> by_cases b : op y = 0 <;> simp only [a, b, if_true, if_false]
  · exact cN_swap _ _
  · rfl
  · rfl
  · rw [cE_swap (ato x), cN_swap (xp x)]; cases cE (ato y) (ato x) <;> simp
theorem cN_refl (a : 𝔐.N) : cN a a = .eq := by have := cN_swap a a; revert this; cases cN a a <;> simp
theorem ST_refl (x : 𝔐.N) : ST cE x x = .eq := by have := ST_swap x x; revert this; cases ST cE x x <;> simp
/-- Only the first terms count. -/
theorem ST_congr {x x' y y' : 𝔐.N} (h : hd x = hd x') (k : hd y = hd y') : ST cE x y = ST cE x' y' := by simp only [ST, op, xp, ato, h, k]

theorem cC_ne {x y : 𝔐.N} (h : x ≠ 0) (k : y ≠ 0) : cC x y = sel (ST cE x y) .lt (cC (tl x) (tl y)) .gt := by rw [cC_def]; simp [SC, h, k]
theorem cC_zero {y : 𝔐.N} (h : y ≠ 0) : cC 0 y = .lt := by rw [cC_def]; simp [SC, h]
theorem cC_zero_le (y : 𝔐.N) : cC 0 y ≠ .gt := by
  by_cases h : y = 0
  · rw [h, cC_refl]; simp
  · rw [cC_zero h]; simp
theorem cC_le_nil {x : 𝔐.N} (h : cC x 0 ≠ .gt) : x = 0 := by by_contra k; exact h (cC_nil x k)
theorem cC_trans {x y z : 𝔐.N} (h : cC x y ≠ .gt) (k : cC y z ≠ .gt) : cC x z ≠ .gt := (cC_T3 x y z).1 h k

/-! ### Sorted sums -/

open Classical in
theorem go_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ x, P x ↔ x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ P (tl x) := by
  have hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ST cE (v 0) (v 1) ≠ .gt := (ofn_ST.sig .gt).not
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ ent s (tl x) = 1 then 1 else 0)
    (by simp only [tm]; odd [Fn.op, Fn.xp, sig_nf.ap1, Sig0.ap2 (P := fun x y => ST cE x y ≠ .gt) hS])
  refine ⟨fun t => F t = 1, by rdd [hF.app1], fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  beta_reduce
  rw [h]
  by_cases t0 : t = 0
  · simp [t0]
  · rw [val _ (tl_lt t0)]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false one_ne.symm h
/-- x is a list of terms, sorted, and its exponents are in normal form. -/
def Go (x : 𝔐.N) : Prop := go_ex.choose x
theorem sig_go : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Go (v 0) := go_ex.choose_spec.1
theorem go_iff {x : 𝔐.N} : Go x ↔ x = 0 ∨ x = tm (op x) (xp x) (tl x) ∧ NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ Go (tl x) := go_ex.choose_spec.2 x
@[simp] theorem go_nil : Go (0 : 𝔐.N) := go_iff.mpr (.inl rfl)
theorem Go.ne {x : 𝔐.N} (h : Go x) (k : x ≠ 0) : NF (xp x) ∧ (tl x = 0 ∨ ST cE (tl x) x ≠ .gt) ∧ Go (tl x) := ((go_iff.mp h).resolve_left k).2
/-- A sum that is not empty is literally a first term and a rest. -/
theorem Go.eq {x : 𝔐.N} (h : Go x) (k : x ≠ 0) : x = tm (op x) (xp x) (tl x) := ((go_iff.mp h).resolve_left k).1
theorem go_one {o e : 𝔐.N} (h : NF e) : Go (tm o e 0) := go_iff.mpr (.inr ⟨by rw [op_tm, xp_tm, tl_tm], by rwa [xp_tm], .inl (tl_tm _ _ _), by rw [tl_tm]; exact go_nil⟩)

/-- **(5a)** The rest of a sorted sum is smaller. -/
theorem tl_lt_self {x : 𝔐.N} (h : Go x) (k : x ≠ 0) : cC (tl x) x = .lt := by
  refine strong1 (R := fun x => Go x → x ≠ 0 → cC (tl x) x = .lt) (by odd [sig_go.ap1, OFn.sig, ofn_cC.app2]) (fun x ih h k => ?_) x h k
  obtain ⟨-, a, b⟩ := h.ne k
  by_cases t : tl x = 0
  · rw [t, cC_zero k]
  · have i := ih _ (tl_lt k) b t
    have a := a.resolve_left t
    rw [cC_ne t k, i]; revert a; cases ST cE (tl x) x <;> simp

/-! ### ⊕ -/

theorem son_ne {x : 𝔐.N} (h : x ≠ 0) (y : 𝔐.N) : son x y = sel (ST cE x y) y (cons (hd x) (son (tl x) y)) (cons (hd x) (son (tl x) y)) := by
  rw [son, son_ex.choose_spec.2, if_neg h]; rfl
theorem son_lt {x y : 𝔐.N} (h : ST cE x y = .lt) : son x y = y := by
  by_cases k : x = 0
  · rw [k, son_zero]
  · rw [son_ne k, h]; rfl
theorem son_ge {x y : 𝔐.N} (h : x ≠ 0) (k : ST cE x y ≠ .lt) : son x y = cons (hd x) (son (tl x) y) := by rw [son_ne h]; revert k; cases ST cE x y <;> simp
/-- The first term of x ⊕ y. -/
theorem son_head (x : 𝔐.N) {y : 𝔐.N} (y0 : y ≠ 0) : son x y ≠ 0 ∧ ((x = 0 ∨ ST cE x y = .lt) ∧ son x y = y ∨ x ≠ 0 ∧ ST cE x y ≠ .lt ∧ hd (son x y) = hd x) := by
  by_cases x0 : x = 0
  · subst x0; rw [son_zero]; exact ⟨y0, .inl ⟨.inl rfl, rfl⟩⟩
  by_cases h : ST cE x y = .lt
  · rw [son_lt h]; exact ⟨y0, .inl ⟨.inr h, rfl⟩⟩
  · rw [son_ge x0 h]; exact ⟨cons_ne _ _, .inr ⟨x0, h, hd_cons _ _⟩⟩

theorem go_son {x y : 𝔐.N} (hx : Go x) (hy : Go y) (y0 : y ≠ 0) : Go (son x y) := by
  refine strong1 (R := fun x => Go x → Go (son x y)) (by odd [sig_go.ap1, fn_son.app2]) (fun x ih hx => ?_) x hx
  by_cases x0 : x = 0
  · rw [x0, son_zero]; exact hy
  by_cases h : ST cE x y = .lt
  · rw [son_lt h]; exact hy
  obtain ⟨a, b, c⟩ := hx.ne x0
  have yx : ST cE y x ≠ .gt := by rw [ST_swap]; revert h; cases ST cE x y <;> simp
  rw [son_ge x0 h]
  refine go_iff.mpr (.inr ⟨?_, ?_, .inr ?_, by rw [tl_cons]; exact ih _ (tl_lt x0) c⟩)
  · have e := congrArg hd (hx.eq x0)
    rw [tm, hd_cons] at e
    rw [op, xp, hd_cons, tl_cons, tm]; exact congrArg (fun h => cons h _) e
  · rw [xp, hd_cons]; exact a
  · rw [tl_cons]
    rcases (son_head (tl x) y0).2 with ⟨-, e⟩ | ⟨t0, -, e⟩
    · rw [e, ST_congr (x' := y) (y' := x) rfl (hd_cons _ _)]; exact yx
    · rw [ST_congr e (hd_cons _ _)]; exact b.resolve_left t0
/-- **(5b)** -/
theorem go_sadd {x y : 𝔐.N} (hx : Go x) (hy : Go y) : Go (sadd x y) := by
  by_cases h : y = 0
  · rw [h, sadd_nil]; exact hx
  · rw [sadd_cons h]; exact go_son hx hy h
theorem sadd_ne {x y : 𝔐.N} : sadd x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  by_cases h : y = 0
  · simp [h]
  · rw [sadd_cons h]; exact iff_of_true (son_head x h).1 (.inr h)

theorem le_son_l (x : 𝔐.N) {y : 𝔐.N} (y0 : y ≠ 0) : cC x (son x y) ≠ .gt := by
  refine strong1 (R := fun x => cC x (son x y) ≠ .gt) ((OFn.sig (by odd [ofn_cC.app2, fn_son.app2]) .gt).not) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0]; exact cC_zero_le _
  by_cases h : ST cE x y = .lt
  · rw [son_lt h, cC_ne x0 y0, h]; simp
  · rw [son_ge x0 h, cC_ne x0 (cons_ne _ _), ST_congr (x' := x) (y' := x) rfl (hd_cons _ _), ST_refl, sel_eq, tl_cons]; exact ih _ (tl_lt x0)
/-- **(5c)** -/
theorem le_sadd_l (x y : 𝔐.N) : cC x (sadd x y) ≠ .gt := by
  by_cases h : y = 0
  · rw [h, sadd_nil, cC_refl]; simp
  · rw [sadd_cons h]; exact le_son_l x h

theorem le_son_r (x : 𝔐.N) {y : 𝔐.N} (hy : Go y) (y0 : y ≠ 0) : cC y (son x y) ≠ .gt := by
  refine strong1 (R := fun x => cC y (son x y) ≠ .gt) ((OFn.sig (by odd [ofn_cC.app2, fn_son.app2]) .gt).not) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, son_zero, cC_refl]; simp
  by_cases h : ST cE x y = .lt
  · rw [son_lt h, cC_refl]; simp
  · rw [son_ge x0 h, cC_ne y0 (cons_ne _ _), ST_congr (x' := y) (y' := x) rfl (hd_cons _ _), tl_cons, ST_swap]
    have : cC (tl y) (son (tl x) y) ≠ .gt := cC_trans (by rw [tl_lt_self hy y0]; simp) (ih _ (tl_lt x0))
    revert h; cases ST cE x y <;> simp [this]
/-- **(5d)** -/
theorem le_sadd_r (x : 𝔐.N) {y : 𝔐.N} (hy : Go y) : cC y (sadd x y) ≠ .gt := by
  by_cases h : y = 0
  · rw [h]; exact cC_zero_le _
  · rw [sadd_cons h]; exact le_son_r x hy h

theorem le_head {x y : 𝔐.N} (x0 : x ≠ 0) (y0 : y ≠ 0) (h : cC x y ≠ .gt) : ST cE x y ≠ .gt := by rw [cC_ne x0 y0] at h; intro e; rw [e] at h; exact h rfl

theorem son_mono_l {y : 𝔐.N} (hy : Go y) (y0 : y ≠ 0) (x x' : 𝔐.N) (h : cC x x' ≠ .gt) : cC (son x y) (son x' y) ≠ .gt := by
  refine strong2 (R := fun x x' => cC x x' ≠ .gt → cC (son x y) (son x' y) ≠ .gt) ((OFn.sig (by odd [ofn_cC.app2]) .gt).not.imp (OFn.sig (by odd [ofn_cC.app2, fn_son.app2]) .gt).not) (fun x ih x' h => ?_) x x' h
  by_cases x0 : x = 0
  · rw [x0, son_zero]; exact le_son_r x' hy y0
  by_cases x0' : x' = 0
  · rw [x0'] at h; exact absurd (cC_le_nil h) x0
  by_cases k : ST cE x y = .lt
  · rw [son_lt k]; exact le_son_r x' hy y0
  have l := le_head x0 x0' h
  have k' : ST cE x' y ≠ .lt := fun e => k ((ST_T3 x x' y).2.2.1 l e)
  rw [son_ge x0 k, son_ge x0' k', cC_ne (cons_ne _ _) (cons_ne _ _), ST_congr (x' := x) (y' := x') (hd_cons _ _) (hd_cons _ _), tl_cons, tl_cons]
  have i := ih _ (tl_lt x0) (tl x')
  rw [cC_ne x0 x0'] at h
  revert h; cases ST cE x x' <;> simp <;> exact i
theorem son_mono_r {y y' : 𝔐.N} (y0 : y ≠ 0) (y0' : y' ≠ 0) (h : cC y y' ≠ .gt) (x : 𝔐.N) : cC (son x y) (son x y') ≠ .gt := by
  refine strong1 (R := fun x => cC (son x y) (son x y') ≠ .gt) ((OFn.sig (by odd [ofn_cC.app2, fn_son.app2]) .gt).not) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, son_zero, son_zero]; exact h
  have l := le_head y0 y0' h
  by_cases k : ST cE x y = .lt
  · rw [son_lt k, son_lt ((ST_T3 x y y').2.1 k l)]; exact h
  by_cases k' : ST cE x y' = .lt
  · rw [son_ge x0 k, son_lt k', cC_ne (cons_ne _ _) y0', ST_congr (x' := x) (y' := y') (hd_cons _ _) rfl, k']; simp
  · rw [son_ge x0 k, son_ge x0 k', cC_ne (cons_ne _ _) (cons_ne _ _), ST_congr (x' := x) (y' := x) (hd_cons _ _) (hd_cons _ _), ST_refl, tl_cons, tl_cons]; exact ih _ (tl_lt x0)
/-- **(5e)** -/
theorem sadd_mono {x x' y y' : 𝔐.N} (hy : Go y) (h : cC x x' ≠ .gt) (k : cC y y' ≠ .gt) : cC (sadd x y) (sadd x' y') ≠ .gt := by
  by_cases y0 : y = 0
  · rw [y0, sadd_nil]; exact cC_trans h (le_sadd_l _ _)
  by_cases y0' : y' = 0
  · rw [y0'] at k; exact absurd (cC_le_nil k) y0
  rw [sadd_cons y0, sadd_cons y0']
  exact cC_trans (son_mono_l hy y0 x x' h) (son_mono_r y0 y0' k x')

/-- **⊕ is associative**, for all numbers. -/
theorem son_assoc {y z : 𝔐.N} (y0 : y ≠ 0) (z0 : z ≠ 0) (x : 𝔐.N) : son (son x y) z = son x (son y z) := by
  refine strong1 (R := fun x => son (son x y) z = son x (son y z)) (by odd [fn_son.app2]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, son_zero, son_zero]
  have H : ST cE x (son y z) = .lt ↔ ST cE x y = .lt ∨ ST cE x z = .lt := by
    rcases (son_head y z0).2 with ⟨h, e⟩ | ⟨-, h, e⟩
    · rw [e]; exact ⟨.inr, fun k => k.elim (fun k => (ST_T3 x y z).2.1 k (by rw [h.resolve_left y0]; simp)) id⟩
    · rw [ST_congr (x' := x) (y' := y) rfl e]
      refine ⟨.inl, fun k => k.elim id fun k => (ST_T3 x z y).2.1 k ?_⟩
      rw [ST_swap]; revert h; cases ST cE y z <;> simp
  by_cases a : ST cE x y = .lt
  · rw [son_lt a, son_lt (H.mpr (.inl a))]
  have c : ST cE (cons (hd x) (son (tl x) y)) z = ST cE x z := ST_congr (hd_cons _ _) rfl
  by_cases b : ST cE x z = .lt
  · rw [son_ge x0 a, son_lt (c.trans b), son_lt (H.mpr (.inr b)), son_lt]
    refine (ST_T3 y x z).2.2.1 ?_ b
    rw [ST_swap]; revert a; cases ST cE x y <;> simp
  · rw [son_ge x0 a, son_ge (cons_ne _ _) (by rw [c]; exact b), son_ge x0 (fun e => (H.mp e).elim a b), hd_cons, tl_cons, ih _ (tl_lt x0)]
theorem sadd_assoc (x y z : 𝔐.N) : sadd (sadd x y) z = sadd x (sadd y z) := by
  by_cases z0 : z = 0
  · rw [z0, sadd_nil, sadd_nil]
  by_cases y0 : y = 0
  · rw [y0, sadd_nil, sadd_cons z0 0, son_zero]
  rw [sadd_cons z0, sadd_cons y0, sadd_cons z0, sadd_cons (son_head y z0).1]; exact son_assoc y0 z0 x
@[simp] theorem nil_sadd (y : 𝔐.N) : sadd 0 y = y := by
  by_cases h : y = 0
  · rw [h, sadd_nil]
  · rw [sadd_cons h, son_zero]

/-! ### ⊙ -/

theorem smul_ne {x f : 𝔐.N} : smul x f ≠ 0 ↔ x ≠ 0 := by
  unfold smul; split_ifs with h k <;> simp [h]
theorem go_smul {x f : 𝔐.N} (hx : Go x) (hf : NF f) : Go (smul x f) := by
  unfold smul; split_ifs with h k
  · exact go_nil
  · exact hx
  · exact go_one (nf_ad (hx.ne h).1 hf)
theorem ad_lt {e f : 𝔐.N} (he : NF e) (hf : NF f) (f0 : f ≠ 0) : cN e (ad e f) = .lt :=
  NT.lt_add_pos (⟨e, he⟩ : NT 𝔐) (b := ⟨f, hf⟩) (NT.pos_iff.mpr (NT.ne_iff.mp f0))
theorem ad_le {e f e' f' : 𝔐.N} (he : NF e) (hf : NF f) (he' : NF e') (hf' : NF f') (h : cN e e' ≠ .gt) (k : cN f f' ≠ .gt) : cN (ad e f) (ad e' f') ≠ .gt :=
  NT.add_mono (a := (⟨e, he⟩ : NT 𝔐)) (b := ⟨e', he'⟩) (e := ⟨f, hf⟩) (f := ⟨f', hf'⟩) h k
theorem smul_eq {x f : 𝔐.N} (h : x ≠ 0) (k : f ≠ 0) : smul x f = tm (op x) (ad (xp x) f) 0 := by rw [smul, if_neg h, if_neg k]
/-- (x ⊙ e) ⊙ f = x ⊙ (e + f). -/
theorem smul_smul {x e f : 𝔐.N} (hx : Go x) (he : NF e) (hf : NF f) : smul (smul x e) f = smul x (ad e f) := by
  by_cases x0 : x = 0
  · rw [x0, smul_nil, smul_nil, smul_nil]
  by_cases e0 : e = 0
  · rw [e0, smul_zero', ad_zero]
  let X : NT 𝔐 := ⟨xp x, (hx.ne x0).1⟩; let E : NT 𝔐 := ⟨e, he⟩; let F : NT 𝔐 := ⟨f, hf⟩
  by_cases f0 : f = 0
  · have : ad e f = e := by rw [f0]; exact congrArg Subtype.val (_root_.add_zero E)
    rw [this, f0, smul_zero']
  have k : ad e f ≠ 0 := NT.ne_iff.mpr (NT.add_ne (show F ≠ 0 from NT.ne_iff.mp f0) E)
  rw [smul_eq x0 e0, smul_eq (tm_ne _ _ _) f0, smul_eq x0 k, op_tm, xp_tm]
  exact congrArg (fun e => tm (op x) e 0) (congrArg Subtype.val (_root_.add_assoc X E F))
theorem cA_tm (x y o e s o' e' s' : 𝔐.N) (h : o = op x) (h' : o' = op y) : cA (tm o e s) (tm o' e' s') = cA x y := by subst h h'; simp [cA, ato]
theorem cA_refl (x : 𝔐.N) : cA x x = .eq := by unfold cA; split_ifs <;> simp [cE_refl]
/-- **(5f)**, first part. -/
theorem le_smul {x f : 𝔐.N} (hx : Go x) (hf : NF f) : cC x (smul x f) ≠ .gt := by
  by_cases x0 : x = 0
  · rw [x0]; exact cC_zero_le _
  by_cases f0 : f = 0
  · rw [f0, smul_zero', cC_refl]; simp
  have e : cA x (tm (op x) (ad (xp x) f) 0) = .eq := by rw [← cA_refl x]; simp [cA, ato]
  rw [smul_eq x0 f0, cC_ne x0 (tm_ne _ _ _), ST_eq, e, xp_tm, sel_eq, ad_lt (hx.ne x0).1 hf f0]; simp
/-- **(5f)**, second part. -/
theorem smul_mono {x y f g : 𝔐.N} (hx : Go x) (hy : Go y) (hf : NF f) (hg : NF g) (h : cC x y ≠ .gt) (k : cN f g ≠ .gt) : cC (smul x f) (smul y g) ≠ .gt := by
  by_cases x0 : x = 0
  · rw [x0, smul_nil]; exact cC_zero_le _
  by_cases y0 : y = 0
  · rw [y0] at h; exact absurd (cC_le_nil h) x0
  by_cases f0 : f = 0
  · rw [f0, smul_zero']; exact cC_trans h (le_smul hy hg)
  by_cases g0 : g = 0
  · rw [g0] at k; exact absurd (cN_nil f f0) k
  have l := le_head x0 y0 h
  rw [ST_eq] at l
  rw [smul_eq x0 f0, smul_eq y0 g0, cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA_tm x y _ _ _ _ _ _ rfl rfl, xp_tm, xp_tm, tl_tm, tl_tm, cC_refl]
  revert l
  cases cA x y
  · simp
  · intro l
    have := ad_le (hx.ne x0).1 hf (hy.ne y0).1 hg l k
    revert this; simp only [sel_eq]; cases cN (ad (xp x) f) (ad (xp y) g) <;> simp
  · simp

/-! ### The sum of a script -/

/-- Each number behaves as nil, as a letter, as s;t, or as a loop. -/
theorem scr_cases (t : 𝔐.N) : t = 0 ∨ t ≠ 0 ∧ ((∀ z a b c : 𝔐.N, scr t z a b c = a) ∨ (∀ z a b c : 𝔐.N, scr t z a b c = b) ∨ ∀ z a b c : 𝔐.N, scr t z a b c = c) := by
  by_cases h : t = 0
  · exact .inl h
  refine .inr ⟨h, ?_⟩
  by_cases a : hd t = 0
  · exact .inl fun _ _ _ _ => by rw [scr, if_neg h, if_pos a]
  by_cases b : hd t = 1
  · exact .inr (.inl fun _ _ _ _ => by rw [scr, if_neg h, if_neg a, if_pos b])
  · exact .inr (.inr fun _ _ _ _ => by rw [scr, if_neg h, if_neg a, if_neg b])
open Classical in
theorem sm_def (E t : 𝔐.N) : sm E t = scr t 0 (if tl t < leng E then tm (nth E (tl t) + 1) 0 0 else tm 0 0 0) (sadd (sm E (pa t)) (sm E (pb t))) (smul (sm E (pa t)) (cf (pb t))) :=
  sm_ex.choose_spec.2 E t
theorem cf_def (t : 𝔐.N) : cf t = scr t 0 (om 0 0 0) (ad (cf (pa t)) (cf (pb t))) (mp (cf (pa t)) (cf (pb t))) := cf_ex.choose_spec.2 0 t

theorem nf_one : NF (om 0 0 0 : 𝔐.N) := nf_om.mpr ⟨nf_zero, nf_zero, .inl rfl⟩
theorem nf_cf (t : 𝔐.N) : NF (cf t) := by
  refine strong1 (R := fun t => NF (cf t)) (by odd [sig_nf.ap1, fn_cf.app1]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, h | h | h⟩
  · rw [cf_nil]; exact nf_zero
  · rw [cf_def, h]; exact nf_one
  · rw [cf_def, h]; exact nf_ad (ih _ (pa_lt t0)) (ih _ (pb_lt t0))
  · rw [cf_def, h]; exact nf_mp (ih _ (pa_lt t0)) (ih _ (pb_lt t0))
/-- **(5b)** for scripts. -/
theorem go_sm (E t : 𝔐.N) : Go (sm E t) := by
  refine strong1 (R := fun t => Go (sm E t)) (by odd [sig_go.ap1, fn_sm.app2]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, h | h | h⟩
  · rw [sm_nil]; exact go_nil
  · rw [sm_def, h]; split_ifs <;> exact go_one nf_zero
  · rw [sm_def, h]; exact go_sadd (ih _ (pa_lt t0)) (ih _ (pb_lt t0))
  · rw [sm_def, h]; exact go_smul (ih _ (pa_lt t0)) (nf_cf _)
/-- **(5g)**, first part. -/
theorem sm_live (E t : 𝔐.N) : sm E t ≠ 0 ↔ lv t ≠ 0 := by
  refine strong1 (R := fun t => sm E t ≠ 0 ↔ lv t ≠ 0) (by odd [fn_lv.app1, fn_sm.app2]) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, h | h | h⟩
  · rw [sm_nil, lv_nil]
  · rw [sm_def, lv_def, h, h]; refine iff_of_true ?_ one_ne; split_ifs <;> exact tm_ne _ _ _
  · rw [sm_def, lv_def, h, h, sadd_ne, ih _ (pa_lt t0), ih _ (pb_lt t0)]; by_cases k : lv (pa t) = 0 <;> simp [k]
  · rw [sm_def, lv_def, h, h, smul_ne]; exact ih _ (pa_lt t0)
/-- **(5g)**, second part. -/
theorem sm_mono {E E' : 𝔐.N} (l : leng E = leng E') (h : ∀ i, i < leng E → cE (nth E i) (nth E' i) ≠ .gt) (t : 𝔐.N) : cC (sm E t) (sm E' t) ≠ .gt := by
  refine strong1 (R := fun t => cC (sm E t) (sm E' t) ≠ .gt) ((OFn.sig (by odd [ofn_cC.app2, fn_sm.app2]) .gt).not) (fun t ih => ?_) t
  rcases scr_cases t with rfl | ⟨t0, k | k | k⟩
  · rw [sm_nil, sm_nil, cC_refl]; simp
  · rw [sm_def E, sm_def E', k, k, ← l]
    split_ifs with j
    · have := h _ j
      rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), tl_tm, tl_tm, cC_refl, ST_eq, xp_tm, xp_tm, cN_refl, cA, op_tm, op_tm, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ]
      revert this; cases cE (nth E (tl t)) (nth E' (tl t)) <;> simp
    · rw [cC_refl]; simp
  · rw [sm_def E, sm_def E', k, k]; exact sadd_mono (go_sm _ _) (ih _ (pa_lt t0)) (ih _ (pb_lt t0))
  · rw [sm_def E, sm_def E', k, k]; exact smul_mono (go_sm _ _) (go_sm _ _) (nf_cf _) (nf_cf _) (ih _ (pa_lt t0)) (by rw [cN_refl]; simp)

/-! ### (6) Pure sums -/

/-- x is empty iff a = 0; if not, its first term is (none, e) with ω^e ≤ a. -/
def PB (x a : 𝔐.N) : Prop := (x = 0 ↔ a = 0) ∧ (x = 0 ∨ op x = 0 ∧ NF (xp x) ∧ cN (om (xp x) 0 0) a ≠ .gt)
theorem sig_pb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => PB (v 0) (v 1) := by
  have : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => cN (om (xp (v 0)) 0 0) (v 1) ≠ .gt := (OFn.sig (by odd [ofn_cN.app2, Fn.om, Fn.xp]) .gt).not
  exact Sig0.and (by rdd) (Sig0.or (by rdd) (Sig0.and (by rdd [Fn.op]) (Sig0.and (by rdd [sig_nf.ap1, Fn.xp]) this)))
theorem pb_iff {x : 𝔐.N} {a : NT 𝔐} (x0 : x ≠ 0) : PB x a.1 ↔ a ≠ 0 ∧ op x = 0 ∧ ∃ e : NT 𝔐, e.1 = xp x ∧ NT.pw e ≤ a := by
  constructor
  · rintro ⟨h, k⟩
    obtain ⟨o, ne, l⟩ := k.resolve_left x0
    exact ⟨NT.ne_iff.mp fun e => x0 (h.mpr e), o, ⟨_, ne⟩, rfl, l⟩
  · rintro ⟨h, o, e, he, l⟩
    exact ⟨iff_of_false x0 (NT.ne_iff.mpr h), .inr ⟨o, he ▸ e.2, by rw [← he]; exact l⟩⟩
theorem pb_nil : PB (0 : 𝔐.N) 0 := ⟨by simp, .inl rfl⟩
theorem pb_one : PB (tm 0 0 0) (om 0 0 0 : 𝔐.N) := (pb_iff (a := ⟨_, nf_one⟩) (tm_ne _ _ _)).mpr ⟨NT.ne_iff.mp (om_ne _ _ _), op_tm _ _ _, 0, (xp_tm _ _ _).symm, le_rfl⟩
theorem op_congr {x y : 𝔐.N} (h : hd x = hd y) : op x = op y ∧ xp x = xp y := by simp [op, xp, h]
theorem pb_sadd {x y a b : 𝔐.N} (ha : NF a) (hb : NF b) (h : PB x a) (k : PB y b) : PB (sadd x y) (ad a b) := by
  let A : NT 𝔐 := ⟨a, ha⟩; let B : NT 𝔐 := ⟨b, hb⟩
  change PB _ (A + B).1
  by_cases y0 : y = 0
  · have : B = 0 := NT.ext (k.1.mp y0)
    rw [y0, sadd_nil, this, _root_.add_zero]; exact h
  obtain ⟨b0, o, e, he, l⟩ := (pb_iff (a := B) y0).mp k
  have c0 : A + B ≠ 0 := NT.add_ne b0 A
  rw [sadd_cons y0]
  rcases son_head x y0 with ⟨s0, ⟨-, s⟩ | ⟨x0, -, s⟩⟩
  · rw [s]; exact (pb_iff y0).mpr ⟨c0, o, e, he, l.trans (NT.le_add_l A B)⟩
  · obtain ⟨-, o', e', he', l'⟩ := (pb_iff (a := A) x0).mp h
    obtain ⟨p, q⟩ := op_congr s
    exact (pb_iff s0).mpr ⟨c0, p.trans o', e', he'.trans q.symm, l'.trans (NT.le_add_r A B)⟩
theorem pb_smul {x a f : 𝔐.N} (ha : NF a) (hf : NF f) (h : PB x a) : PB (smul x f) (mp a f) := by
  let A : NT 𝔐 := ⟨a, ha⟩; let F : NT 𝔐 := ⟨f, hf⟩
  change PB _ (NT.mw A F).1
  by_cases x0 : x = 0
  · have : A = 0 := NT.ext (h.1.mp x0)
    rw [x0, smul_nil, this, NT.zero_mw]; exact pb_nil
  by_cases f0 : f = 0
  · have : F = 0 := NT.ext f0
    rw [f0, smul_zero', this, NT.mw_zero]; exact h
  obtain ⟨a0, o, e, he, l⟩ := (pb_iff (a := A) x0).mp h
  rw [smul_eq x0 f0]
  refine (pb_iff (tm_ne _ _ _)).mpr ⟨NT.pos_iff.mp (NT.mw_pos.mpr (NT.pos_iff.mpr a0)), by rw [op_tm, o], e + F, by rw [xp_tm, ← he]; rfl, ?_⟩
  rw [NT.pw_add]; exact NT.mw_mono l le_rfl
theorem pb_le {x y b : 𝔐.N} (hx : Go x) (x0 : x ≠ 0) (hb : NF b) (k : PB y b) : cC y (smul x b) ≠ .gt := by
  let B : NT 𝔐 := ⟨b, hb⟩
  by_cases y0 : y = 0
  · rw [y0]; exact cC_zero_le _
  obtain ⟨b0, o, e, he, l⟩ := (pb_iff (a := B) y0).mp k
  let E : NT 𝔐 := ⟨xp x, (hx.ne x0).1⟩
  have key : cN (xp y) (ad (xp x) b) = .lt := by rw [← he]; exact ((NT.lt_pw e).trans_le l).trans_le (NT.le_add_l E B)
  rw [smul_eq x0 (NT.ne_iff.mpr b0), cC_ne y0 (tm_ne _ _ _), ST_eq, xp_tm, key, cA, o, op_tm, if_pos rfl]
  by_cases q : op x = 0 <;> simp [q]

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.sadd_mono
#print axioms LogicUnity.CrossRepo.WeakBase.sm_mono
#print axioms LogicUnity.CrossRepo.WeakBase.pb_le
