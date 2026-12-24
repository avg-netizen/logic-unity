import LogicUnity.CrossRepo.RoadWeakBaseFnfMain

/-!
# WEAK BASE: slowing down a descent of notations below ε₀, in every model of RCA₀

A descending sequence G of notations with lengths at most h(i) = 2^(k^(i+1)) gives a descending sequence whose value at t has at most the length K + t.

* `fl p q`: the filler ω·(p+1) + (q+1). `sf r a`: the notation ω²·a + r, for r a filler. `lw_sf`: its length is at most 3·lw a + lw r. **`cN_sf`**: two such notations are compared first by a, then by r.
* `stp`: the step on the numbers (t, i, p, q): q falls by 1; at q = 0, p falls by 1 and q becomes as large as the length allows; at p = q = 0 the next i starts with p = h(i+1).
* `Inv`: the invariant. `inv_q`, `inv_p`, `inv_i`: each kind of step keeps it.
* **`slow`**: the slow descent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Fillers -/

section
variable {a b e f r k l p q p' q' : 𝔐.N}
theorem c00 : cN (0 : 𝔐.N) 0 = .eq := by rw [cN_def]; simp
theorem c0n (h : e ≠ 0) : cN 0 e = .lt := by rw [cN_def]; simp [h]
theorem cn0 (h : e ≠ 0) : cN e 0 = .gt := by rw [cN_def]; simp [h]
theorem cO_self (k : 𝔐.N) : cO k k = .eq := cO_eq.mpr rfl
theorem cO_s (k l : 𝔐.N) : cO (k + 1) (l + 1) = cO k l := by
  rcases lt_trichotomy k l with h | h | h
  · rw [cO_lt.mpr h, cO_lt]; exact add_lt_add_left h 1
  · rw [h, cO_self, cO_self]
  · rw [cO_gt.mpr h, cO_gt]; exact add_lt_add_left h 1

/-- **ω·(p+1) + (q+1).** -/
noncomputable def fl (p q : 𝔐.N) : 𝔐.N := om one' p (om 0 q 0)
theorem nf_one : NF (one' : 𝔐.N) := nf_om.mpr ⟨nf_zero, nf_zero, .inl rfl⟩
theorem nf_nat (q : 𝔐.N) : NF (om 0 q 0) := nf_om.mpr ⟨nf_zero, nf_zero, .inl rfl⟩
theorem nf_fl (p q : 𝔐.N) : NF (fl p q) := nf_om.mpr ⟨nf_one, nf_nat q, .inr (by rw [ex_om]; exact c0n (om_ne _ _ _))⟩
theorem lw_fl (p q : 𝔐.N) : lw (fl p q) = (1 + 1) * p + q + (1 + 1 + 1) := by
  rw [fl, lw_om nf_one (nf_nat q), lw_om nf_zero nf_zero, lw_one, lw_zero]; ring
theorem cN_fl (p q p' q' : 𝔐.N) : cN (fl p q) (fl p' q') = sel (cO p p') .lt (cO q q') .gt := by
  rw [fl, fl, cN_om, cN_om, one', cN_om, c00, cO_self]; simp only [sel_eq]
  cases cO p p' <;> cases cO q q' <;> simp

/-! ### 2 + e -/

open Classical in
/-- **2 + e**, for e in normal form. -/
noncomputable def sh (e : 𝔐.N) : 𝔐.N := if e = 0 then om 0 1 0 else if ex e = 0 then om 0 (co e + 1 + 1) 0 else e
open Classical in
theorem fn_sh : Fn fun v : Fin 1 → 𝔐.N => sh (v 0) := by unfold sh; rdd [Fn.om, Fn.ex, Fn.co]
theorem sh_zero : sh (0 : 𝔐.N) = om 0 1 0 := by classical exact if_pos rfl
theorem sh_nat (k : 𝔐.N) : sh (om 0 k 0) = om 0 (k + 1 + 1) 0 := by classical rw [sh, if_neg (om_ne _ _ _), ex_om, if_pos rfl, co_om]
theorem sh_inf (h : ex e ≠ 0) (h0 : e ≠ 0) : sh e = e := by classical rw [sh, if_neg h0, if_neg h]
/-- The three shapes: 0, finite, infinite. -/
theorem shape (h : NF e) : e = 0 ∨ (∃ k, e = om 0 k 0) ∨ (e ≠ 0 ∧ ex e ≠ 0 ∧ e = om (ex e) (co e) (re e)) := by
  rcases nf_iff.mp h with h | ⟨h, -, -, b⟩
  · exact .inl h
  by_cases z : ex e = 0
  · refine .inr (.inl ⟨co e, ?_⟩)
    rw [z] at h b
    have : re e = 0 := b.resolve_right fun b => by
      by_cases y : ex (re e) = 0
      · rw [y, c00] at b; cases b
      · rw [cn0 y] at b; cases b
    rwa [this] at h
  · exact .inr (.inr ⟨by rw [h]; exact om_ne _ _ _, z, h⟩)
theorem nf_sh (h : NF e) : NF (sh e) := by
  rcases shape h with rfl | ⟨k, rfl⟩ | ⟨h0, z, -⟩
  · rw [sh_zero]; exact nf_nat _
  · rw [sh_nat]; exact nf_nat _
  · rwa [sh_inf z h0]
theorem lw_sh (h : NF e) : lw (sh e) ≤ lw e + (1 + 1) := by
  rcases shape h with rfl | ⟨k, rfl⟩ | ⟨h0, z, -⟩
  · rw [sh_zero, lw_om nf_zero nf_zero, lw_zero]; exact le_of_eq (by ring)
  · rw [sh_nat, lw_om nf_zero nf_zero, lw_om nf_zero nf_zero, lw_zero]; exact le_of_eq (by ring)
  · rw [sh_inf z h0]; exact le_self_add
/-- **e ↦ 2 + e keeps the order.** -/
theorem cN_sh (h : NF e) (h' : NF f) : cN (sh e) (sh f) = cN e f := by
  have a1 (k : 𝔐.N) : cO 1 (k + 1 + 1) = .lt := cO_lt.mpr ((lt_succ_le _ _).mpr le_add_self)
  have a2 (k : 𝔐.N) : cO (k + 1 + 1) 1 = .gt := cO_gt.mpr ((lt_succ_le _ _).mpr le_add_self)
  rcases shape h with rfl | ⟨k, rfl⟩ | ⟨h0, z, eq⟩ <;> rcases shape h' with rfl | ⟨l, rfl⟩ | ⟨h0', z', eq'⟩
  · rw [c00, sh_zero, cN_om, c00, cO_self]; rfl
  · rw [sh_zero, sh_nat, cN_om, c00, a1, c0n (om_ne _ _ _)]; rfl
  · rw [sh_zero, sh_inf z' h0', c0n h0', eq', cN_om, c0n z']; rfl
  · rw [sh_zero, sh_nat, cN_om, c00, a2, cn0 (om_ne _ _ _)]; rfl
  · rw [sh_nat, sh_nat, cN_om, cN_om, cO_s, cO_s]
  · rw [sh_nat, sh_inf z' h0', eq', cN_om, cN_om, c0n z']; rfl
  · rw [sh_zero, sh_inf z h0, cn0 h0, eq, cN_om, cn0 z]; rfl
  · rw [sh_nat, sh_inf z h0, eq, cN_om, cN_om, cn0 z]; rfl
  · rw [sh_inf z h0, sh_inf z' h0']
theorem one_sh (h : NF e) : cN one' (sh e) = .lt := by
  rcases shape h with rfl | ⟨k, rfl⟩ | ⟨h0, z, eq⟩
  · rw [sh_zero, one', cN_om, c00, cO_lt.mpr Rcm.o_ps]; rfl
  · rw [sh_nat, one', cN_om, c00, cO_lt.mpr (lt_of_lt_of_le (lt_succ_self 0) (by rw [_root_.zero_add]; exact le_add_self))]; rfl
  · rw [sh_inf z h0, one', eq, cN_om, c0n z]; rfl

/-! ### ω²·a + r -/

open Classical in
theorem sf_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ r a, A r a = if a = 0 then r else om (sh (ex a)) (co a) (A r (re a)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun r a s => if a = 0 then r else om (sh (ex a)) (co a) (ent s (pair r (re a)))) (by rdd [Fn.om, Fn.ex, Fn.co, Fn.re, fn_sh.app1])
  refine ⟨F, hF, fun r a => ?_⟩
  obtain ⟨s, h, val⟩ := e r a
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (re_lt h) r)]
/-- **ω²·a + r**, for a in normal form and r below ω². -/
noncomputable def sf (r a : 𝔐.N) : 𝔐.N := sf_ex.choose r a
theorem fn_sf : Fn fun v : Fin 2 → 𝔐.N => sf (v 0) (v 1) := sf_ex.choose_spec.1
theorem sf_zero (r : 𝔐.N) : sf r 0 = r := by rw [sf, sf_ex.choose_spec.2, if_pos rfl]
theorem sf_ne (r : 𝔐.N) (h : a ≠ 0) : sf r a = om (sh (ex a)) (co a) (sf r (re a)) := by rw [sf, sf_ex.choose_spec.2, if_neg h]; rfl
theorem ex_sf (r : 𝔐.N) (h : a ≠ 0) : ex (sf r a) = sh (ex a) := by rw [sf_ne r h, ex_om]
theorem nf_sf (p q : 𝔐.N) (h : NF a) : NF (sf (fl p q) a) := by
  revert h
  refine strong1 (R := fun a => NF a → NF (sf (fl p q) a)) (by rdd [sig_nf.ap1, fn_sf.app2]) (fun a ih h => ?_) a
  rcases nf_iff.mp h with rfl | ⟨e, h1, h2, b⟩
  · rw [sf_zero]; exact nf_fl p q
  have a0 : a ≠ 0 := by rw [e]; exact om_ne _ _ _
  rw [sf_ne _ a0]
  refine nf_om.mpr ⟨nf_sh h1, ih _ (re_lt a0) h2, .inr ?_⟩
  by_cases r0 : re a = 0
  · rw [r0, sf_zero, fl, ex_om]; exact one_sh h1
  · rw [ex_sf _ r0, cN_sh ((nf_iff.mp h2).resolve_left r0).2.1 h1]; exact b.resolve_left r0
/-- **The length of ω²·a + r.** -/
theorem lw_sf (p q : 𝔐.N) (h : NF a) : lw (sf (fl p q) a) ≤ (1 + 1 + 1) * lw a + lw (fl p q) := by
  revert h
  refine strong1 (R := fun a => NF a → lw (sf (fl p q) a) ≤ (1 + 1 + 1) * lw a + lw (fl p q)) (by rdd [sig_nf.ap1, fn_sf.app2, fn_lw.app1]) (fun a ih h => ?_) a
  rcases nf_iff.mp h with rfl | ⟨e, h1, h2, b⟩
  · rw [sf_zero]; exact le_add_self
  have a0 : a ≠ 0 := by rw [e]; exact om_ne _ _ _
  have la : lw a = (co a + 1) * (1 + lw (ex a)) + lw (re a) := by conv_lhs => rw [e]
                                                                  exact lw_om h1 h2 _
  rw [sf_ne _ a0, lw_om (nf_sh h1) (nf_sf p q h2), la]
  have i := ih _ (re_lt a0) h2
  have j : 1 + lw (sh (ex a)) ≤ (1 + 1 + 1) * (1 + lw (ex a)) :=
    (add_le_add_right (lw_sh h1) 1).trans ((le_iff _ _).mpr ⟨(1 + 1) * lw (ex a), by ring⟩)
  exact (add_le_add (mul_le _ _ _ _ le_rfl j) i).trans (le_of_eq (by ring))
/-- **The comparison: first a, then the filler.** -/
theorem cN_sf (p q p' q' : 𝔐.N) (h : NF a) (h' : NF b) : cN (sf (fl p q) a) (sf (fl p' q') b) = sel (cN a b) .lt (cN (fl p q) (fl p' q')) .gt := by
  revert h h'
  refine ind_sum2 (R := fun a b => NF a → NF b → cN (sf (fl p q) a) (sf (fl p' q') b) = sel (cN a b) .lt (cN (fl p q) (fl p' q')) .gt) ?_ (fun a b ih h h' => ?_) a b
  · generalize cN (fl p q) (fl p' q') = o
    have s : OFn fun v : Fin 2 → 𝔐.N => cN (sf (fl p q) (v 0)) (sf (fl p' q') (v 1)) := ofn_cN.app2 (fn_sf.app2 (.const _) (.var 0)) (fn_sf.app2 (.const _) (.var 1))
    have key : ∀ x y : Ordering, (x = sel y .lt o .gt) ↔ (y = .lt ∧ x = .lt) ∨ (y = .eq ∧ x = o) ∨ (y = .gt ∧ x = .gt) := by intro x y; cases y <;> simp
    simp only [key]
    refine (sig_nf.ap1 (.var 0)).imp ((sig_nf.ap1 (.var 1)).imp ?_)
    exact ((ofn_cN.sig .lt).and (s.sig .lt)).or (((ofn_cN.sig .eq).and (s.sig o)).or ((ofn_cN.sig .gt).and (s.sig .gt)))
  have low (p q : 𝔐.N) {b : 𝔐.N} (r : 𝔐.N) (b0 : b ≠ 0) (h : NF b) : cN (fl p q) (sf r b) = .lt := by
    rw [sf_ne _ b0, fl, cN_om, one_sh ((nf_iff.mp h).resolve_left b0).2.1]; rfl
  by_cases a0 : a = 0 <;> by_cases b0 : b = 0
  · rw [a0, b0, sf_zero, sf_zero, c00]; rfl
  · rw [a0, sf_zero, c0n b0, low p q _ b0 h']; rfl
  · rw [b0, sf_zero, cn0 a0, cN_swap, low p' q' _ a0 h]; rfl
  · obtain ⟨e, h1, h2, -⟩ := (nf_iff.mp h).resolve_left a0
    obtain ⟨e', k1, k2, -⟩ := (nf_iff.mp h').resolve_left b0
    have i := ih _ _ (add_lt_add (re_lt a0) (re_lt b0)) h2 k2
    have c : cN a b = sel (cN (ex a) (ex b)) .lt (sel (cO (co a) (co b)) .lt (cN (re a) (re b)) .gt) .gt :=
      (congrArg₂ cN e e').trans (cN_om _ _ _ _ _ _)
    rw [sf_ne _ a0, sf_ne _ b0, cN_om, cN_sh h1 k1, i, c]
    cases cN (ex a) (ex b) <;> cases cO (co a) (co b) <;> cases cN (re a) (re b) <;> simp
end

/-! ### The numbers -/

section
variable {k K t i p q x y : 𝔐.N}
/-- h(i) = 2^(k^(i+1)). -/
noncomputable def hh (k i : 𝔐.N) : 𝔐.N := pw (1 + 1) (pw k (i + 1))
theorem fn_hh : Fn fun v : Fin 2 → 𝔐.N => hh (v 0) (v 1) := by unfold hh; rdd [fn_pw.app2]
/-- y² ≤ 2^y for y ≥ 4. -/
theorem sq_le (z : 𝔐.N) : (z + (1 + 1 + 1 + 1)) * (z + (1 + 1 + 1 + 1)) ≤ pw (1 + 1) (z + (1 + 1 + 1 + 1)) := by
  refine strong1 (R := fun z => (z + (1 + 1 + 1 + 1)) * (z + (1 + 1 + 1 + 1)) ≤ pw (1 + 1) (z + (1 + 1 + 1 + 1))) (by rdd [fn_pw.app2]) (fun z ih => ?_) z
  rcases zero_or_succ z with rfl | ⟨z, rfl⟩
  · rw [_root_.zero_add, pw_succ, pw_succ, pw_succ, pw_one]; exact le_of_eq (by ring)
  · rw [show z + 1 + (1 + 1 + 1 + 1) = z + (1 + 1 + 1 + 1) + 1 by ring, pw_succ]
    refine ((le_iff _ _).mpr ⟨z * z + (1 + 1 + 1 + 1 + 1 + 1) * z + (1 + 1 + 1 + 1 + 1 + 1 + 1), ?_⟩ : _ ≤ (z + (1 + 1 + 1 + 1)) * (z + (1 + 1 + 1 + 1)) * (1 + 1)).trans (mul_le _ _ _ _ (ih z (lt_succ_self z)) le_rfl)
    ring
/-- **h(i+1) ≤ 2^h(i)**, and h(i) ≥ 6, for k ≥ 6. -/
theorem hh_le (hk : 1 + 1 + 1 + 1 + 1 + 1 ≤ k) (i : 𝔐.N) : hh k (i + 1) ≤ pw (1 + 1) (hh k i) ∧ 1 + 1 + 1 + 1 + 1 + 1 ≤ hh k i := by
  have two : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
  have k1 : 1 ≤ k := (le_iff _ _).mpr ⟨1 + 1 + 1 + 1 + 1, by ring⟩ |>.trans hk
  have ky : k ≤ pw k (i + 1) := (pw_one k).symm.le.trans (pw_le k1 le_add_self)
  have y4 : ∃ z, pw k (i + 1) = z + (1 + 1 + 1 + 1) := by
    obtain ⟨z, e⟩ := (le_iff _ _).mp (hk.trans ky)
    exact ⟨z + 1 + 1, by rw [e]; ring⟩
  refine ⟨?_, (hk.trans ky).trans (le_self_add.trans (lt_pw le_rfl _))⟩
  unfold hh
  refine pw_le two ?_
  rw [pw_succ]
  refine (mul_le _ _ _ _ le_rfl ky).trans ?_
  obtain ⟨z, e⟩ := y4
  rw [e]; exact sq_le z

/-- **The invariant** of the numbers t, i, p, q: the notation fits into the length K + t, and what is left of the block i is long enough for the block i + 1. -/
def Inv (k K t i p q : 𝔐.N) : Prop :=
  (1 + 1 + 1) * hh k i + (1 + 1) * p + q ≤ K + t ∧
  (1 + 1 + 1 + 1 + 1 + 1) * hh k (i + 1) + (1 + 1 + 1 + 1 + 1 + 1) + pw (1 + 1) p * ((1 + 1 + 1) * hh k i + (1 + 1) * p) ≤ pw (1 + 1) p * (K + t + q + (1 + 1 + 1 + 1 + 1 + 1))
/-- A block can start as soon as 6·h(i) ≤ K + t. -/
theorem inv_start (hk : 1 + 1 + 1 + 1 + 1 + 1 ≤ k) (h : (1 + 1 + 1 + 1 + 1 + 1) * hh k i ≤ K + t) : Inv k K t i (hh k i) 0 := by
  obtain ⟨a, b⟩ := hh_le hk i
  obtain ⟨d, hd⟩ := (le_iff _ _).mp h
  constructor
  · rw [hd]; exact (le_iff _ _).mpr ⟨hh k i + d, by ring⟩
  · rw [hd]
    have one : (1 + 1 + 1 + 1 + 1 + 1 : 𝔐.N) ≤ pw (1 + 1) (hh k i) * hh k i := b.trans ((one_mul _).symm.le.trans (mul_le _ _ _ _ (one_le_pw le_self_add _) le_rfl))
    refine (add_le_add_left (add_le_add (mul_le _ _ _ _ le_rfl a) one) _).trans ((le_iff _ _).mpr ⟨pw (1 + 1) (hh k i) * d, by ring⟩)
/-- q falls. -/
theorem inv_q (h : Inv k K t i p (q + 1)) : Inv k K (t + 1) i p q := by
  obtain ⟨a, b⟩ := h
  exact ⟨le_self_add.trans (((add_assoc _ _ _).le.trans a).trans (add_assoc K t 1 ▸ le_self_add)), b.trans (le_of_eq (by ring))⟩
/-- p falls, and q uses all the room. -/
theorem inv_p (h : Inv k K t i (p + 1) 0) (e : (1 + 1 + 1) * hh k i + (1 + 1) * p + q = K + (t + 1)) : Inv k K (t + 1) i p q := by
  obtain ⟨-, b⟩ := h
  refine ⟨e.le, ?_⟩
  rw [pw_succ, _root_.add_zero, show K + t + (1 + 1 + 1 + 1 + 1 + 1) = K + (t + 1) + (1 + 1 + 1 + 1 + 1) by ring, ← e] at b
  rw [← e]
  have c : (1 + 1 + 1 + 1 + 1 + 1) * hh k (i + 1) + (1 + 1 + 1 + 1 + 1 + 1) + pw (1 + 1) p * (1 + 1) * ((1 + 1 + 1) * hh k i + (1 + 1) * (p + 1)) ≤ pw (1 + 1) p * ((1 + 1) * q + (1 + 1 + 1 + 1 + 1 + 1)) + pw (1 + 1) p * (1 + 1) * ((1 + 1 + 1) * hh k i + (1 + 1) * (p + 1)) :=
    b.trans (le_of_eq (by ring))
  exact (add_le_add_left (le_of_add_le_add_right c) _).trans (le_of_eq (by ring))
/-- The next block. -/
theorem inv_i (hk : 1 + 1 + 1 + 1 + 1 + 1 ≤ k) (h : Inv k K t i 0 0) : Inv k K (t + 1) (i + 1) (hh k (i + 1)) 0 := by
  refine inv_start hk ?_
  obtain ⟨-, b⟩ := h
  rw [pw_zero, one_mul, one_mul] at b
  have c : (1 + 1 + 1 + 1 + 1 + 1) * hh k (i + 1) + (1 + 1 + 1 + 1 + 1 + 1) ≤ K + t + (1 + 1 + 1 + 1 + 1 + 1) := (le_self_add.trans b).trans (le_of_eq (by ring))
  exact (le_of_add_le_add_right c).trans (by rw [← add_assoc]; exact le_self_add)
/-- h grows with k. -/
theorem hh_mono (h : k ≤ x) (i : 𝔐.N) : hh k i ≤ hh x i := pw_le le_self_add (pw_base h _)
end

/-! ### The slow descent -/

section
variable {G : 𝔐.N → 𝔐.N} {k K : 𝔐.N}
/-- The parts of the state x = (t, i, p, q). -/
noncomputable def sT (x : 𝔐.N) : 𝔐.N := fst x
noncomputable def sI (x : 𝔐.N) : 𝔐.N := fst (snd x)
noncomputable def sP (x : 𝔐.N) : 𝔐.N := fst (snd (snd x))
noncomputable def sQ (x : 𝔐.N) : 𝔐.N := snd (snd (snd x))
noncomputable def st (t i p q : 𝔐.N) : 𝔐.N := pair t (pair i (pair p q))
section
variable (t i p q : 𝔐.N)
@[simp] theorem sT_st : sT (st t i p q) = t := by simp [sT, st]
@[simp] theorem sI_st : sI (st t i p q) = i := by simp [sI, st]
@[simp] theorem sP_st : sP (st t i p q) = p := by simp [sP, st]
@[simp] theorem sQ_st : sQ (st t i p q) = q := by simp [sQ, st]
end
open Classical in
/-- **One step.** -/
noncomputable def stp (k K x : 𝔐.N) : 𝔐.N :=
  if sQ x = 0 then
    if sP x = 0 then st (sT x + 1) (sI x + 1) (hh k (sI x + 1)) 0
    else st (sT x + 1) (sI x) (pd (sP x)) (mns (K + (sT x + 1)) ((1 + 1 + 1) * hh k (sI x) + (1 + 1) * pd (sP x)))
  else st (sT x + 1) (sI x) (sP x) (pd (sQ x))
theorem fn_stp (k K : 𝔐.N) : Fn fun v : Fin 1 → 𝔐.N => stp k K (v 0) := by
  unfold stp st sT sI sP sQ; rdd [fn_mns.app2, fn_hh.app2, fn_pd.app1]
/-- **A slow descent from a descent with lengths at most 2^(k^(i+1)).** -/
theorem slow (hG : Fn fun v : Fin 1 → 𝔐.N => G (v 0)) (nf : ∀ i, NF (G i)) (de : ∀ i, nLt (G (i + 1)) (G i)) (sm : ∀ i, lw (G i) ≤ hh k i) :
    ∃ K : 𝔐.N, ∃ B : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => B (v 0)) ∧ (∀ t, NF (B t)) ∧ (∀ t, nLt (B (t + 1)) (B t)) ∧ ∀ t, lw (B t) ≤ K + t := by
  -- room for k ≥ 6
  obtain ⟨k, hk, sm⟩ : ∃ k : 𝔐.N, 1 + 1 + 1 + 1 + 1 + 1 ≤ k ∧ ∀ i, lw (G i) ≤ hh k i :=
    ⟨k + (1 + 1 + 1 + 1 + 1 + 1), le_add_self, fun i => (sm i).trans (hh_mono le_self_add i)⟩
  let K : 𝔐.N := (1 + 1 + 1 + 1 + 1 + 1) * hh k 0
  obtain ⟨S, hS, S0, Ss⟩ := iter_ex (𝔐 := 𝔐) (G := stp k K) (fn_stp k K) (st 0 0 (hh k 0) 0)
  let g (x : 𝔐.N) : 𝔐.N := sf (fl (sP x) (sQ x)) (G (sI x))
  have o : cN (0 : 𝔐.N) 0 = .eq := c00
  have cs (e : 𝔐.N) : cN e e = .eq := NT.cN_self e
  -- the step keeps the invariant and lowers the notation
  have key (x : 𝔐.N) (h : Inv k K (sT x) (sI x) (sP x) (sQ x)) : (sT (stp k K x) = sT x + 1 ∧ Inv k K (sT (stp k K x)) (sI (stp k K x)) (sP (stp k K x)) (sQ (stp k K x))) ∧ nLt (g (stp k K x)) (g x) := by
    classical
    rcases zero_or_succ (sQ x) with q0 | ⟨q, hq⟩
    · rcases zero_or_succ (sP x) with p0 | ⟨p, hp⟩
      · have e : stp k K x = st (sT x + 1) (sI x + 1) (hh k (sI x + 1)) 0 := by rw [stp, if_pos q0, if_pos p0]
        rw [p0, q0] at h
        rw [e]; simp only [g, sT_st, sI_st, sP_st, sQ_st]
        refine ⟨⟨trivial, inv_i hk h⟩, ?_⟩
        unfold nLt; rw [cN_sf _ _ _ _ (nf _) (nf _), show cN _ _ = _ from de (sI x)]; rfl
      · have e : stp k K x = st (sT x + 1) (sI x) p (mns (K + (sT x + 1)) ((1 + 1 + 1) * hh k (sI x) + (1 + 1) * p)) := by
          rw [stp, if_pos q0, if_neg (by rw [hp]; exact succ_ne_zero _), hp, pd_succ]
        rw [hp, q0] at h
        rw [e]; simp only [g, sT_st, sI_st, sP_st, sQ_st]
        have l : (1 + 1 + 1) * hh k (sI x) + (1 + 1) * p ≤ K + (sT x + 1) := by
          refine (((le_iff _ _).mpr ⟨1 + 1, by ring⟩ : _ ≤ (1 + 1 + 1) * hh k (sI x) + (1 + 1) * (p + 1) + 0).trans h.1).trans ?_
          rw [← add_assoc]; exact le_self_add
        refine ⟨⟨trivial, inv_p h (mns_add l)⟩, ?_⟩
        unfold nLt; rw [cN_sf _ _ _ _ (nf _) (nf _), cs, cN_fl, hp, cO_lt.mpr (lt_succ_self p)]; rfl
    · have e : stp k K x = st (sT x + 1) (sI x) (sP x) q := by rw [stp, if_neg (by rw [hq]; exact succ_ne_zero _), hq, pd_succ]
      rw [hq] at h
      rw [e]; simp only [g, sT_st, sI_st, sP_st, sQ_st]
      refine ⟨⟨trivial, inv_q h⟩, ?_⟩
      unfold nLt; rw [cN_sf _ _ _ _ (nf _) (nf _), cs, cN_fl, hq, cO_self, cO_lt.mpr (lt_succ_self q)]; rfl
  have inv : ∀ t, sT (S t) = t ∧ Inv k K (sT (S t)) (sI (S t)) (sP (S t)) (sQ (S t)) := by
    refine strong1 (R := fun t => sT (S t) = t ∧ Inv k K (sT (S t)) (sI (S t)) (sP (S t)) (sQ (S t))) (by unfold Inv sT sI sP sQ; rdd [fn_hh.app2, fn_pw.app2, hS.app1]) fun t ih => ?_
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · rw [S0]; simp only [sT_st, sI_st, sP_st, sQ_st]
      exact ⟨trivial, inv_start hk le_self_add⟩
    · obtain ⟨a, b⟩ := ih t (lt_succ_self t)
      have := (key _ b).1
      rw [Ss]; exact ⟨this.1.trans (by rw [a]), this.2⟩
  refine ⟨K + (1 + 1 + 1), fun t => g (S t), ?_, fun t => nf_sf _ _ (nf _), fun t => ?_, fun t => ?_⟩
  · simp only [g, fl, sI, sP, sQ]; rdd [fn_sf.app2, Fn.om, hG.app1, hS.app1]
  · beta_reduce; rw [Ss]; exact (key _ (inv t).2).2
  · obtain ⟨a, b, -⟩ := inv t
    rw [a] at b
    refine (lw_sf _ _ (nf _)).trans ?_
    rw [lw_fl]
    refine (add_le_add_left (mul_le _ _ _ _ le_rfl (sm (sI (S t)))) _).trans ?_
    calc _ = (1 + 1 + 1) * hh k (sI (S t)) + (1 + 1) * sP (S t) + sQ (S t) + (1 + 1 + 1) := by ring
      _ ≤ K + t + (1 + 1 + 1) := add_le_add_left b _
      _ = _ := by ring
end
end LogicUnity.CrossRepo.WeakBase.Fnl
