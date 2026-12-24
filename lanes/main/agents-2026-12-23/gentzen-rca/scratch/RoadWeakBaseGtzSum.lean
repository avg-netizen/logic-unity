import LogicUnity.CrossRepo.RoadWeakBaseLoeMap

/-!
# WEAK BASE, the system PAT: the natural sum of the notations below ε₀, in every model of RCA₀

`ns a b`: the natural (Hessenberg) sum on codes, a function of the model: the terms of both, merged by their exponents. `nadd`: the same on the type `NT 𝔐` of the notations in normal form.
* `nadd_comm`; **`nadd_lt_left`**, `nadd_lt_right`: strictly monotone on both sides; `le_nadd_left`, `le_nadd_right`; `nadd_pos`.
* **`nadd_lt_pw`**: sums of notations below ω^c are below ω^c. `pw_lt`: a < b gives ω^a < ω^b.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical in
theorem ns_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ a b, A a b = if a = 0 then b else if b = 0 then a else
    sel (cN (ex a) (ex b)) (om (ex b) (co b) (A a (re b))) (om (ex a) (co a + co b + 1) (A (re a) (re b))) (om (ex a) (co a) (A (re a) b)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a b s => if a = 0 then b else if b = 0 then a else
    sel (cN (ex a) (ex b)) (om (ex b) (co b) (ent s (pair a (re b)))) (om (ex a) (co a + co b + 1) (ent s (pair (re a) (re b)))) (om (ex a) (co a) (ent s (pair (re a) b)))) (by odd [Fn.sel, Fn.om, Fn.ex, Fn.co, Fn.re, ofn_cN.app2])
  refine ⟨F, hF, fun a b => ?_⟩
  obtain ⟨s, h, val⟩ := e a b
  rw [h]; split_ifs with h1 h2
  · rfl
  · rfl
  · rw [val _ _ (add_lt_add_right (re_lt h2) a), val _ _ (add_lt_add (re_lt h1) (re_lt h2)), val _ _ (add_lt_add_left (re_lt h1) b)]
/-- **The natural sum**, on all numbers. -/
noncomputable def ns (a b : 𝔐.N) : 𝔐.N := ns_ex.choose a b
theorem fn_ns : Fn fun v : Fin 2 → 𝔐.N => ns (v 0) (v 1) := ns_ex.choose_spec.1
theorem ns_zl (b : 𝔐.N) : ns 0 b = b := by rw [ns, ns_ex.choose_spec.2, if_pos rfl]
theorem ns_zr (a : 𝔐.N) : ns a 0 = a := by
  by_cases h : a = 0
  · rw [h, ns_zl]
  · rw [ns, ns_ex.choose_spec.2, if_neg h, if_pos rfl]
theorem ns_om (e n r f l s : 𝔐.N) : ns (om e n r) (om f l s) = sel (cN e f) (om f l (ns (om e n r) s)) (om e (n + l + 1) (ns r s)) (om e n (ns r (om f l s))) := by
  rw [ns, ns_ex.choose_spec.2, if_neg (om_ne _ _ _), if_neg (om_ne _ _ _)]; simp only [ex_om, co_om, re_om]; rfl
theorem ns_below {e a b : 𝔐.N} (h : Below e a) (k : Below e b) : Below e (ns a b) := by
  by_cases a0 : a = 0
  · rwa [a0, ns_zl]
  by_cases b0 : b = 0
  · rwa [b0, ns_zr]
  rw [ns, ns_ex.choose_spec.2, if_neg a0, if_neg b0]
  right
  cases cN (ex a) (ex b) <;> simp only [sel_lt, sel_eq, sel_gt, ex_om]
  exacts [k.resolve_left b0, h.resolve_left a0, h.resolve_left a0]
theorem nf_ns {a b : 𝔐.N} (h : NF a) (k : NF b) : NF (ns a b) := by
  revert h k
  refine ind_sum2 (R := fun a b => NF a → NF b → NF (ns a b)) (by odd [sig_nf.ap1, fn_ns.app2]) (fun a b ih h k => ?_) a b
  rcases nf_iff.mp h with rfl | ⟨p, h1, h2, h3⟩
  · rwa [ns_zl]
  rcases nf_iff.mp k with rfl | ⟨q, k1, k2, k3⟩
  · rwa [ns_zr]
  have a0 : a ≠ 0 := by rw [p]; exact om_ne _ _ _
  have b0 : b ≠ 0 := by rw [q]; exact om_ne _ _ _
  have i1 := ih _ _ (add_lt_add_right (re_lt b0) a) h k2
  have i2 := ih _ _ (add_lt_add (re_lt a0) (re_lt b0)) h2 k2
  have i3 := ih _ _ (add_lt_add_left (re_lt a0) b) h2 k
  rw [p, q, ns_om, ← p, ← q]
  rcases c : cN (ex a) (ex b) with _ | _ | _ <;> simp only [sel_lt, sel_eq, sel_gt]
  · exact nf_om.mpr ⟨k1, i1, ns_below (.inr c) k3⟩
  · have e := eq_of_cN h1 k1 c
    exact nf_om.mpr ⟨h1, i2, ns_below h3 (e ▸ k3)⟩
  · exact nf_om.mpr ⟨h1, i3, ns_below h3 (.inr (by rw [cN_swap, c]; rfl))⟩

namespace NT
variable {a b c d e f : NT 𝔐} {k l : 𝔐.N}
/-- **The natural sum of two notations.** -/
noncomputable def nadd (a b : NT 𝔐) : NT 𝔐 := ⟨ns a.1 b.1, nf_ns a.2 b.2⟩
theorem zero_nadd (b : NT 𝔐) : nadd 0 b = b := ext (ns_zl _)
theorem nadd_zero (a : NT 𝔐) : nadd a 0 = a := ext (ns_zr _)
theorem cN_self (e : 𝔐.N) : cN e e = .eq := by have := cN_swap e e; revert this; cases cN e e <;> simp
theorem below_of_lt {t} (h : e < f) : Below f.1 (oadd e k a t).1 := below_iff.mpr h
theorem nadd_lt {t s} (h : e < f) : nadd (oadd e k a t) (oadd f l b s) = oadd f l (nadd (oadd e k a t) b) (ns_below (below_of_lt h) s) :=
  ext ((ns_om _ _ _ _ _ _).trans (by rw [show cN e.1 f.1 = .lt from h]; rfl))
theorem nadd_eq {t s} : nadd (oadd e k a t) (oadd e l b s) = oadd e (k + l + 1) (nadd a b) (ns_below t s) :=
  ext ((ns_om _ _ _ _ _ _).trans (by rw [cN_self]; rfl))
theorem nadd_gt {t s} (h : f < e) : nadd (oadd e k a t) (oadd f l b s) = oadd e k (nadd a (oadd f l b s)) (ns_below t (below_of_lt h)) :=
  ext ((ns_om _ _ _ _ _ _).trans (by rw [cN_swap, show cN f.1 e.1 = .lt from h]; rfl))
theorem re_lt' (e : NT 𝔐) (k : 𝔐.N) (a : NT 𝔐) (t) : a.1 < (oadd e k a t).1 := by have := re_lt (om_ne e.1 k a.1); rwa [re_om] at this
theorem oadd_eq {t s} (h : e = f) (h' : k = l) (h'' : a = b) : oadd e k a t = oadd f l b s := by subst h h' h''; rfl

/-- Induction on two and on three notations. -/
theorem ind2 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (s : ∀ a b : NT 𝔐, (∀ a' b' : NT 𝔐, a'.1 + b'.1 < a.1 + b.1 → R a'.1 b'.1) → R a.1 b.1) (a b : NT 𝔐) : R a.1 b.1 :=
  ind_sum2 (R := fun x y => NF x → NF y → R x y) (by rdd [sig_nf.ap1, h.ap2]) (fun x y ih p q => s ⟨x, p⟩ ⟨y, q⟩ fun a' b' l => ih _ _ l a'.2 b'.2) a.1 b.1 a.2 b.2
theorem ind3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2))
    (s : ∀ a b c : NT 𝔐, (∀ a' b' c' : NT 𝔐, a'.1 + b'.1 + c'.1 < a.1 + b.1 + c.1 → R a'.1 b'.1 c'.1) → R a.1 b.1 c.1) (a b c : NT 𝔐) : R a.1 b.1 c.1 :=
  ind_sum3 (R := fun x y z => NF x → NF y → NF z → R x y z) (by rdd [sig_nf.ap1, h.ap3]) (fun x y z ih p q r => s ⟨x, p⟩ ⟨y, q⟩ ⟨z, r⟩ fun a' b' c' l => ih _ _ _ l a'.2 b'.2 c'.2) a.1 b.1 c.1 a.2 b.2 c.2

theorem nadd_comm (a b : NT 𝔐) : nadd a b = nadd b a := by
  refine ext (ind2 (R := fun x y => ns x y = ns y x) (by rdd [fn_ns.app2]) (fun a b ih => ?_) a b)
  have ih (a' b' : NT 𝔐) (h : a'.1 + b'.1 < a.1 + b.1) : nadd a' b' = nadd b' a' := ext (ih a' b' h)
  refine congrArg Subtype.val (show nadd a b = nadd b a from ?_)
  induction a using cases' with
  | z => rw [zero_nadd, nadd_zero]
  | s e k a t =>
    induction b using cases' with
    | z => rw [zero_nadd, nadd_zero]
    | s f l b s =>
      rcases lt_trichotomy e f with h | rfl | h
      · rw [nadd_lt h, nadd_gt h]; exact oadd_eq rfl rfl (ih _ _ (add_lt_add_right (re_lt' _ _ _ _) _))
      · rw [nadd_eq, nadd_eq]; exact oadd_eq rfl (by rw [add_comm k l]) (ih _ _ (add_lt_add (re_lt' _ _ _ _) (re_lt' _ _ _ _)))
      · rw [nadd_gt h, nadd_lt h]; exact oadd_eq rfl rfl (ih _ _ (add_lt_add_left (re_lt' _ _ _ _) _))
theorem lt_nadd_pos (a b : NT 𝔐) : 0 < a → b < nadd a b := by
  refine ind2 (R := fun x y => cN 0 x = .lt → cN y (ns x y) = .lt) (by odd [OFn.sig, ofn_cN.app2, fn_ns.app2]) (fun a b ih h => ?_) a b
  have ih (a' b' : NT 𝔐) (h : a'.1 + b'.1 < a.1 + b.1) : 0 < a' → b' < nadd a' b' := ih a' b' h
  change b < nadd a b
  have h : 0 < a := h
  induction a using cases' with
  | z => exact absurd h (lt_irrefl _)
  | s e k a t =>
    induction b using cases' with
    | z => rw [nadd_zero]; exact zero_lt
    | s f l b s =>
      rcases lt_trichotomy e f with u | rfl | u
      · rw [nadd_lt u, lt_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, ih _ _ (add_lt_add_right (re_lt' _ _ _ _) _) h⟩⟩
      · rw [nadd_eq, lt_oadd]; exact .inr ⟨rfl, .inl (lt_num' _ _)⟩
      · rw [nadd_gt u, lt_oadd]; exact .inl u
/-- **The natural sum is strictly monotone on the left.** -/
theorem nadd_lt_left (h : a < c) (b : NT 𝔐) : nadd a b < nadd c b := by
  revert h
  refine ind3 (R := fun x z y => cN x z = .lt → cN (ns x y) (ns z y) = .lt) (by odd [OFn.sig, ofn_cN.app2, fn_ns.app2]) (fun a c b ih h => ?_) a c b
  have ih (a' c' b' : NT 𝔐) (h : a'.1 + c'.1 + b'.1 < a.1 + c.1 + b.1) : a' < c' → nadd a' b' < nadd c' b' := ih a' c' b' h
  change nadd a b < nadd c b
  have h : a < c := h
  induction a using cases' with
  | z => rw [zero_nadd]; exact lt_nadd_pos _ _ h
  | s e k a t =>
    induction c using cases' with
    | z => exact absurd h (not_lt.mpr (zero_le' _))
    | s e' k' a' t' =>
      induction b using cases' with
      | z => rwa [nadd_zero, nadd_zero]
      | s f l b s =>
        have h' := lt_oadd.mp h
        rcases lt_trichotomy e f with u | rfl | u
        · rw [nadd_lt u]
          rcases lt_trichotomy e' f with v | rfl | v
          · rw [nadd_lt v, lt_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, ih _ _ _ (add_lt_add_right (re_lt' _ _ _ _) _) h⟩⟩
          · rw [nadd_eq, lt_oadd]; exact .inr ⟨rfl, .inl (lt_num' _ _)⟩
          · rw [nadd_gt v, lt_oadd]; exact .inl v
        · rcases h' with v | ⟨rfl, v⟩
          · rw [nadd_eq, nadd_gt v, lt_oadd]; exact .inl v
          · rw [nadd_eq, nadd_eq, lt_oadd]
            refine .inr ⟨rfl, v.imp (fun v => add_lt_add_left (add_lt_add_left v l) 1) fun v => ⟨by rw [v.1], ih _ _ _ (add_lt_add (add_lt_add (re_lt' _ _ _ _) (re_lt' _ _ _ _)) (re_lt' _ _ _ _)) v.2⟩⟩
        · rcases h' with v | ⟨rfl, v⟩
          · rw [nadd_gt u, nadd_gt (u.trans v), lt_oadd]; exact .inl v
          · rw [nadd_gt u, nadd_gt u, lt_oadd]
            exact .inr ⟨rfl, v.imp id fun v => ⟨v.1, ih _ _ _ (add_lt_add_left (add_lt_add (re_lt' _ _ _ _) (re_lt' _ _ _ _)) _) v.2⟩⟩
theorem nadd_lt_right (h : a < c) (b : NT 𝔐) : nadd b a < nadd b c := by rw [nadd_comm b a, nadd_comm b c]; exact nadd_lt_left h b
theorem le_nadd_right (a b : NT 𝔐) : b ≤ nadd a b := by
  rcases (zero_le' a).lt_or_eq with h | h
  · exact (lt_nadd_pos a b h).le
  · rw [← h, zero_nadd]
theorem le_nadd_left (a b : NT 𝔐) : a ≤ nadd a b := by rw [nadd_comm]; exact le_nadd_right b a
theorem nadd_pos (h : 0 < a) (b : NT 𝔐) : 0 < nadd a b := h.trans_le (le_nadd_left a b)

/-! ### Powers of ω -/

theorem below_pw {x : NT 𝔐} : Below e.1 x.1 ↔ x < pw e := by
  induction x using cases' with
  | z => exact iff_of_true (.inl rfl) zero_lt
  | s f k a t =>
    rw [below_iff, pw, lt_oadd]
    refine ⟨.inl, fun h => h.elim id fun ⟨_, h⟩ => h.elim (fun h => absurd h (not_lt_zero _)) fun h => absurd h.2 (not_lt.mpr (zero_le' _))⟩
/-- **The notations below ω^c are closed under the natural sum.** -/
theorem nadd_lt_pw (h : a < pw c) (k : b < pw c) : nadd a b < pw c := below_pw.mp (ns_below (below_pw.mpr h) (below_pw.mpr k))
theorem pw_lt (h : a < b) : pw a < pw b := lt_oadd.mpr (.inl h)
end NT
end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.NT.nadd_lt_left
#print axioms LogicUnity.CrossRepo.WeakBase.NT.nadd_lt_pw
