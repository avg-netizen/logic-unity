import LogicUnity.CrossRepo.RoadWeakBaseCovOrdNot

/-!
# Over the system M in place of the canonical codes. WEAK BASE, transfinite induction below K, part 3: the natural sum and ω^x for the notations of N, in every model of RCA₀

Made from `RoadWeakBaseSepSum` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portm.py); N, N₀ stand here for N(M), N₀(M).

N is the order of `RoadWeakBaseNextEpsNot`: nested Cantor normal forms over the canonical codes and one point K above them.
* `mk x r`: ω^x + r, where ω^ε + 0 is ε itself for an atom ε. `ow x` = `mk x 0`: the power ω^x.
* `ns a b`: the natural sum on codes, the terms of both merged by their exponents. `NW 𝔐`: the type of the notations in normal form, a linear order; `nadd`, `pw` on this type.
* `nadd_comm`; **`nadd_lt_left`**, `nadd_lt_right`: strictly monotone on both sides. **`nadd_lt_pw`**: sums of notations below ω^c are below ω^c. `pw_lt`: a < b gives ω^a < ω^b. `le_pw`: a ≤ ω^a, with equality for the atoms (`pw_K`: ω^K = K).
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.NxE hiding sm CW CW_congr N0 NFW NoK cAt cAt_K cAt_T3 cAt_swap cW cW_T3 cW_at cW_atom cW_def cW_ex cW_left cW_ne cW_refl cW_right cW_swap cW_zero cW_zero_le ee_below ee_sum eq_of_cW less_nLt n0_iff n0_lin nLt nfw_K nfw_cases nfw_def nfw_ex nfw_lin nfw_sm nfw_zero nk_ex noK_aA noK_def noK_sm noK_zero ofn_cAt ofn_cW rr_below sig_n0 sig_nLt sig_nfw sig_noK
open LogicUnity.CrossRepo.WeakBase.NxE.Cvo
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### ω^x + r -/

open Classical in
/-- **ω^x + r** as a notation: for an atom ε the term ω^ε + 0 is ε. -/
noncomputable def mk (x r : 𝔐.N) : 𝔐.N := if r = 0 ∧ x ≠ 0 ∧ hd x = 0 then x else NxE.sm x r
theorem fn_mk : Fn fun v : Fin 2 → 𝔐.N => mk (v 0) (v 1) := by unfold mk NxE.sm; simp only [ne_eq]; rdd [fn_pd.app1]
section
variable {a b c x r : 𝔐.N}
theorem mk_ne : mk x r ≠ 0 := by unfold mk; split_ifs with h; exacts [h.2.1, sm_ne]
theorem ee_mk : ee (mk x r) = x := by unfold mk; split_ifs with h; exacts [ee_atom h.2.2, ee_sm]
theorem rr_mk : rr (mk x r) = r := by unfold mk; split_ifs with h; exacts [(rr_atom h.2.2).trans h.1.symm, rr_sm]
/-- The leading exponent of r is at most x. -/
def Blw (x r : 𝔐.N) : Prop := r = 0 ∨ cW (ee r) x ≠ .gt
theorem nfw_mk (hx : NFW x) (hr : NFW r) (h : Blw x r) : NFW (mk x r) := by
  unfold mk; split_ifs with c
  · exact hx
  · refine nfw_sm.mpr ⟨⟨hx, hr⟩, fun r0 => ?_, h⟩
    by_contra k; rw [not_or, not_not] at k; exact c ⟨r0, k⟩
/-- Each notation in normal form other than 0 is of this form. -/
theorem mk_of (h : NFW a) (a0 : a ≠ 0) : a = mk (ee a) (rr a) ∧ NFW (ee a) ∧ NFW (rr a) ∧ Blw (ee a) (rr a) := by
  by_cases k : hd a = 0
  · rw [ee_atom k, rr_atom k]; exact ⟨by rw [mk, if_pos ⟨rfl, a0, k⟩], h, nfw_zero, .inl rfl⟩
  · obtain ⟨-, e, ⟨h1, h2⟩, h3, h4⟩ := ((nfw_def.mp h).resolve_left a0).resolve_left fun h => k h.1
    refine ⟨?_, h1, h2, h4⟩
    rw [mk, if_neg]; · exact e
    rintro ⟨r0, x0, hx⟩; exact (h3 r0).elim x0 fun h => h hx
end

/-! ### The natural sum -/

open Classical in
theorem ns_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ a b, A a b = if a = 0 then b else if b = 0 then a else
    if cW (ee a) (ee b) = .lt then mk (ee b) (A a (rr b)) else mk (ee a) (A (rr a) b) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a b s => if a = 0 then b else if b = 0 then a else
    if cW (ee a) (ee b) = .lt then mk (ee b) (ent s (pair a (rr b))) else mk (ee a) (ent s (pair (rr a) b))) (by odd [OFn.sig, ofn_cW.app2, fn_mk.app2, fn_ee.app1, fn_rr.app1])
  refine ⟨F, hF, fun a b => ?_⟩
  obtain ⟨s, h, val⟩ := e a b
  rw [h]; split_ifs with h1 h2
  · rfl
  · rfl
  · rw [val _ _ (add_lt_add_right (rr_lt h2) a)]
  · rw [val _ _ (add_lt_add_left (rr_lt h1) b)]
/-- **The natural sum**, on all numbers. -/
noncomputable def ns (a b : 𝔐.N) : 𝔐.N := ns_ex.choose a b
theorem fn_ns : Fn fun v : Fin 2 → 𝔐.N => ns (v 0) (v 1) := ns_ex.choose_spec.1
theorem ns_zl (b : 𝔐.N) : ns 0 b = b := by rw [ns, ns_ex.choose_spec.2, if_pos rfl]
theorem ns_zr (a : 𝔐.N) : ns a 0 = a := by
  by_cases h : a = 0
  · rw [h, ns_zl]
  · rw [ns, ns_ex.choose_spec.2, if_neg h, if_pos rfl]
open Classical in
theorem ns_mk (e r f s : 𝔐.N) : ns (mk e r) (mk f s) = if cW e f = .lt then mk f (ns (mk e r) s) else mk e (ns r (mk f s)) := by
  rw [ns, ns_ex.choose_spec.2, if_neg mk_ne, if_neg mk_ne]; simp only [ee_mk, rr_mk]; rfl
theorem ns_blw {e a b : 𝔐.N} (h : Blw e a) (k : Blw e b) : Blw e (ns a b) := by
  by_cases a0 : a = 0
  · rwa [a0, ns_zl]
  by_cases b0 : b = 0
  · rwa [b0, ns_zr]
  rw [ns, ns_ex.choose_spec.2, if_neg a0, if_neg b0]
  right
  split_ifs <;> rw [ee_mk]
  exacts [k.resolve_left b0, h.resolve_left a0]

/-- **The notations in normal form.** -/
def NW (𝔐 : Model.{0}) [RCA0 𝔐] : Type := {x : 𝔐.N // NFW x}
namespace NW
theorem ext {a b : NW 𝔐} (h : a.1 = b.1) : a = b := Subtype.ext h
instance : Zero (NW 𝔐) := ⟨⟨0, nfw_zero⟩⟩
open Classical in
noncomputable instance : LinearOrder (NW 𝔐) where
  le a b := cW a.1 b.1 ≠ .gt
  lt a b := cW a.1 b.1 = .lt
  le_refl a := by rw [cW_refl]; simp
  le_trans a b c h k := (cW_T3 a.1 b.1 c.1).1 h k
  lt_iff_le_not_ge a b := by rw [cW_swap b.1 a.1]; cases cW a.1 b.1 <;> simp
  le_antisymm a b h k := by
    refine ext (eq_of_cW a.2 b.2 ?_)
    rw [cW_swap b.1 a.1] at k
    revert h k; cases cW a.1 b.1 <;> simp
  le_total a b := by rw [cW_swap b.1 a.1]; cases cW a.1 b.1 <;> simp
  toDecidableLE := fun _ _ => Classical.dec _
variable {a b c d e f g r s : NW 𝔐}
/-- ω^e + r. -/
noncomputable def pl (e r : NW 𝔐) (t : Blw e.1 r.1) : NW 𝔐 := ⟨mk e.1 r.1, nfw_mk e.2 r.2 t⟩
theorem cases' {C : NW 𝔐 → Prop} (z : C 0) (s : ∀ e r t, C (pl e r t)) (x : NW 𝔐) : C x := by
  by_cases h : x.1 = 0
  · rwa [show x = 0 from ext h]
  · obtain ⟨p, h1, h2, h3⟩ := mk_of x.2 h
    rw [show x = pl ⟨_, h1⟩ ⟨_, h2⟩ h3 from ext p]; exact s _ _ _
theorem zero_le' (a : NW 𝔐) : 0 ≤ a := cW_zero_le a.1
theorem zero_lt {t} : (0 : NW 𝔐) < pl e r t := cW_left mk_ne
theorem lt_pl {t t'} : pl e r t < pl f s t' ↔ e < f ∨ e = f ∧ r < s := by
  change cW (mk _ _) (mk _ _) = .lt ↔ _
  rw [cW_ne mk_ne mk_ne]; simp only [ee_mk, rr_mk]
  rcases lt_trichotomy e f with h | rfl | h
  · rw [show cW e.1 f.1 = .lt from h]; exact iff_of_true rfl (.inl h)
  · rw [cW_refl]; simp only [sel_eq, lt_irrefl, false_or, true_and]; rfl
  · rw [cW_swap, show cW f.1 e.1 = .lt from h]
    exact iff_of_false (by simp) fun k => k.elim (fun k => lt_asymm h k) fun k => absurd h (k.1 ▸ lt_irrefl _)
theorem blw_zero : Blw e.1 (0 : NW 𝔐).1 := .inl rfl
theorem blw_pl {t} : Blw e.1 (pl f s t).1 ↔ f ≤ e := by
  unfold Blw; rw [show (pl f s t).1 = mk f.1 s.1 from rfl, ee_mk]; exact ⟨fun h => h.resolve_left mk_ne, .inr⟩
theorem Blw.mono (h : Blw e.1 a.1) (l : e ≤ f) : Blw f.1 a.1 := by
  induction a using cases' with
  | z => exact blw_zero
  | s g r t => exact blw_pl.mpr ((blw_pl.mp h).trans l)
theorem rr_lt' (e r : NW 𝔐) (t) : r.1 < (pl e r t).1 := by have := rr_lt (mk_ne (x := e.1) (r := r.1)); rwa [rr_mk] at this
theorem pl_eq {t s'} (h : r = s) : pl e r t = pl e s s' := by subst h; rfl

theorem nf_ns {a b : 𝔐.N} (h : NFW a) (k : NFW b) : NFW (ns a b) := by
  revert h k
  refine ind_sum2 (R := fun a b => NFW a → NFW b → NFW (ns a b)) (by odd [sig_nfw.ap1, fn_ns.app2]) (fun a b ih h k => ?_) a b
  by_cases a0 : a = 0
  · rwa [a0, ns_zl]
  by_cases b0 : b = 0
  · rwa [b0, ns_zr]
  obtain ⟨p, h1, h2, h3⟩ := mk_of h a0
  obtain ⟨q, k1, k2, k3⟩ := mk_of k b0
  have i1 := ih _ _ (add_lt_add_right (rr_lt b0) a) h k2
  have i2 := ih _ _ (add_lt_add_left (rr_lt a0) b) h2 k
  rw [p, q, ns_mk, ← p, ← q]
  split_ifs with c
  · exact nfw_mk k1 i1 (ns_blw (.inr (by rw [c]; simp)) k3)
  · refine nfw_mk h1 i2 (ns_blw h3 (.inr ?_))
    rw [cW_swap]; revert c; cases cW (ee a) (ee b) <;> simp
/-- **The natural sum of two notations.** -/
noncomputable def nadd (a b : NW 𝔐) : NW 𝔐 := ⟨ns a.1 b.1, nf_ns a.2 b.2⟩
theorem zero_nadd (b : NW 𝔐) : nadd 0 b = b := ext (ns_zl _)
theorem nadd_zero (a : NW 𝔐) : nadd a 0 = a := ext (ns_zr _)
/-- If the exponents of b are at most e, then the first term is that of ω^e + r. -/
theorem nadd_ge {t} (h : Blw e.1 b.1) : nadd (pl e r t) b = pl e (nadd r b) (ns_blw t h) := by
  induction b using cases' with
  | z => rw [nadd_zero]; exact pl_eq (nadd_zero r).symm
  | s f s t' => exact ext ((ns_mk _ _ _ _).trans (if_neg fun k => absurd (blw_pl.mp h) (not_le.mpr k)))
theorem nadd_lt' {t t'} (h : e < f) : nadd (pl e r t) (pl f s t') = pl f (nadd (pl e r t) s) (ns_blw (blw_pl.mpr h.le) t') :=
  ext ((ns_mk _ _ _ _).trans (if_pos h))

/-- Induction on one, two and three notations. -/
theorem ind1 {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (s : ∀ a : NW 𝔐, (∀ a' : NW 𝔐, a'.1 < a.1 → R a'.1) → R a.1) (a : NW 𝔐) : R a.1 :=
  strong1 (R := fun x => NFW x → R x) (by rdd [sig_nfw.ap1, h.ap1]) (fun x ih p => s ⟨x, p⟩ fun a' l => ih _ l a'.2) a.1 a.2
theorem ind2 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (s : ∀ a b : NW 𝔐, (∀ a' b' : NW 𝔐, a'.1 + b'.1 < a.1 + b.1 → R a'.1 b'.1) → R a.1 b.1) (a b : NW 𝔐) : R a.1 b.1 :=
  ind_sum2 (R := fun x y => NFW x → NFW y → R x y) (by rdd [sig_nfw.ap1, h.ap2]) (fun x y ih p q => s ⟨x, p⟩ ⟨y, q⟩ fun a' b' l => ih _ _ l a'.2 b'.2) a.1 b.1 a.2 b.2
theorem ind3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2))
    (s : ∀ a b c : NW 𝔐, (∀ a' b' c' : NW 𝔐, a'.1 + b'.1 + c'.1 < a.1 + b.1 + c.1 → R a'.1 b'.1 c'.1) → R a.1 b.1 c.1) (a b c : NW 𝔐) : R a.1 b.1 c.1 :=
  ind_sum3 (R := fun x y z => NFW x → NFW y → NFW z → R x y z) (by rdd [sig_nfw.ap1, h.ap3]) (fun x y z ih p q r => s ⟨x, p⟩ ⟨y, q⟩ ⟨z, r⟩ fun a' b' c' l => ih _ _ _ l a'.2 b'.2 c'.2) a.1 b.1 c.1 a.2 b.2 c.2

/-- If the exponents of a are at most f, then the first term is that of ω^f + s. -/
theorem nadd_le {t} (h : Blw f.1 a.1) : nadd a (pl f s t) = pl f (nadd a s) (ns_blw h t) := by
  refine ext ?_
  change ns a.1 (mk f.1 s.1) = mk f.1 (ns a.1 s.1)
  revert h
  refine ind1 (R := fun x => Blw f.1 x → ns x (mk f.1 s.1) = mk f.1 (ns x s.1)) (by unfold Blw; simp only [ne_eq]; odd [OFn.sig, ofn_cW.app2, fn_ee.app1, fn_ns.app2, fn_mk.app2]) (fun a ih h => ?_) a
  refine congrArg Subtype.val (show nadd a (pl f s t) = pl f (nadd a s) (ns_blw h t) from ?_)
  have ih (a' : NW 𝔐) (l : a'.1 < a.1) (h : Blw f.1 a'.1) : nadd a' (pl f s t) = pl f (nadd a' s) (ns_blw h t) := ext (ih a' l h)
  induction a using cases' with
  | z => rw [zero_nadd]; exact pl_eq (zero_nadd s).symm
  | s e r t' =>
    rcases (blw_pl.mp h).lt_or_eq with u | rfl
    · exact nadd_lt' u
    · rw [nadd_ge (blw_pl.mpr le_rfl)]
      exact pl_eq ((ih r (rr_lt' _ _ _) t').trans (nadd_ge t).symm)
theorem nadd_comm (a b : NW 𝔐) : nadd a b = nadd b a := by
  refine ext (ind2 (R := fun x y => ns x y = ns y x) (by rdd [fn_ns.app2]) (fun a b ih => ?_) a b)
  have ih (a' b' : NW 𝔐) (h : a'.1 + b'.1 < a.1 + b.1) : nadd a' b' = nadd b' a' := ext (ih a' b' h)
  refine congrArg Subtype.val (show nadd a b = nadd b a from ?_)
  induction a using cases' with
  | z => rw [zero_nadd, nadd_zero]
  | s e r t =>
    induction b using cases' with
    | z => rw [zero_nadd, nadd_zero]
    | s f s t' =>
      rcases le_total e f with h | h
      · rw [nadd_le (blw_pl.mpr h), nadd_ge (blw_pl.mpr h)]; exact pl_eq (ih _ _ (add_lt_add_right (rr_lt' _ _ _) _))
      · rw [nadd_ge (blw_pl.mpr h), nadd_le (blw_pl.mpr h)]; exact pl_eq (ih _ _ (add_lt_add_left (rr_lt' _ _ _) _))
theorem lt_nadd_pos (a b : NW 𝔐) : 0 < a → b < nadd a b := by
  refine ind2 (R := fun x y => cW 0 x = .lt → cW y (ns x y) = .lt) (by odd [OFn.sig, ofn_cW.app2, fn_ns.app2]) (fun a b ih h => ?_) a b
  have ih (a' b' : NW 𝔐) (h : a'.1 + b'.1 < a.1 + b.1) : 0 < a' → b' < nadd a' b' := ih a' b' h
  change b < nadd a b
  have h : 0 < a := h
  induction a using cases' with
  | z => exact absurd h (lt_irrefl _)
  | s e r t =>
    induction b using cases' with
    | z => rw [nadd_zero]; exact zero_lt
    | s f s t' =>
      rcases le_or_gt e f with u | u
      · rw [nadd_le (blw_pl.mpr u), lt_pl]; exact .inr ⟨rfl, ih _ _ (add_lt_add_right (rr_lt' _ _ _) _) h⟩
      · rw [nadd_ge (blw_pl.mpr u.le), lt_pl]; exact .inl u
/-- **The natural sum is strictly monotone on the left.** -/
theorem nadd_lt_left (h : a < c) (b : NW 𝔐) : nadd a b < nadd c b := by
  revert h
  refine ind3 (R := fun x z y => cW x z = .lt → cW (ns x y) (ns z y) = .lt) (by odd [OFn.sig, ofn_cW.app2, fn_ns.app2]) (fun a c b ih h => ?_) a c b
  have ih (a' c' b' : NW 𝔐) (h : a'.1 + c'.1 + b'.1 < a.1 + c.1 + b.1) : a' < c' → nadd a' b' < nadd c' b' := ih a' c' b' h
  change nadd a b < nadd c b
  have h : a < c := h
  induction a using cases' with
  | z => rw [zero_nadd]; exact lt_nadd_pos _ _ h
  | s e r t =>
    induction c using cases' with
    | z => exact absurd h (not_lt.mpr (zero_le' _))
    | s e' r' t1 =>
      induction b using cases' with
      | z => rwa [nadd_zero, nadd_zero]
      | s f s t2 =>
        have h' := lt_pl.mp h
        have le : e ≤ e' := h'.elim le_of_lt fun h => h.1.le
        rcases le_or_gt e' f with v | v
        · rw [nadd_le (blw_pl.mpr (le.trans v)), nadd_le (blw_pl.mpr v), lt_pl]
          exact .inr ⟨rfl, ih _ _ _ (add_lt_add_right (rr_lt' _ _ _) _) h⟩
        · rw [nadd_ge (b := pl f s t2) (blw_pl.mpr v.le)]
          rcases le_or_gt e f with u | u
          · rw [nadd_le (blw_pl.mpr u), lt_pl]; exact .inl v
          · rw [nadd_ge (blw_pl.mpr u.le), lt_pl]
            exact h'.imp id fun h => ⟨h.1, ih _ _ _ (add_lt_add_left (add_lt_add (rr_lt' _ _ _) (rr_lt' _ _ _)) _) h.2⟩
theorem nadd_lt_right (h : a < c) (b : NW 𝔐) : nadd b a < nadd b c := by rw [nadd_comm b a, nadd_comm b c]; exact nadd_lt_left h b
theorem le_nadd_right (a b : NW 𝔐) : b ≤ nadd a b := by
  rcases (zero_le' a).lt_or_eq with h | h
  · exact (lt_nadd_pos a b h).le
  · rw [← h, zero_nadd]
theorem le_nadd_left (a b : NW 𝔐) : a ≤ nadd a b := by rw [nadd_comm]; exact le_nadd_right b a
theorem nadd_pos (h : 0 < a) (b : NW 𝔐) : 0 < nadd a b := h.trans_le (le_nadd_left a b)

/-! ### Powers of ω -/

/-- **ω^e.** -/
noncomputable def pw (e : NW 𝔐) : NW 𝔐 := pl e 0 blw_zero
theorem pw_lt (h : a < b) : pw a < pw b := lt_pl.mpr (.inl h)
theorem lt_pw_iff {t} : pl e r t < pw c ↔ e < c := by
  rw [pw, lt_pl]; exact ⟨fun h => h.elim id fun h => absurd h.2 (not_lt.mpr (zero_le' _)), .inl⟩
/-- **The notations below ω^c are closed under the natural sum.** -/
theorem nadd_lt_pw (h : a < pw c) (k : b < pw c) : nadd a b < pw c := by
  induction a using cases' with
  | z => rwa [zero_nadd]
  | s e r t =>
    induction b using cases' with
    | z => rwa [nadd_zero]
    | s f s t' =>
      rcases le_total e f with u | u
      · rw [nadd_le (blw_pl.mpr u), lt_pw_iff]; exact lt_pw_iff.mp k
      · rw [nadd_ge (blw_pl.mpr u), lt_pw_iff]; exact lt_pw_iff.mp h
theorem pw_atom (h0 : a.1 ≠ 0) (h : hd a.1 = 0) : pw a = a := ext (by change mk a.1 0 = a.1; rw [mk, if_pos ⟨rfl, h0, h⟩])
/-- **a ≤ ω^a.** -/
theorem le_pw (a : NW 𝔐) : a ≤ pw a := by
  by_cases h0 : a.1 = 0
  · rw [show a = 0 from ext h0]; exact zero_le' _
  by_cases h : hd a.1 = 0
  · exact (pw_atom h0 h).ge
  · have q := ee_below a.2 h0 h
    obtain ⟨p, h1, h2, h3⟩ := mk_of a.2 h0
    have e : a = pl ⟨_, h1⟩ ⟨_, h2⟩ h3 := ext p
    exact le_of_lt (by conv_lhs => rw [e]
                       exact lt_pw_iff.mpr q)
/-- **K.** -/
def KK : NW 𝔐 := ⟨aA 0, nfw_K⟩
theorem pw_K : pw (KK : NW 𝔐) = KK := pw_atom aA_ne hd_aA
end NW

/-! ### On codes -/

section
variable {a b c d : 𝔐.N}
/-- **ω^x.** -/
noncomputable def ow (x : 𝔐.N) : 𝔐.N := mk x 0
theorem fn_ow : Fn fun v : Fin 1 → 𝔐.N => ow (v 0) := fn_mk.app2 (.var 0) (.const 0)
theorem nf_ns (h : NFW a) (k : NFW b) : NFW (ns a b) := NW.nf_ns h k
theorem ns_l (ha : NFW a) (hb : NFW b) (hc : NFW c) (h : NxE.Cvo.nLt a c) : NxE.Cvo.nLt (ns a b) (ns c b) := NW.nadd_lt_left (a := ⟨a, ha⟩) (c := ⟨c, hc⟩) h ⟨b, hb⟩
theorem ns_r (ha : NFW a) (hb : NFW b) (hc : NFW c) (h : NxE.Cvo.nLt a c) : NxE.Cvo.nLt (ns b a) (ns b c) := NW.nadd_lt_right (a := ⟨a, ha⟩) (c := ⟨c, hc⟩) h ⟨b, hb⟩
theorem nlt_tr (ha : NFW a) (hb : NFW b) (hc : NFW c) (h : NxE.Cvo.nLt a b) (k : NxE.Cvo.nLt b c) : NxE.Cvo.nLt a c := @lt_trans (NW 𝔐) _ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h k
theorem ns_w (ha : NFW a) (hb : NFW b) (hc : NFW c) (h : NxE.Cvo.nLt a (ow c)) (k : NxE.Cvo.nLt b (ow c)) : NxE.Cvo.nLt (ns a b) (ow c) := NW.nadd_lt_pw (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) h k
theorem nf_w (hc : NFW c) : NFW (ow c) := nfw_mk hc nfw_zero (.inl rfl)
theorem w_lt (ha : NFW a) (hb : NFW b) (h : NxE.Cvo.nLt a b) : NxE.Cvo.nLt (ow a) (ow b) := NW.pw_lt (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) h
theorem w_pos (c : 𝔐.N) : NxE.Cvo.nLt 0 (ow c) := cW_left mk_ne
theorem lt_pos (ha : NFW a) (hb : NFW b) (h : NxE.Cvo.nLt 0 a) : NxE.Cvo.nLt b (ns a b) := NW.lt_nadd_pos ⟨a, ha⟩ ⟨b, hb⟩ h
theorem lt_pos' (ha : NFW a) (hb : NFW b) (h : NxE.Cvo.nLt 0 b) : NxE.Cvo.nLt a (ns a b) := by have := ns_r nfw_zero ha hb h; rwa [ns_zr] at this
theorem pos_l (ha : NFW a) (hb : NFW b) (h : NxE.Cvo.nLt 0 a) : NxE.Cvo.nLt 0 (ns a b) := NW.nadd_pos (a := ⟨a, ha⟩) h ⟨b, hb⟩
/-- a < b gives a < ω^b. -/
theorem lt_ow (ha : NFW a) (hb : NFW b) (h : NxE.Cvo.nLt a b) : NxE.Cvo.nLt a (ow b) := lt_of_lt_of_le (α := NW 𝔐) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) h (NW.le_pw ⟨b, hb⟩)
/-- The summands of γ are below ω^γ, if both are positive. -/
theorem lt_w (ha : NFW a) (hb : NFW b) (pa : NxE.Cvo.nLt 0 a) (pb : NxE.Cvo.nLt 0 b) : NxE.Cvo.nLt a (ow (ns a b)) ∧ NxE.Cvo.nLt b (ow (ns a b)) :=
  ⟨lt_ow ha (nf_ns ha hb) (lt_pos' ha hb pb), lt_ow hb (nf_ns ha hb) (lt_pos ha hb pa)⟩
/-- The notation of 1. -/
noncomputable def one' : 𝔐.N := ow 0
theorem nf_one' : NFW (one' : 𝔐.N) := nf_w nfw_zero
theorem lt_one' (ha : NFW a) : NxE.Cvo.nLt a (ns a one') := lt_pos' ha nf_one' (w_pos _)
/-- ω^K = K. -/
theorem ow_K : ow (aA 0 : 𝔐.N) = aA 0 := congrArg Subtype.val (NW.pw_K (𝔐 := 𝔐))
end
end LogicUnity.CrossRepo.WeakBase.MSep
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.ns_w
