import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalSen
import LogicUnity.CrossRepo.RoadWeakBaseKswSen
import LogicUnity.CrossRepo.RoadWeakBaseNextEpsNot

/-!
# WEAK BASE, from the covering to the next epsilon number, part 2: the map from notations to terms, and its law, in every model of RCA₀

Terms over c, g (one place), h (two places), f (three places), with the embedding `Exm`, in which the two places of h may be exchanged (`RoadWeakBaseKswSrc`).
* `II`: 0 ↦ c; ε_U ↦ h(c, Q U), Q U = `Qs (srcT U)` the term over c, g, f of the canonical code U (`RoadWeakBaseWoKruskalMap`); K ↦ h(h(c,c), h(c,c)); ω^x + r ↦ f(II x, II r, c).
* `ex_tgf`: a notation whose term goes into a term without h is below all atoms.
* **`II_refl`: if the term of a is embedded in the term of b, then a ≤ b**, for notations in normal form.
* **`next_of_sw`**: if each sequence of terms over c, g, h, f has a good pair under `Exm`, then no sequence of notations in normal form descends. **`cod_of_n0`**: if no sequence of notations below K descends, then no sequence of canonical codes descends.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b r s t w U V : 𝔐.N}
open RCA0 Ktc
open Ksw (Exm sig_exm exm_nn exm_atom exm_in exm_emb)
open Kcn (Tgf sig_tgf tgf_iff)
open WoK (Qs fn_Qs tgf_Qs Qs_refl QQ_cc)
open Uni (Fou fo_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The map -/

/-- The term of the code U in an atom ε_U. -/
@[irreducible] noncomputable def qU (a : 𝔐.N) : 𝔐.N := Qs (srcT (pd (tl a)))
theorem fn_qU : Fn fun v : Fin 1 → 𝔐.N => qU (v 0) := by unfold qU; exact fn_Qs.app1 (fn_srcT.app1 (.pd (.tl (.var 0))))
open Classical in
theorem ii_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    ∀ a, F a = if a = 0 then cc else if hd a = 0 then (if tl a = 0 then hh (hh cc cc) (hh cc cc) else hh cc (qU a)) else ff (F (ee a)) (F (rr a)) cc := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun a s => if a = 0 then cc else if hd a = 0 then (if tl a = 0 then hh (hh cc cc) (hh cc cc) else hh cc (qU a)) else ff (ent s (ee a)) (ent s (rr a)) cc)
    (by unfold hh ff cc; tdd [fn_qU.app1, fn_ee.app1, fn_rr.app1])
  refine ⟨F, hF, fun a => ?_⟩
  obtain ⟨s, h, val⟩ := e a
  rw [h]; split_ifs with a0 k l
  · rfl
  · rfl
  · rfl
  · rw [val _ (ee_lt a0 k), val _ (rr_lt a0)]
/-- **The term of a notation.** -/
noncomputable def II (a : 𝔐.N) : 𝔐.N := ii_ex.choose a
theorem fn_II : Fn fun v : Fin 1 → 𝔐.N => II (v 0) := ii_ex.choose_spec.1
theorem II_zero : II (0 : 𝔐.N) = cc := by rw [II, ii_ex.choose_spec.2, if_pos rfl]
theorem II_K : II (aA 0 : 𝔐.N) = hh (hh cc cc) (hh cc cc) := by rw [II, ii_ex.choose_spec.2, if_neg aA_ne, if_pos hd_aA, if_pos tl_aA]
theorem II_cod (U : 𝔐.N) : II (aA (U + 1)) = hh cc (Qs (srcT U)) := by
  rw [II, ii_ex.choose_spec.2, if_neg aA_ne, if_pos hd_aA, if_neg (by rw [tl_aA]; exact succ_ne_zero _), qU, tl_aA, pd_succ]
theorem II_sm (x r : 𝔐.N) : II (sm x r) = ff (II x) (II r) cc := by
  rw [II, ii_ex.choose_spec.2, if_neg sm_ne, if_neg (by rw [hd_sm]; exact succ_ne_zero _), ee_sm, rr_sm]; rfl

/-! ### The embedding on these terms -/

section
variable {x' y' z' : 𝔐.N}
theorem hh_cc : ¬ Exm (hh x y) (cc : 𝔐.N) := fun h => node_ne_atom _ _ _ _ _ (exm_atom.mp h)
theorem fx_cc : ¬ Exm (ff x y z) (cc : 𝔐.N) := fun h => node_ne_atom _ _ _ _ _ (exm_atom.mp h)
/-- h in h: into a branch, or branch by branch, or crosswise. -/
theorem hh_hh (h : Exm (hh x y) (hh x' y')) : (Exm (hh x y) x' ∨ Exm (hh x y) y') ∨ (Exm x x' ∧ Exm y y') ∨ (Exm x y' ∧ Exm y x') := by
  rcases exm_nn.mp h with (h | h | h) | ⟨-, h, k, -⟩ | ⟨-, -, h, k, -⟩
  exacts [.inl (.inl h), .inl (.inr h), absurd h hh_cc, .inr (.inl ⟨h, k⟩), .inr (.inr ⟨h, k⟩)]
/-- f in h: into a branch. -/
theorem fx_hh (h : Exm (ff x y z) (hh x' y')) : Exm (ff x y z) x' ∨ Exm (ff x y z) y' := by
  have n := lab_ne (𝔐 := 𝔐)
  rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨h, -⟩
  exacts [.inl h, .inr h, absurd h fx_cc, absurd h.symm n.2.1, absurd h.symm n.2.1]
/-- h in f(…, …, c): into a branch. -/
theorem hh_fx (h : Exm (hh x y) (ff x' y' cc)) : Exm (hh x y) x' ∨ Exm (hh x y) y' := by
  have n := lab_ne (𝔐 := 𝔐)
  rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨-, h, -⟩
  exacts [.inl h, .inr h, absurd h hh_cc, absurd h n.2.1, absurd h.symm n.2.1]
/-- f in f(…, …, c): into a branch, or branch by branch. -/
theorem fx_fx (h : Exm (ff x y z) (ff x' y' cc)) : (Exm (ff x y z) x' ∨ Exm (ff x y z) y') ∨ (Exm x x' ∧ Exm y y') := by
  have n := lab_ne (𝔐 := 𝔐)
  rcases exm_nn.mp h with (h | h | h) | ⟨-, h, k, -⟩ | ⟨h, -⟩
  exacts [.inl (.inl h), .inl (.inr h), absurd h fx_cc, .inr ⟨h, k⟩, absurd h.symm n.2.1]
end
/-- **h goes into no term over c, g, f.** -/
theorem hh_tgf (k : Tgf t) : ¬ Exm (hh x y) t := by
  refine strong1 (R := fun t => Tgf t → ¬ Exm (hh x y) t) (by unfold hh cc; rdd [sig_tgf.ap1, sig_exm.ap2]) (fun t ih k h => ?_) t k
  have n := lab_ne (𝔐 := 𝔐)
  rcases tgf_iff.mp k with rfl | ⟨x', rfl, a⟩ | ⟨x', y', z', rfl, a, b, c⟩
  · exact hh_cc h
  · rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨-, h, -⟩
    exacts [hh_cc h, hh_cc h, ih _ (lt_node _ _ _ _).2.2 a h, n.2.2.1 h, n.2.2.1 h.symm]
  · rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨-, h, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, ih _ (lt_node _ _ _ _).2.2 c h, n.2.1 h, n.2.1 h.symm]
/-- What contains f(x,y,z) contains x and y. -/
theorem fx_sub (h : Exm (ff x y z) t) (k : Tgf t) : Exm x t ∧ Exm y t := by
  refine strong1 (R := fun t => Tgf t → Exm (ff x y z) t → Exm x t ∧ Exm y t) (by unfold ff; rdd [sig_tgf.ap1, sig_exm.ap2]) (fun t ih k h => ?_) t k h
  have n := lab_ne (𝔐 := 𝔐)
  have up {j a b c s : 𝔐.N} (h : Exm x s ∧ Exm y s) (i : s = a ∨ s = b ∨ s = c) : Exm x (node j a b c) ∧ Exm y (node j a b c) := by
    rcases i with rfl | rfl | rfl
    exacts [⟨exm_in (.inl h.1), exm_in (.inl h.2)⟩, ⟨exm_in (.inr (.inl h.1)), exm_in (.inr (.inl h.2))⟩, ⟨exm_in (.inr (.inr h.1)), exm_in (.inr (.inr h.2))⟩]
  rcases tgf_iff.mp k with rfl | ⟨x', rfl, a⟩ | ⟨x', y', z', rfl, a, b, c⟩
  · exact absurd h fx_cc
  · rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨h, -⟩
    exacts [absurd h fx_cc, absurd h fx_cc, up (ih _ (lt_node _ _ _ _).2.2 a h) (.inr (.inr rfl)), absurd h three_ne.2.2.symm, absurd h.symm n.2.1]
  · rcases exm_nn.mp h with (h | h | h) | ⟨-, h, h', -⟩ | ⟨h, -⟩
    exacts [up (ih _ (lt_node _ _ _ _).1 a h) (.inl rfl), up (ih _ (lt_node _ _ _ _).2.1 b h) (.inr (.inl rfl)), up (ih _ (lt_node _ _ _ _).2.2 c h) (.inr (.inr rfl)),
      ⟨exm_in (.inl h), exm_in (.inr (.inl h'))⟩, absurd h.symm n.2.1]

theorem sm_lt (x r : 𝔐.N) : x < sm x r ∧ r < sm x r := by
  have a := ee_lt (a := sm x r) sm_ne (by rw [hd_sm]; exact succ_ne_zero _); have b := rr_lt (a := sm x r) sm_ne
  rw [ee_sm] at a; rw [rr_sm] at b; exact ⟨a, b⟩
/-- **A notation whose term goes into a term without h is below every atom.** -/
theorem ex_tgf (k : Tgf t) (h : NFW a) (e : Exm (II a) t) (w : 𝔐.N) : cW a (aA w) = .lt := by
  refine strong1 (R := fun a => NFW a → Exm (II a) t → cW a (aA w) = .lt) (by unfold aA; odd [sig_nfw.ap1, sig_exm.ap2, fn_II.app1, OFn.sig, ofn_cW.app2]) (fun a ih h e => ?_) a h e
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, -⟩
  · exact cW_left aA_ne
  · rw [II_K] at e; exact absurd e (hh_tgf k)
  · rw [II_cod] at e; exact absurd e (hh_tgf k)
  · rw [II_sm] at e
    rw [cW_ne sm_ne aA_ne, ee_sm, ee_aA, ih x (sm_lt x r).1 h1 (fx_sub e k).1]; rfl

/-! ### The law -/

/-- **If the term of a is embedded in the term of b, then a ≤ b.** -/
theorem II_refl (ha : NFW a) (hb : NFW b) (h : Exm (II a) (II b)) : cW a b ≠ .gt := by
  refine strong2 (R := fun b a => NFW a → NFW b → Exm (II a) (II b) → cW a b ≠ .gt) (by simp only [ne_eq]; odd [sig_nfw.ap1, sig_exm.ap2, fn_II.app1, OFn.sig, ofn_cW.app2]) (fun b ih a ha hb h => ?_) b a ha hb h
  have lt_ne {a b : 𝔐.N} (h : cW a b = .lt) : cW a b ≠ .gt := by rw [h]; simp
  rcases nfw_cases hb with rfl | rfl | ⟨V, rfl, hV⟩ | ⟨y, s, rfl, hy, hs, -⟩
  · -- b = 0
    rw [II_zero] at h
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, -⟩
    · exact cW_zero_le _
    · rw [II_K] at h; exact absurd h hh_cc
    · rw [II_cod] at h; exact absurd h hh_cc
    · rw [II_sm] at h; exact absurd h fx_cc
  · -- b = K
    rw [II_K] at h
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, -⟩
    · exact cW_zero_le _
    · rw [cW_refl]; simp
    · rw [cW_atom, cAt_K]; simp
    · rw [II_sm] at h
      rcases fx_hh h with h | h <;> rcases fx_hh h with h | h <;> exact absurd h fx_cc
  · -- b = ε_V
    rw [II_cod] at h
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, -⟩
    · exact cW_zero_le _
    · rw [II_K] at h
      rcases hh_hh h with (h | h) | ⟨h, -⟩ | ⟨h, -⟩
      exacts [absurd h hh_cc, absurd h (hh_tgf (tgf_Qs _)), absurd h hh_cc, absurd h (hh_tgf (tgf_Qs _))]
    · rw [II_cod] at h
      have k : Emb (Qs (srcT U)) (Qs (srcT V)) := by
        rcases hh_hh h with (h | h) | ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd h hh_cc
        · exact absurd h (hh_tgf (tgf_Qs _))
        · exact exm_emb (tgf_Qs _) (tgf_Qs _) h
        · exact absurd (emb_atom.mpr (exm_atom.mp h)) QQ_cc
      have := Qs_refl (srcT_leg U) (srcT_leg V) k
      rw [cW_atom, cAt_swap]
      intro g
      refine this (cLt_iff.mp (cAt_cod.mp ?_))
      revert g; cases cAt (V + 1) (U + 1) <;> simp
    · rw [II_sm, ← II_sm x r] at h
      have : Exm (II (sm x r)) (Qs (srcT V)) := by rw [II_sm] at h ⊢; exact (fx_hh h).resolve_left fx_cc
      exact lt_ne (ex_tgf (tgf_Qs _) ha this _)
  · -- b = ω^y + s
    have ly := (sm_lt y s).1; have ls := (sm_lt y s).2
    have by' : cW y (sm y s) = .lt := by have := ee_below hb sm_ne (by rw [hd_sm]; exact succ_ne_zero _); rwa [ee_sm] at this
    have bs : cW s (sm y s) = .lt := by have := rr_below hb sm_ne; rwa [rr_sm] at this
    have K : (Exm (II a) (II y) ∨ Exm (II a) (II s)) → cW a (sm y s) ≠ .gt := by
      rintro (h | h)
      · exact (cW_T3 _ y _).1 (ih y ly a ha hy h) (lt_ne by')
      · exact (cW_T3 _ s _).1 (ih s ls a ha hs h) (lt_ne bs)
    rw [II_sm] at h
    rcases nfw_cases ha with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, hx, hr, -⟩
    · exact cW_zero_le _
    · rw [II_K] at h; exact K (by rw [II_K]; exact hh_fx h)
    · rw [II_cod] at h; exact K (by rw [II_cod]; exact hh_fx h)
    · rw [II_sm] at h
      rcases fx_fx h with h | ⟨h, h'⟩
      · exact K (by rw [II_sm]; exact h)
      · rw [cW_ne sm_ne sm_ne, ee_sm, ee_sm, rr_sm, rr_sm]
        exact WoK.sel_ne (ih y ly x hx hy h) fun _ => ih s ls r hr hs h'

/-! ### The values are terms over c, g, h, f -/

theorem fou_cc : Fou (cc : 𝔐.N) := fo_iff.mpr (.inl rfl)
theorem fou_hh (h : Fou x) (k : Fou y) : Fou (hh x y) := fo_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, h, k⟩)))
theorem fou_ff (h : Fou x) (k : Fou y) (l : Fou z) : Fou (ff x y z) := fo_iff.mpr (.inr (.inr (.inr ⟨_, _, _, rfl, h, k, l⟩)))
theorem fou_II (h : NFW a) : Fou (II a) := by
  refine strong1 (R := fun a => NFW a → Fou (II a)) (by rdd [sig_nfw.ap1, Ksw.sig_fou.ap1, fn_II.app1]) (fun a ih h => ?_) a h
  rcases nfw_cases h with rfl | rfl | ⟨U, rfl, -⟩ | ⟨x, r, rfl, h1, h2, -⟩
  · rw [II_zero]; exact fou_cc
  · rw [II_K]; exact fou_hh (fou_hh fou_cc fou_cc) (fou_hh fou_cc fou_cc)
  · rw [II_cod]; exact fou_hh fou_cc (Uni.gf_fo (tgf_Qs _))
  · rw [II_sm]; exact fou_ff (ih x (sm_lt x r).1 h1) (ih r (sm_lt x r).2 h2) fou_cc

/-! ### Sequences -/

/-- **Good pairs of terms over c, g, h, f with exchange exclude descent of notations**, in every model of RCA₀. -/
theorem next_nd (g : GoodPairs {t : 𝔐.N | Fou t} Exm) : NoDescent {a : 𝔐.N | NFW a} (relSet fun a b : 𝔐.N => nLt a b) := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨G, h, e⟩ := Uni.comp_fun f fn_II
  obtain ⟨i, j, l, k⟩ := g G h fun n => by rw [e]; exact fou_II (dom n)
  rw [e, e] at k
  obtain ⟨n, -, -, c⟩ := break_of_good (D := {a : 𝔐.N | NFW a}) nfw_lin.graph nfw_lin.tr (cov := fun a b => Exm (II a) (II b))
    (fun a b ha hb h c => II_refl ha hb h (by rw [cW_swap, show cW b a = .lt from less_nLt.mp c]; rfl)) f dom l k
  exact c (d n)
theorem next_of_sw (g : GoodPairs {t : 𝔐.N | Fou t} Exm) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := by
  have := next_nd g
  unfold NoDescent at this
  simpa only [less_nLt, Set.mem_setOf_eq] using this
/-- **If no sequence of notations below K descends, then no sequence of canonical codes descends**: U ↦ ε_U. -/
theorem cod_of_n0 (g : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n) := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, h, e⟩ := Uni.comp_fun f (g := fun U => aA (U + 1)) (by unfold aA; rdd)
  exact g ⟨G, h, fun n => by rw [e]; exact ⟨nfw_cod.mpr (l n), by rw [nLt, cW_atom, cAt_K]⟩, fun n => by rw [e, e, nLt, cW_atom]; exact cAt_cod.mpr (d n)⟩
/-- N₀ is a part of N. -/
theorem n0_of_next (g : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, N0 (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := fun ⟨F, f, l, d⟩ => g ⟨F, f, fun n => (l n).1, d⟩
end LogicUnity.CrossRepo.WeakBase.NxE
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.II_refl
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.next_of_sw
