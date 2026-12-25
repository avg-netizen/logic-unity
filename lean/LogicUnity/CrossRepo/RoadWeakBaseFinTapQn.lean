import LogicUnity.CrossRepo.RoadWeakBaseFinTapMap
import LogicUnity.CrossRepo.RoadWeakBaseCovLowMap

/-!
# WEAK BASE, from the system M_ℓ to the terms in `Nt`, in every model of RCA₀

`Nt`: the terms over c, g, h, k, f in which the second place of k contains neither g nor f (`RoadWeakBaseKtcTree`).
* `nv t`: a term over c, g, h, f and the κ_b as a term in `Nt`: κ_b(x) becomes k(x, K b), K b the label of the exponent b. `nv_nt`.
* `Hc`: the terms in which the second place of h and the argument of κ_b have the root f. The terms `Qk u`, `Lk s` of the expressions of M_ℓ are such terms (`hc_Qk`). **`nv_refl`**: for u in this class, if nv u is embedded in nv v, then `Exk u v`.
* **`Qn u`** = nv (Qk u). **`Qn_refl`**: for u, v in M_ℓ: if Qn u is embedded in Qn v, then u ≤ v.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh kk ff emb_nn not_atom emb_sub Nt nt_cc nt_gg nt_hh nt_kk nt_ff Lab sig_lab lab_cases K fn_K K_lab K_refl ex_a0 ex_a1 ex0 ex1 gg_lab c_emb)
open LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls ell)
open LogicUnity.CrossRepo.WeakBase.Swo (zz)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {b e s t u v x y z P : 𝔐.N}

/-! ### The labels are exponents -/

theorem live1 : lT (atom 1 : 𝔐.N) ≠ 0 := by rw [lT_def, kn_a1]; exact one_ne
theorem ex_tb (b : 𝔐.N) : Ex (tb b) := by
  refine strong1 (R := fun b => Ex (tb b)) (by rdd [sig_ex.ap1, fn_tb.app1]) (fun b ih => ?_) b
  rw [tb, tb_ex.choose_spec.2]
  split_ifs with h k
  · exact ex_a0
  · exact ex0 ex_a0 (ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _)))
  · exact ex_a0
theorem ex_lb (h : NxE.Clo.Lb b) : Ex b ∧ lT b ≠ 0 := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → Ex b ∧ lT b ≠ 0) (by simp only [ne_eq]; rdd [sig_lb.ap1, sig_ex.ap1, fn_lT.app1]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, hP, hb⟩
  · exact ⟨ex_a1, live1⟩
  · have lb : b < Kl P b := (lt_node _ _ _ _).2.1
    have lP : P < Kl P b := by
      refine lt_of_le_of_lt ?_ (lt_node 1 (fp P b) b (atom 0)).1
      by_cases k : b = L0
      · rw [k, fp_L0]
      · rw [fp_ne k]; exact (lt_node _ _ _ _).1.le
    obtain ⟨p1, p2⟩ := ih P lP hP
    have q : Ex (fp P b) ∧ lT (fp P b) ≠ 0 := by
      by_cases k : b = L0
      · rw [k, fp_L0]; exact ⟨p1, p2⟩
      · rw [fp_ne k]; exact ⟨ex0 p1 (ex_tb b), by rw [lT_def, kn_n0, t1_node, t2_node, if_neg p2]; exact p2⟩
    exact ⟨ex1 q.1 (ih b lb hb).1 q.2, by rw [Kl, lT_def, kn_n1, t1_node]; exact q.2⟩
theorem ex_fb (h : Fb b) : Ex b := (ex_lb h.1.1).1

/-! ### The map -/

open Classical in
theorem nv_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node 1 (t1 t) (t2 t) (t3 t) then kk (F (t2 t)) (K (t1 t)) else
    if t = node (lb t) (t1 t) (t2 t) (t3 t) then node (lb t) (F (t1 t)) (F (t2 t)) (F (t3 t)) else t := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node 1 (t1 t) (t2 t) (t3 t) then kk (ent s (t2 t)) (K (t1 t)) else
    if t = node (lb t) (t1 t) (t2 t) (t3 t) then node (lb t) (ent s (t1 t)) (ent s (t2 t)) (ent s (t3 t)) else t) (by unfold kk cc; tdd [fn_K.app1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with b c
  · rw [val _ (t2_lt (by rw [b]; exact node_ne _ _ _ _))]
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)]
  · rfl
/-- **A term with the κ_b as a term in `Nt`.** -/
noncomputable def nv (t : 𝔐.N) : 𝔐.N := nv_ex.choose t
theorem fn_nv : Fn fun v : Fin 1 → 𝔐.N => nv (v 0) := nv_ex.choose_spec.1
theorem nv_atom (i : 𝔐.N) : nv (atom i) = atom i := by rw [nv, nv_ex.choose_spec.2, if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _)]
theorem nv_cc : nv (cc : 𝔐.N) = cc := nv_atom _
theorem nv_kk (b x : 𝔐.N) : nv (kk b x) = kk (nv x) (K b) := by rw [nv, nv_ex.choose_spec.2, kk, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem nv_node {j : 𝔐.N} (h : j ≠ 1) (x y z : 𝔐.N) : nv (node j x y z) = node j (nv x) (nv y) (nv z) := by
  rw [nv, nv_ex.choose_spec.2, t1_node, t2_node, t3_node, lb_node, if_neg fun k => h (node_inj.mp k).1, if_pos rfl]; rfl
theorem nv_ff (x y z : 𝔐.N) : nv (ff x y z) = ff (nv x) (nv y) (nv z) := nv_node two_ne.2 _ _ _
theorem nv_gg (x : 𝔐.N) : nv (gg x) = gg (nv x) := by rw [gg, nv_node three_ne.2.1, nv_cc]; rfl
theorem nv_hh (x y : 𝔐.N) : nv (hh x y) = hh (nv x) (nv y) := by rw [hh, nv_node one_ne.symm, nv_cc]; rfl
theorem nv_nt (h : Fk t) : Nt (nv t) := by
  refine strong1 (R := fun t => Fk t → Nt (nv t)) (by rdd [sig_fk.ap1, Ktc.sig_nt.ap1, fn_nv.app1]) (fun t ih h => ?_) t h
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, hb, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [nv_cc]; exact nt_cc
  · rw [nv_gg]; exact nt_gg.mpr (ih _ (lt_node _ _ _ _).2.2 a)
  · rw [nv_hh]; exact nt_hh.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b⟩
  · rw [nv_kk]; exact nt_kk.mpr ⟨ih _ (lt_node _ _ _ _).2.1 a, K_lab (ex_fb hb)⟩
  · rw [nv_ff]; exact nt_ff.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, ih _ (lt_node _ _ _ _).2.2 c⟩

/-! ### The terms with the root f at two places -/

/-- The root is f. -/
def Rf' (y : 𝔐.N) : Prop := y = ff (t1 y) (t2 y) (t3 y)
theorem sig_rf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Rf' (v 0) := by unfold Rf' ff; tdd
theorem rf_ff (x y z : 𝔐.N) : Rf' (ff x y z) := by rw [Rf', ff, t1_node, t2_node, t3_node]; rfl
open Classical in
theorem hc_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = cc then 1 else if t = gg (t3 t) ∧ F (t3 t) = 1 then 1 else if t = hh (t1 t) (t2 t) ∧ Rf' (t2 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 then 1 else
    if t = kk (t1 t) (t2 t) ∧ Rf' (t2 t) ∧ Fb (t1 t) ∧ F (t2 t) = 1 then 1 else if t = ff (t1 t) (t2 t) (t3 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 ∧ F (t3 t) = 1 then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc then 1 else if t = gg (t3 t) ∧ ent s (t3 t) = 1 then 1 else if t = hh (t1 t) (t2 t) ∧ Rf' (t2 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 then 1 else
    if t = kk (t1 t) (t2 t) ∧ Rf' (t2 t) ∧ Fb (t1 t) ∧ ent s (t2 t) = 1 then 1 else if t = ff (t1 t) (t2 t) (t3 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1 then 1 else 0) (by unfold gg hh kk ff cc; tdd [sig_fb.ap1, sig_rf.ap1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases t0 : t = 0
  · have k (j x y z : 𝔐.N) : t ≠ node j x y z := fun h => node_ne j x y z (h.symm.trans t0)
    simp only [gg, hh, kk, ff, k, false_and, if_false]
  · rw [val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0)]
/-- **The terms in which the second place of h and the argument of κ_b have the root f.** -/
def Hc (t : 𝔐.N) : Prop := hc_ex.choose t = 1
theorem sig_hc : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Hc (v 0) := by unfold Hc; rdd [(hc_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem hc_iff : Hc t ↔ t = cc ∨ (∃ x, t = gg x ∧ Hc x) ∨ (∃ x y, t = hh x y ∧ Rf' y ∧ Hc x ∧ Hc y) ∨ (∃ b x, t = kk b x ∧ Rf' x ∧ Fb b ∧ Hc x) ∨ ∃ x y z, t = ff x y z ∧ Hc x ∧ Hc y ∧ Hc z := by
  have h1 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  have e := hc_ex.choose_spec.2 t
  constructor
  · intro h
    rw [Hc, e] at h
    split_ifs at h with a b c d f
    · exact .inl a
    · exact .inr (.inl ⟨_, b⟩)
    · exact .inr (.inr (.inl ⟨_, _, c⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, d⟩)))
    · exact .inr (.inr (.inr (.inr ⟨_, _, _, f⟩)))
    · exact absurd h h1
  · intro h
    rw [Hc, e]
    split_ifs with a b c d f
    all_goals first | rfl | skip
    exfalso
    rcases h with h | ⟨x, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, z, rfl, h⟩
    · exact a h
    · exact b (by rw [gg, t3_node]; exact ⟨rfl, h⟩)
    · exact c (by rw [hh, t1_node, t2_node]; exact ⟨rfl, h⟩)
    · exact d (by rw [kk, t1_node, t2_node]; exact ⟨rfl, h⟩)
    · exact f (by rw [ff, t1_node, t2_node, t3_node]; exact ⟨rfl, h⟩)
theorem hc_cc : Hc (cc : 𝔐.N) := hc_iff.mpr (.inl rfl)
theorem hc_gg (h : Hc x) : Hc (gg x) := hc_iff.mpr (.inr (.inl ⟨_, rfl, h⟩))
theorem hc_ff (h : Hc x) (k : Hc y) (l : Hc z) : Hc (ff x y z) := hc_iff.mpr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl, h, k, l⟩))))
/-- f is in no label. -/
theorem ff_lab (h : Lab e) (x y z : 𝔐.N) : ¬ Emb (ff x y z) e := by
  refine strong1 (R := fun e => Lab e → ¬ Emb (ff x y z) e) (by rdd [sig_lab.ap1, sig_emb.ap2]) (fun e ih h k => ?_) e h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · exact not_atom k
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, two_ne.1 e]
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, two_ne.2 e]
theorem gx_lab (h : Lab e) (x : 𝔐.N) : ¬ Emb (gg x) e := by
  refine strong1 (R := fun e => Lab e → ¬ Emb (gg x) e) (by rdd [sig_lab.ap1, sig_emb.ap2]) (fun e ih h k => ?_) e h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · exact not_atom k
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, three_ne.1 e]
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, three_ne.2.1 e]
/-- **Only c goes into a label.** -/
theorem hc_lab (h : Hc u) (he : Lab e) (k : Emb (nv u) e) : u = cc := by
  rcases hc_iff.mp h with rfl | ⟨x, rfl, -⟩ | ⟨x, y, rfl, r, -⟩ | ⟨b, x, rfl, r, -⟩ | ⟨x, y, z, rfl, -⟩
  · rfl
  · rw [nv_gg] at k; exact absurd k (gx_lab he _)
  · rw [nv_hh] at k
    have := (emb_sub k).2.1
    rw [r, nv_ff] at this; exact absurd this (ff_lab he _ _ _)
  · rw [nv_kk] at k
    have := (emb_sub k).1
    rw [r, nv_ff] at this; exact absurd this (ff_lab he _ _ _)
  · rw [nv_ff] at k; exact absurd k (ff_lab he _ _ _)

/-! ### The map reflects -/

/-- **If nv u is embedded in nv v, then u is embedded in v**, labels compared as trees. -/
theorem nv_refl (hu : Hc u) (hv : Fk v) (h : Emb (nv u) (nv v)) : Exk u v := by
  revert hv hu h
  refine strong2 (R := fun v u => Hc u → Fk v → Emb (nv u) (nv v) → Exk u v) (by rdd [sig_hc.ap1, sig_fk.ap1, sig_emb.ap2, sig_exk.ap2, fn_nv.app1]) (fun v ih u hu hv h => ?_) v u
  by_cases uc : u = cc
  · rw [uc]; exact cc_fkk hv
  -- the root of u
  obtain ⟨j, a, b, c, eu⟩ : ∃ j a b c, nv u = node j a b c := by
    rcases hc_iff.mp hu with rfl | ⟨x, rfl, -⟩ | ⟨x, y, rfl, -⟩ | ⟨b, x, rfl, -⟩ | ⟨x, y, z, rfl, -⟩
    exacts [absurd rfl uc, ⟨_, _, _, _, nv_gg _⟩, ⟨_, _, _, _, nv_hh _ _⟩, ⟨_, _, _, _, nv_kk _ _⟩, ⟨_, _, _, _, nv_ff _ _ _⟩]
  have na (i : 𝔐.N) : ¬ Emb (nv u) (atom i) := by rw [eu]; exact not_atom
  have n10 : (1 : 𝔐.N) ≠ 0 := one_ne
  have n20 := (two_ne (𝔐 := 𝔐)).1
  have n21 := (two_ne (𝔐 := 𝔐)).2
  have n30 := (three_ne (𝔐 := 𝔐)).1
  have n31 := (three_ne (𝔐 := 𝔐)).2.1
  have n32 := (three_ne (𝔐 := 𝔐)).2.2
  rcases fk_iff.mp hv with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, hb, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [nv_cc] at h; exact absurd h (na _)
  · have lx : x < gg x := (lt_node _ _ _ _).2.2
    have hi : Emb (nv u) (nv x) → Exk u (gg x) := fun k => exk_in (.inr (.inr (ih x lx u hu a k)))
    rw [nv_gg] at h
    rcases hc_iff.mp hu with rfl | ⟨x', rfl, q⟩ | ⟨x', y', rfl, -, q⟩ | ⟨b', x', rfl, -, q⟩ | ⟨x', y', z', rfl, q⟩
    · exact absurd rfl uc
    · rw [nv_gg] at h hi na
      rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
      exacts [absurd h (na _), absurd h (na _), hi h, (exk_nn).mpr (.inr (.inl ⟨rfl, exk_atom.mpr rfl, exk_atom.mpr rfl, ih x lx _ q a h⟩))]
    · rw [nv_hh] at h hi na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h (na _), absurd h (na _), hi h, absurd h.symm n30]
    · rw [nv_kk] at h hi na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h (na _), absurd h (na _), hi h, absurd h.symm n31]
    · rw [nv_ff] at h hi na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h (na _), absurd h (na _), hi h, absurd h.symm n32]
  · obtain ⟨lx, ly, -⟩ : x < hh x y ∧ y < hh x y ∧ _ := lt_node _ _ _ _
    have h1 : Emb (nv u) (nv x) → Exk u (hh x y) := fun k => exk_in (.inl (ih x lx u hu a k))
    have h2 : Emb (nv u) (nv y) → Exk u (hh x y) := fun k => exk_in (.inr (.inl (ih y ly u hu b k)))
    rw [nv_hh] at h
    rcases hc_iff.mp hu with rfl | ⟨x', rfl, q⟩ | ⟨x', y', rfl, -, q, q'⟩ | ⟨b', x', rfl, -, q⟩ | ⟨x', y', z', rfl, q⟩
    · exact absurd rfl uc
    · rw [nv_gg] at h h1 h2 na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [h1 h, h2 h, absurd h (na _), absurd h n30]
    · rw [nv_hh] at h h1 h2 na
      rcases emb_nn.mp h with (h | h | h) | ⟨-, k, k', -⟩
      exacts [h1 h, h2 h, absurd h (na _), (exk_nn).mpr (.inr (.inl ⟨rfl, ih x lx _ q a k, ih y ly _ q' b k', exk_atom.mpr rfl⟩))]
    · rw [nv_kk] at h h1 h2 na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [h1 h, h2 h, absurd h (na _), absurd h n10]
    · rw [nv_ff] at h h1 h2 na
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [h1 h, h2 h, absurd h (na _), absurd h n20]
  · have lx : x < kk b x := (lt_node _ _ _ _).2.1
    have hi : Emb (nv u) (nv x) → Exk u (kk b x) := fun k => exk_ik (ih x lx u hu a k)
    have nl : ¬ Emb (nv u) (K b) := fun k => uc (hc_lab hu (K_lab (ex_fb hb)) k)
    rw [nv_kk] at h
    rcases hc_iff.mp hu with rfl | ⟨x', rfl, q⟩ | ⟨x', y', rfl, -, q⟩ | ⟨b', x', rfl, -, hb', q⟩ | ⟨x', y', z', rfl, q⟩
    · exact absurd rfl uc
    · rw [nv_gg] at h hi na nl
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [hi h, absurd h nl, absurd h (na _), absurd h n31]
    · rw [nv_hh] at h hi na nl
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [hi h, absurd h nl, absurd h (na _), absurd h.symm n10]
    · rw [nv_kk] at h hi na nl
      rcases emb_nn.mp h with (h | h | h) | ⟨-, k, k', -⟩
      exacts [hi h, absurd h nl, absurd h (na _), exk_n1.mpr (.inr ⟨rfl, K_refl (ex_fb hb') (ex_fb hb) k', ih x lx _ q a k, exk_atom.mpr rfl⟩)]
    · rw [nv_ff] at h hi na nl
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [hi h, absurd h nl, absurd h (na _), absurd h n21]
  · obtain ⟨lx, ly, lz⟩ : x < ff x y z ∧ y < ff x y z ∧ z < ff x y z := lt_node _ _ _ _
    have h1 : Emb (nv u) (nv x) → Exk u (ff x y z) := fun k => exk_in (.inl (ih x lx u hu a k))
    have h2 : Emb (nv u) (nv y) → Exk u (ff x y z) := fun k => exk_in (.inr (.inl (ih y ly u hu b k)))
    have h3 : Emb (nv u) (nv z) → Exk u (ff x y z) := fun k => exk_in (.inr (.inr (ih z lz u hu c k)))
    rw [nv_ff] at h
    rcases hc_iff.mp hu with rfl | ⟨x', rfl, q⟩ | ⟨x', y', rfl, -, q⟩ | ⟨b', x', rfl, -, q⟩ | ⟨x', y', z', rfl, q, q', q''⟩
    · exact absurd rfl uc
    · rw [nv_gg] at h h1 h2 h3
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [h1 h, h2 h, h3 h, absurd h n32]
    · rw [nv_hh] at h h1 h2 h3
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [h1 h, h2 h, h3 h, absurd h.symm n20]
    · rw [nv_kk] at h h1 h2 h3
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [h1 h, h2 h, h3 h, absurd h.symm n21]
    · rw [nv_ff] at h h1 h2 h3
      rcases emb_nn.mp h with (h | h | h) | ⟨-, k, k', k''⟩
      exacts [h1 h, h2 h, h3 h, (exk_nn).mpr (.inr (.inl ⟨rfl, ih x lx _ q a k, ih y ly _ q' b k', ih z lz _ q'' c k''⟩))]

/-! ### The expressions of M_ℓ -/

theorem hc_Qk (u : 𝔐.N) : Hc (Qk u) ∧ Hc (Lk u) := by
  have z : Hc (zz : 𝔐.N) := hc_gg hc_cc
  refine strong1 (R := fun u => Hc (Qk u) ∧ Hc (Lk u)) (by rdd [sig_hc.ap1, fn_Qk.app1, fn_Lk.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, Qk_seed, Lk_nil]; exact ⟨z, hc_cc⟩
  have a1 := (ih _ (t1_lt u0)).1; have a2 := (ih _ (t2_lt u0)).1; have a3 := (ih _ (t3_lt u0)).2
  refine ⟨?_, by rw [Lk_ne u0]; exact hc_ff (ih _ (ato_lt u0)).1 hc_cc (ih _ (tl_lt u0)).2⟩
  have w := hc_ff z z a3
  rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1]
  split_ifs
  · exact hc_ff a1 a2 a3
  · exact hc_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, rf_ff _ _ _, a2, hc_ff z a2 a3⟩)))
  · exact hc_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, rfl, rf_ff _ _ _, fb_lab _, w⟩))))
  · exact hc_gg w
/-- **The term in `Nt` of an expression.** -/
noncomputable def Qn (u : 𝔐.N) : 𝔐.N := nv (Qk u)
theorem fn_Qn : Fn fun v : Fin 1 → 𝔐.N => Qn (v 0) := by unfold Qn; rdd [fn_nv.app1, fn_Qk.app1]
theorem Qn_nt (u : 𝔐.N) : Nt (Qn u) := nv_nt (fk_Qk' u).1
/-- **An embedding of the terms gives u ≤ v.** -/
theorem Qn_refl (hu : Ml u) (hv : Ml v) (h : Emb (Qn u) (Qn v)) : cE u v ≠ .gt := Qk_refl hu hv (nv_refl (hc_Qk u).1 (fk_Qk' v).1 h)
end

#print axioms Qn_refl
end LogicUnity.CrossRepo.WeakBase.FinTap
