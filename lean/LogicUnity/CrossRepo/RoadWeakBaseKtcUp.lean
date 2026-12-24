import LogicUnity.CrossRepo.RoadWeakBaseKtcTree

/-!
# WEAK BASE, the case of Kruskal's theorem, part 2: from terms to recognized tapes, in every model of RCA₀

* `M t`: t is built like the tree of a legal source (a₁ occurs only in exponents). `M_sh`: the trees of legal sources are.
* `K_refl`: if the label of the exponent u is embedded in that of v, then u is embedded in v. **`D_refl`**: the same for the terms of trees.
* **`good_cov`**: if each sequence in `Nt` has a good pair, then each sequence of recognized tapes has a good pair under covering.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ktc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Trees of legal sources -/

open Classical in
theorem M_ex : ∃ T : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ t, T t ↔ t = atom (1 + 1) ∨ t = atom 0 ∨ (t = node 0 (t1 t) (t2 t) (atom 0) ∧ T (t1 t) ∧ T (t2 t)) ∨
    (t = node 1 (t1 t) (t2 t) (atom 0) ∧ T (t1 t) ∧ Ex (t2 t)) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ Emb (atom (1 + 1)) (t1 t) ∧ T (t1 t) ∧ T (t2 t) ∧ T (t3 t)) ∨
    (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ T (t3 t)) := by
  let C (T : 𝔐.N → Prop) (t : 𝔐.N) : Prop := t = atom (1 + 1) ∨ t = atom 0 ∨ (t = node 0 (t1 t) (t2 t) (atom 0) ∧ T (t1 t) ∧ T (t2 t)) ∨
    (t = node 1 (t1 t) (t2 t) (atom 0) ∧ T (t1 t) ∧ Ex (t2 t)) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ Emb (atom (1 + 1)) (t1 t) ∧ T (t1 t) ∧ T (t2 t) ∧ T (t3 t)) ∨
    (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ T (t3 t))
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if C (fun y => ent s y = 1) t then 1 else 0) (by simp only [C]; tdd [sig_ex.ap1, sig_emb.ap2])
  refine ⟨fun t => F t = 1, by rdd [hF.app1], fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  beta_reduce
  change _ ↔ C (fun y => F y = 1) t
  have k : C (fun y => ent s y = 1) t ↔ C (fun y => F y = 1) t := by
    by_cases t0 : t = 0
    · subst t0; simp [C, (node_ne _ _ _ _).symm, atom, (cons_ne _ _).symm]
    · simp only [C, val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0)]
  rw [h, ← k]
  split_ifs with c
  · exact iff_of_true rfl c
  · exact iff_of_false (fun h => one_ne h.symm) c
/-- t is built like the tree of a legal source, or of a script in it. -/
def M (t : 𝔐.N) : Prop := M_ex.choose t
theorem sig_M : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => M (v 0) := M_ex.choose_spec.1

section
variable {x y z t e u v : 𝔐.N}
theorem M_iff : M t ↔ t = atom (1 + 1) ∨ t = atom 0 ∨ (∃ x y, t = node 0 x y (atom 0) ∧ M x ∧ M y) ∨ (∃ x e, t = node 1 x e (atom 0) ∧ M x ∧ Ex e) ∨
    (∃ x y z, t = node (1 + 1) x y z ∧ Emb (atom (1 + 1)) x ∧ M x ∧ M y ∧ M z) ∨ ∃ z, t = node (1 + 1 + 1) (atom 0) (atom 0) z ∧ M z := by
  refine (M_ex.choose_spec.2 t).trans (or_congr_right (or_congr_right (or_congr ⟨fun h => ⟨_, _, h⟩, ?_⟩ (or_congr ⟨fun h => ⟨_, _, h⟩, ?_⟩ (or_congr ⟨fun h => ⟨_, _, _, h⟩, ?_⟩ ⟨fun h => ⟨_, h⟩, ?_⟩)))))
  · rintro ⟨a, b, rfl, h⟩; rw [t1_node, t2_node]; exact ⟨rfl, h⟩
  · rintro ⟨a, b, rfl, h⟩; rw [t1_node, t2_node]; exact ⟨rfl, h⟩
  · rintro ⟨a, b, c, rfl, h⟩; rw [t1_node, t2_node, t3_node]; exact ⟨rfl, h⟩
  · rintro ⟨a, rfl, h⟩; rw [t3_node]; exact ⟨rfl, h⟩

/-- The tree of a script whose letters name entries of T. -/
theorem M_sA {T : 𝔐.N} (hT : ∀ i, i < leng T → M (nth T i)) {s : 𝔐.N} (w : Skl.Ws s) (h : ∀ q, Skl.Oc q s → q < leng T) : M (sA T s) := by
  refine w.ind1 (R := fun s => (∀ q, q < s → Skl.Oc q s → q < leng T) → M (sA T s)) (by rdd [Skl.sig_oc.ap2, sig_M.ap1, fn_sA.app2]) (fun _ => ?_) (fun p h => ?_) (fun s t ws wt a b h => ?_) (fun s t ws _ a _ h => ?_) fun q _ => h q
  · rw [sA_nil]; exact M_iff.mpr (.inr (.inl rfl))
  · have := h p (Skl.p_lt_say p) (Skl.oc_say.mpr rfl)
    rw [sA_say, if_pos this]; exact hT _ this
  · rw [sA_seq]
    exact M_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, a fun q l o => h q (l.trans (Skl.pa_lt_seq _ _).1) (Skl.oc_seq.mpr (.inl o)), b fun q l o => h q (l.trans (Skl.pa_lt_seq _ _).2) (Skl.oc_seq.mpr (.inr o))⟩)))
  · rw [sA_loop]; split_ifs with c
    · exact M_iff.mpr (.inr (.inl rfl))
    · exact M_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, rfl, a fun q l o => h q (l.trans (Skl.pa_lt_loop _ _).1) (Skl.oc_loop.mpr o), ex_sA _⟩))))

/-- **The trees of legal sources.** -/
theorem M_sh {p : 𝔐.N} (h : Leg p) : M (sh p) ∧ Emb (atom (1 + 1)) (sh p) := by
  have key : ∀ x i : 𝔐.N, (Leg x → M (sh x) ∧ Emb (atom (1 + 1)) (sh x)) ∧ leng (shl x) = leng x ∧ (i < leng x → Leg (nth x i) → M (nth (shl x) i)) := by
    refine strong2 (R := fun x i => (Leg x → M (sh x) ∧ Emb (atom (1 + 1)) (sh x)) ∧ leng (shl x) = leng x ∧ (i < leng x → Leg (nth x i) → M (nth (shl x) i)))
      (by unfold atom; tdd [sig_leg.ap1, sig_M.ap1, sig_emb.ap2, fn_sh.app1, fn_shl.app1, fn_leng.app1, fn_nth.app2]) fun x ih i => ⟨fun h => ?_, ?_⟩
    · rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -, l4⟩
      · rw [sh_seed]; exact ⟨M_iff.mpr (.inl rfl), emb_atom.mpr rfl⟩
      · have x0 : x ≠ 0 := by rw [e]; exact cons_ne _ _
        obtain ⟨a, b⟩ := (ih _ (tl_lt x0) 0).1 l
        rw [e, sh_rai]; exact ⟨M_iff.mpr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, a⟩))))), emb_in (.inr (.inr b))⟩
      · have x0 : x ≠ 0 := by rw [e]; exact cons_ne _ _
        obtain ⟨k1, k2, k3, -⟩ := mp_lt x0
        obtain ⟨a, b⟩ := (ih _ k1 0).1 l1
        have c := ((ih _ k2 0).1 l2).1
        have d (i : 𝔐.N) := (ih _ k3 i).2
        rw [e, sh_mov]
        refine ⟨M_iff.mpr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, b, a, c, M_sA (fun i hi => ?_) (Skl.ws_rd _ _) fun q o => ?_⟩))))), emb_in (.inl b)⟩
        · rw [(d i).1] at hi; exact (d i).2 hi (l3 i hi)
        · rw [(d 0).1]; exact Skl.oc_rd_lt l4 o
    · by_cases x0 : x = 0
      · subst x0; rw [shl_nil]; exact ⟨rfl, fun h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
      · rw [shl_ne x0, leng_cons, leng_ne x0, (ih _ (tl_lt x0) 0).2.1]
        refine ⟨rfl, fun hi l => ?_⟩
        rcases zero_or_succ i with rfl | ⟨j, rfl⟩
        · rw [nth_zero]; rw [nth_def, if_neg x0, if_pos rfl] at l; exact ((ih _ (hd_lt x0) 0).1 l).1
        · rw [nth_succ]; rw [nth_ne x0] at l; exact (ih _ (tl_lt x0) j).2.2 (lt_of_add_lt_add_right hi) l
  exact (key p 0).1 h

/-! ### Exponents -/

/-- A live exponent contains a₁. -/
theorem live_a1 (h : Ex e) (l : lT e ≠ 0) : Emb (atom 1) e := by
  refine strong1 (R := fun e => Ex e → lT e ≠ 0 → Emb (atom 1) e) (by simp only [ne_eq]; unfold atom; tdd [sig_ex.ap1, fn_lT.app1, sig_emb.ap2]) (fun e ih h l => ?_) e h l
  rcases ex_iff.mp h with rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, k3⟩
  · exact absurd (by rw [lT_def, kn_a0]) l
  · exact emb_atom.mpr rfl
  · rw [lT_def, kn_n0, t1_node, t2_node] at l
    by_cases c : lT a = 0
    · rw [if_pos c] at l; exact emb_in (.inr (.inl (ih _ (lt_node _ _ _ _).2.1 k2 l)))
    · exact emb_in (.inl (ih _ (lt_node _ _ _ _).1 k1 c))
  · exact emb_in (.inl (ih _ (lt_node _ _ _ _).1 k1 k3))
/-- The value of K is not c. -/
theorem K_ne (h : Ex e) : ¬ Emb (K e) cc := by
  rcases ex_iff.mp h with rfl | rfl | ⟨a, b, rfl, -⟩ | ⟨a, b, rfl, -⟩
  · rw [K_a0]; exact not_atom
  · rw [K_a1]; exact not_atom
  · rw [K_n0]; exact not_atom
  · rw [K_n1]; exact not_atom
theorem n01 : ¬ (0 : 𝔐.N) = 1 := lab_ne.1
/-- **The labels of exponents make no false embedding.** -/
theorem K_refl (hu : Ex u) (hv : Ex v) (h : Emb (K u) (K v)) : Emb u v := by
  have key : ∀ v u : 𝔐.N, Ex v → Ex u → Emb (K u) (K v) → Emb u v := by
    refine strong2 (by rdd [sig_ex.ap1, sig_emb.ap2, fn_K.app1]) fun v ih u hv hu h => ?_
    rcases ex_iff.mp hv with rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, k3⟩
    · rw [K_a0, hh] at h
      rcases ex_iff.mp hu with rfl | rfl | ⟨a, b, rfl, l1, l2⟩ | ⟨a, b, rfl, l1, l2, l3⟩
      · exact emb_atom.mpr rfl
      · rw [K_a1, kk, emb_nn] at h
        rcases h with (h | h | h) | h
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.1.symm n01]
      · rw [K_n0, hh, emb_nn] at h
        rcases h with (h | h | h) | h
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.2.1 (K_ne l1)]
      · rw [K_n1, kk, emb_nn] at h
        rcases h with (h | h | h) | h
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.1.symm n01]
    · rw [K_a1, kk] at h
      rcases ex_iff.mp hu with rfl | rfl | ⟨a, b, rfl, l1, l2⟩ | ⟨a, b, rfl, l1, l2, l3⟩
      · rw [K_a0, hh, emb_nn] at h
        rcases h with (h | h | h) | h
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.1 n01]
      · exact emb_atom.mpr rfl
      · rw [K_n0, hh, emb_nn] at h
        rcases h with (h | h | h) | h
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.1 n01]
      · rw [K_n1, kk, emb_nn] at h
        rcases h with (h | h | h) | h
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.2.1 (K_ne l1)]
    · obtain ⟨la, lb, -⟩ := lt_node 0 a b (atom 0)
      rw [K_n0, hh, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, -⟩
      · exact emb_in (.inl (ih _ la _ k1 hu h))
      · exact emb_in (.inr (.inl (ih _ lb _ k2 hu h)))
      · exact absurd h (K_ne hu)
      · rcases ex_iff.mp hu with rfl | rfl | ⟨a', b', rfl, l1, l2⟩ | ⟨a', b', rfl, l1, l2, l3⟩
        · exact emb_in (.inr (.inr (emb_atom.mpr rfl)))
        · rw [K_a1, kk, node_inj] at e; exact absurd e.1.symm n01
        · rw [K_n0, hh, node_inj] at e
          obtain ⟨-, rfl, rfl, -⟩ := e
          exact emb_nn.mpr (.inr ⟨rfl, ih _ la _ k1 l1 h1, ih _ lb _ k2 l2 h2, emb_atom.mpr rfl⟩)
        · rw [K_n1, kk, node_inj] at e; exact absurd e.1.symm n01
    · obtain ⟨la, lb, -⟩ := lt_node 1 a b (atom 0)
      rw [K_n1, kk, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, -⟩
      · exact emb_in (.inl (ih _ la _ k1 hu h))
      · exact emb_in (.inr (.inl (ih _ lb _ k2 hu h)))
      · exact absurd h (K_ne hu)
      · rcases ex_iff.mp hu with rfl | rfl | ⟨a', b', rfl, l1, l2⟩ | ⟨a', b', rfl, l1, l2, l3⟩
        · exact emb_in (.inr (.inr (emb_atom.mpr rfl)))
        · exact emb_in (.inl (live_a1 k1 k3))
        · rw [K_n0, hh, node_inj] at e; exact absurd e.1 n01
        · rw [K_n1, kk, node_inj] at e
          obtain ⟨-, rfl, rfl, -⟩ := e
          exact emb_nn.mpr (.inr ⟨rfl, ih _ la _ k1 l1 h1, ih _ lb _ k2 l2 h2, emb_atom.mpr rfl⟩)
  exact key v u hv hu h

/-! ### Trees -/

/-- The term of a tree is in the class `Nt`. -/
theorem D_nt (h : M t) : Nt (D t) := by
  refine strong1 (R := fun t => M t → Nt (D t)) (by rdd [sig_M.ap1, sig_nt.ap1, fn_D.app1]) (fun t ih h => ?_) t h
  rcases M_iff.mp h with rfl | rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, e, rfl, a, b⟩ | ⟨x, y, z, rfl, -, a, b, c⟩ | ⟨z, rfl, a⟩
  · rw [D_a2]; exact nt_ff.mpr ⟨nt_cc, nt_cc, nt_cc⟩
  · rw [D_a0]; exact nt_gg.mpr nt_cc
  · rw [D_n0]; exact nt_hh.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b⟩
  · rw [D_n1]; exact nt_kk.mpr ⟨ih _ (lt_node _ _ _ _).1 a, K_lab b⟩
  · rw [D_n2]; exact nt_ff.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, ih _ (lt_node _ _ _ _).2.2 c⟩
  · rw [D_n3]; exact nt_gg.mpr (ih _ (lt_node _ _ _ _).2.2 a)
/-- A value of D is a node. -/
theorem D_node (h : M t) : ∃ j x y z, D t = node j x y z := by
  rcases M_iff.mp h with rfl | rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, e, rfl, a, b⟩ | ⟨x, y, z, rfl, -, a, b, c⟩ | ⟨z, rfl, a⟩
  · rw [D_a2]; exact ⟨_, _, _, _, rfl⟩
  · rw [D_a0]; exact ⟨_, _, _, _, rfl⟩
  · rw [D_n0]; exact ⟨_, _, _, _, rfl⟩
  · rw [D_n1]; exact ⟨_, _, _, _, rfl⟩
  · rw [D_n2]; exact ⟨_, _, _, _, rfl⟩
  · rw [D_n3]; exact ⟨_, _, _, _, rfl⟩
theorem D_ne (h : M t) : ¬ Emb (D t) cc := by obtain ⟨j, x, y, z, e⟩ := D_node h; rw [e]; exact not_atom
/-- The term of a tree is not embedded in a label. -/
theorem D_lab (hu : M u) (he : Lab e) : ¬ Emb (D u) e := by
  obtain ⟨-, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  refine strong2 (R := fun e u => Lab e → M u → ¬ Emb (D u) e) (by rdd [sig_lab.ap1, sig_M.ap1, sig_emb.ap2, fn_D.app1]) (fun e ih u he hu h => ?_) e u he hu
  rcases lab_cases he with rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2⟩
  · exact D_ne hu h
  all_goals
    have la := ih a (lt_node _ _ _ _).1 
    have lb := ih b (lt_node _ _ _ _).2.1
    rcases emb_node.mp h with h | h | h | ⟨x', y', z', e, h1, -, -⟩
    · exact la _ k1 hu h
    · exact lb _ k2 hu h
    · exact D_ne hu h
    rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, e, rfl, a, b⟩ | ⟨x, y, z, rfl, -, a, b, c⟩ | ⟨z, rfl, a⟩
  · rw [D_a2, ff, node_inj] at e; exact n2 e.1.symm
  · rw [D_a0, gg, node_inj] at e; exact n3 e.1.symm
  · rw [D_n0, hh, node_inj] at e; rw [← e.2.1] at h1; exact la _ k1 a h1
  · rw [D_n1, kk, node_inj] at e; exact n01 e.1.symm
  · rw [D_n2, ff, node_inj] at e; exact n2 e.1.symm
  · rw [D_n3, gg, node_inj] at e; exact n3 e.1.symm
  · rw [D_a2, ff, node_inj] at e; exact n4 e.1.symm
  · rw [D_a0, gg, node_inj] at e; exact n5 e.1.symm
  · rw [D_n0, hh, node_inj] at e; exact n01 e.1
  · rw [D_n1, kk, node_inj] at e; rw [← e.2.1] at h1; exact la _ k1 a h1
  · rw [D_n2, ff, node_inj] at e; exact n4 e.1.symm
  · rw [D_n3, gg, node_inj] at e; exact n5 e.1.symm
/-- **The terms of trees make no false embedding.** -/
theorem D_refl (hu : M u) (hv : M v) (h : Emb (D u) (D v)) : Emb u v := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  have key : ∀ v u : 𝔐.N, M v → M u → Emb (D u) (D v) → Emb u v := by
    refine strong2 (by rdd [sig_M.ap1, sig_emb.ap2, fn_D.app1]) fun v ih u hv hu h => ?_
    rcases M_iff.mp hv with rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, c, rfl, k0, k1, k2, k3⟩ | ⟨c, rfl, k3⟩
    · -- the seed
      rw [D_a2, ff, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, h3⟩
      · exact absurd h (D_ne hu)
      · exact absurd h (D_ne hu)
      · exact absurd h (D_ne hu)
      rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, e, rfl, a, b⟩ | ⟨x, y, z, rfl, -, a, b, c⟩ | ⟨z, rfl, a⟩
      · exact emb_atom.mpr rfl
      · rw [D_a0, gg, node_inj] at e; exact absurd e.1.symm n6
      · rw [D_n0, hh, node_inj] at e; exact absurd e.1 n2
      · rw [D_n1, kk, node_inj] at e; exact absurd e.1 n4
      · rw [D_n2, ff, node_inj] at e; rw [← e.2.1] at h1; exact absurd h1 (D_ne a)
      · rw [D_n3, gg, node_inj] at e; exact absurd e.1.symm n6
    · -- nil
      rw [D_a0, gg, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, h3⟩
      · exact absurd h (D_ne hu)
      · exact absurd h (D_ne hu)
      · exact absurd h (D_ne hu)
      rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, e, rfl, a, b⟩ | ⟨x, y, z, rfl, -, a, b, c⟩ | ⟨z, rfl, a⟩
      · rw [D_a2, ff, node_inj] at e; exact absurd e.1 n6
      · exact emb_atom.mpr rfl
      · rw [D_n0, hh, node_inj] at e; exact absurd e.1 n3
      · rw [D_n1, kk, node_inj] at e; exact absurd e.1 n5
      · rw [D_n2, ff, node_inj] at e; exact absurd e.1 n6
      · rw [D_n3, gg, node_inj] at e; rw [← e.2.2.2] at h3; exact absurd h3 (D_ne a)
    · -- a sum
      obtain ⟨la, lb, -⟩ := lt_node 0 a b (atom 0)
      rw [D_n0, hh, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, h3⟩
      · exact emb_in (.inl (ih _ la _ k1 hu h))
      · exact emb_in (.inr (.inl (ih _ lb _ k2 hu h)))
      · exact absurd h (D_ne hu)
      rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a', b'⟩ | ⟨x, e, rfl, a', b'⟩ | ⟨x, y, z, rfl, -, a', b', c'⟩ | ⟨z, rfl, a'⟩
      · rw [D_a2, ff, node_inj] at e; exact absurd e.1.symm n2
      · exact emb_in (.inr (.inr (emb_atom.mpr rfl)))
      · rw [D_n0, hh, node_inj] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        exact emb_nn.mpr (.inr ⟨rfl, ih _ la _ k1 a' h1, ih _ lb _ k2 b' h2, emb_atom.mpr rfl⟩)
      · rw [D_n1, kk, node_inj] at e; exact absurd e.1.symm n1
      · rw [D_n2, ff, node_inj] at e; exact absurd e.1.symm n2
      · rw [D_n3, gg, node_inj] at e; exact absurd e.1.symm n3
    · -- a power
      obtain ⟨la, lb, -⟩ := lt_node 1 a b (atom 0)
      rw [D_n1, kk, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, h3⟩
      · exact emb_in (.inl (ih _ la _ k1 hu h))
      · exact absurd h (D_lab hu (K_lab k2))
      · exact absurd h (D_ne hu)
      rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a', b'⟩ | ⟨x, e, rfl, a', b'⟩ | ⟨x, y, z, rfl, -, a', b', c'⟩ | ⟨z, rfl, a'⟩
      · rw [D_a2, ff, node_inj] at e; exact absurd e.1.symm n4
      · exact emb_in (.inr (.inr (emb_atom.mpr rfl)))
      · rw [D_n0, hh, node_inj] at e; exact absurd e.1 n1
      · rw [D_n1, kk, node_inj] at e
        obtain ⟨-, rfl, rfl, -⟩ := e
        exact emb_nn.mpr (.inr ⟨rfl, ih _ la _ k1 a' h1, K_refl b' k2 h2, emb_atom.mpr rfl⟩)
      · rw [D_n2, ff, node_inj] at e; exact absurd e.1.symm n4
      · rw [D_n3, gg, node_inj] at e; exact absurd e.1.symm n5
    · -- a move
      obtain ⟨la, lb, lc⟩ := lt_node (1 + 1) a b c
      rw [D_n2, ff, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, h3⟩
      · exact emb_in (.inl (ih _ la _ k1 hu h))
      · exact emb_in (.inr (.inl (ih _ lb _ k2 hu h)))
      · exact emb_in (.inr (.inr (ih _ lc _ k3 hu h)))
      rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a', b'⟩ | ⟨x, e, rfl, a', b'⟩ | ⟨x, y, z, rfl, -, a', b', c'⟩ | ⟨z, rfl, a'⟩
      · exact emb_in (.inl k0)
      · rw [D_a0, gg, node_inj] at e; exact absurd e.1.symm n6
      · rw [D_n0, hh, node_inj] at e; exact absurd e.1 n2
      · rw [D_n1, kk, node_inj] at e; exact absurd e.1 n4
      · rw [D_n2, ff, node_inj] at e
        obtain ⟨-, rfl, rfl, rfl⟩ := e
        exact emb_nn.mpr (.inr ⟨rfl, ih _ la _ k1 a' h1, ih _ lb _ k2 b' h2, ih _ lc _ k3 c' h3⟩)
      · rw [D_n3, gg, node_inj] at e; exact absurd e.1.symm n6
    · -- a raise
      obtain ⟨-, -, lc⟩ := lt_node (1 + 1 + 1) (atom 0) (atom 0) c
      rw [D_n3, gg, emb_node] at h
      rcases h with h | h | h | ⟨x', y', z', e, h1, h2, h3⟩
      · exact absurd h (D_ne hu)
      · exact absurd h (D_ne hu)
      · exact emb_in (.inr (.inr (ih _ lc _ k3 hu h)))
      rcases M_iff.mp hu with rfl | rfl | ⟨x, y, rfl, a', b'⟩ | ⟨x, e, rfl, a', b'⟩ | ⟨x, y, z, rfl, -, a', b', c'⟩ | ⟨z, rfl, a'⟩
      · rw [D_a2, ff, node_inj] at e; exact absurd e.1 n6
      · exact emb_in (.inl (emb_atom.mpr rfl))
      · rw [D_n0, hh, node_inj] at e; exact absurd e.1 n3
      · rw [D_n1, kk, node_inj] at e; exact absurd e.1 n5
      · rw [D_n2, ff, node_inj] at e; exact absurd e.1 n6
      · rw [D_n3, gg, node_inj] at e
        obtain ⟨-, -, -, rfl⟩ := e
        exact emb_nn.mpr (.inr ⟨rfl, emb_atom.mpr rfl, emb_atom.mpr rfl, ih _ lc _ k3 a' h3⟩)
  exact key v u hv hu h
end

/-! ### Tapes -/

/-- **If each sequence in `Nt` has a good pair, then each sequence of recognized tapes has a good pair under covering**, in every model of RCA₀. -/
theorem good_cov (w : GoodPairs {t : 𝔐.N | Nt t} Emb) : GoodPairs {U : 𝔐.N | Rcg U} Cov := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun U => D (sh (srcT U))) (by rdd [fn_D.app1, fn_sh.app1, fn_srcT.app1])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {U : 𝔐.N | Rcg U}) (fun U _ => by rw [v]; exact D_nt (M_sh (srcT_leg U)).1) F f dom
  rw [v, v] at e
  exact ⟨i, j, l, dom i, dom j, D_refl (M_sh (srcT_leg _)).1 (M_sh (srcT_leg _)).1 e⟩

end LogicUnity.CrossRepo.WeakBase.Ktc
