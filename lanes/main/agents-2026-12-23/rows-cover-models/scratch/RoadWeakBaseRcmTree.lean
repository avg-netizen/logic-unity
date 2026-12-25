import LogicUnity.CrossRepo.RoadWeakBaseRcoCov

/-!
# WEAK BASE, covering by the rows, part 1: the tree of an expression, and its value, in every model of RCA₀

* `lam x`: the tree of a notation, `th i u`, `tc i s`: the trees of an expression and of a sum at the stage i. A node 2 is a piece, 1 a kid, 0 a link; its branches are the content and the next sibling. `ups t r`: r raises.
* `emb_value`: **an embedding `th 0 x ⊴ th 0 y` excludes y < x.** The proof changes these trees by `gt` into trees for which `emb_mono` is proved.
* `mo`: a tactic for linear statements on the numbers of a model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Linear arithmetic -/

theorem lt_s {a b : 𝔐.N} : a < b ↔ a + 1 ≤ b := (succ_le _ _).symm
theorem ad_l (a b : 𝔐.N) : (0 : 𝔐.N) ≤ a ∧ (0 : 𝔐.N) ≤ b := ⟨_root_.zero_le, _root_.zero_le⟩
grind_pattern ad_l => a + b
theorem o_ps : (0 : 𝔐.N) < 1 := lt_of_le_of_ne _root_.zero_le (fun h => succ_ne_zero (0 : 𝔐.N) (by rw [_root_.zero_add]; exact h.symm))
macro "mo" : tactic => `(tactic| (by_contra hxx; (try simp only [nu, ne_eq, not_lt, not_le, lt_s, _root_.zero_add, mul_add, mul_one] at *); have hoo := o_ps (𝔐 := ‹Model›); generalize (1 : Model.N _) = uu at *; grind))

section
variable {i j k m n o p q r s t e f x y z a b c : 𝔐.N}

/-! ### The trees -/

open Classical in
theorem itl_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ p k, F p k = if k = 0 then snd p else node 0 (fst p) (F p (pd k)) (atom 0) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p k s => if k = 0 then snd p else node 0 (fst p) (ent s (pair p (pd k))) (atom 0)) (by tdd)
  refine ⟨F, hF, fun p k => ?_⟩
  obtain ⟨s, h, val⟩ := e p k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- k links with the content E, then R. -/
noncomputable def itl (E R k : 𝔐.N) : 𝔐.N := itl_ex.choose (pair E R) k
theorem fn_itl : Fn fun v : Fin 3 → 𝔐.N => itl (v 0) (v 1) (v 2) := (itl_ex (𝔐 := 𝔐)).choose_spec.1.app2 (by rdd) (.var 2)
@[simp] theorem itl_zero (E R : 𝔐.N) : itl E R 0 = R := by rw [itl, itl_ex.choose_spec.2, if_pos rfl, snd_pair]
@[simp] theorem itl_succ (E R k : 𝔐.N) : itl E R (k + 1) = node 0 E (itl E R k) (atom 0) := by rw [itl, itl_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ, fst_pair]; rfl

open Classical in
theorem lam_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then atom 0 else itl (F (ex x)) (F (re x)) (co x + 1) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then atom 0 else itl (ent s (ex x)) (ent s (re x)) (co x + 1)) (by tdd [Fn.ex, Fn.co, Fn.re, fn_itl.app3])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (ex_lt h), val _ (re_lt h)]
/-- **The tree of a notation.** -/
noncomputable def lam (x : 𝔐.N) : 𝔐.N := lam_ex.choose x
theorem fn_lam : Fn fun v : Fin 1 → 𝔐.N => lam (v 0) := lam_ex.choose_spec.1
@[simp] theorem lam_zero : lam (0 : 𝔐.N) = atom 0 := by rw [lam, lam_ex.choose_spec.2, if_pos rfl]
@[simp] theorem lam_om (e k r : 𝔐.N) : lam (om e k r) = itl (lam e) (lam r) (k + 1) := by rw [lam, lam_ex.choose_spec.2, if_neg (om_ne _ _ _), ex_om, co_om, re_om]; rfl

open Classical in
theorem ups_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ t k, F t k = if k = 0 then t else node (1 + 1 + 1) (atom 0) (atom 0) (F t (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t k s => if k = 0 then t else node (1 + 1 + 1) (atom 0) (atom 0) (ent s (pair t (pd k)))) (by tdd)
  refine ⟨F, hF, fun p k => ?_⟩
  obtain ⟨s, h, val⟩ := e p k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- r raises in front of t. -/
noncomputable def ups (t r : 𝔐.N) : 𝔐.N := ups_ex.choose t r
theorem fn_ups : Fn fun v : Fin 2 → 𝔐.N => ups (v 0) (v 1) := ups_ex.choose_spec.1
@[simp] theorem ups_zero (t : 𝔐.N) : ups t 0 = t := by rw [ups, ups_ex.choose_spec.2, if_pos rfl]
@[simp] theorem ups_succ (t k : 𝔐.N) : ups t (k + 1) = node (1 + 1 + 1) (atom 0) (atom 0) (ups t k) := by rw [ups, ups_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

open Classical in
theorem th_ex : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    (∀ i u, C i u = if u = 0 then atom (1 + 1) else ups (node (1 + 1) (C (hd u) (t1 u)) (C (hd u) (t2 u)) (L (hd u) (t3 u))) (mns (hd u) i)) ∧
    ∀ i s, L i s = if s = 0 then atom 0 else node 1 (C i (ato s)) (lam (xp s)) (L i (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun _ i u s => pair
      (if u = 0 then atom (1 + 1) else ups (node (1 + 1) (fst (ent s (pair 0 (pair (hd u) (t1 u))))) (fst (ent s (pair 0 (pair (hd u) (t2 u))))) (snd (ent s (pair 0 (pair (hd u) (t3 u)))))) (mns (hd u) i))
      (if u = 0 then atom 0 else node 1 (fst (ent s (pair 0 (pair i (ato u))))) (lam (xp u)) (snd (ent s (pair 0 (pair i (tl u)))))))
    (by tdd [Fn.xp, Fn.ato, fn_ups.app2, fn_mns.app2, fn_lam.app1])
  refine ⟨fun i u => fst (F 0 i u), fun i u => snd (F 0 i u), by rdd [hF.app3], by rdd [hF.app3], fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨s, h, val⟩ := e 0 i u
    beta_reduce; rw [h, fst_pair]
    split_ifs with h
    · rfl
    · have l : hd u ≤ i + u := (hd_le u).trans le_add_self
      rw [val _ _ l (t1_lt h), val _ _ l (t2_lt h), val _ _ l (t3_lt h)]
  · obtain ⟨s, h, val⟩ := e 0 i u
    beta_reduce; rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ _ le_self_add (ato_lt h), val _ _ le_self_add (tl_lt h)]
/-- **The tree of an expression u at the stage i**, and the tree of a sum. -/
noncomputable def th (i u : 𝔐.N) : 𝔐.N := th_ex.choose i u
noncomputable def tc (i s : 𝔐.N) : 𝔐.N := th_ex.choose_spec.choose i s
theorem fn_th : Fn fun v : Fin 2 → 𝔐.N => th (v 0) (v 1) := th_ex.choose_spec.choose_spec.1
theorem fn_tc : Fn fun v : Fin 2 → 𝔐.N => tc (v 0) (v 1) := th_ex.choose_spec.choose_spec.2.1
theorem th_ne (h : r ≠ 0) (i : 𝔐.N) : th i r = ups (node (1 + 1) (th (hd r) (t1 r)) (th (hd r) (t2 r)) (tc (hd r) (t3 r))) (mns (hd r) i) := (th_ex.choose_spec.choose_spec.2.2.1 i r).trans (if_neg h)
theorem tc_ne (h : s ≠ 0) (i : 𝔐.N) : tc i s = node 1 (th i (ato s)) (lam (xp s)) (tc i (tl s)) := (th_ex.choose_spec.choose_spec.2.2.2 i s).trans (if_neg h)
@[simp] theorem th_seed (i : 𝔐.N) : th i 0 = atom (1 + 1) := (th_ex.choose_spec.choose_spec.2.2.1 i 0).trans (if_pos rfl)
@[simp] theorem tc_nil (i : 𝔐.N) : tc i 0 = atom 0 := (th_ex.choose_spec.choose_spec.2.2.2 i 0).trans (if_pos rfl)
theorem th_mv (i j a b s : 𝔐.N) : th i (mv j a b s) = ups (node (1 + 1) (th j a) (th j b) (tc j s)) (mns j i) := by rw [th_ne (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]
theorem tc_tm (i u e s : 𝔐.N) : tc i (tm (u + 1) e s) = node 1 (th i u) (lam e) (tc i s) := by rw [tc_ne (tm_ne _ _ _), ato_tm, xp_tm, tl_tm, pd_succ]

/-! ### They are trees with four constants and four labels -/

theorem itl_tr (hE : Tr sig4 sig4 x) (hR : Tr sig4 sig4 y) (k : 𝔐.N) : Tr sig4 sig4 (itl x y k) := by
  obtain ⟨a0, -⟩ := lt_sig4 (𝔐 := 𝔐)
  refine strong1 (R := fun k => Tr sig4 sig4 (itl x y k)) (by rdd [sig_tr.ap1, fn_itl.app3]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [itl_zero]
  · rw [itl_succ]; exact tr_node.mpr ⟨a0, hE, ih _ (lt_succ_self _), tr_atom.mpr a0⟩
theorem ups_tr (hx : Tr sig4 sig4 x) (k : 𝔐.N) : Tr sig4 sig4 (ups x k) := by
  obtain ⟨a0, a1, a2, a3⟩ := lt_sig4 (𝔐 := 𝔐)
  refine strong1 (R := fun k => Tr sig4 sig4 (ups x k)) (by rdd [sig_tr.ap1, fn_ups.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rwa [ups_zero]
  · rw [ups_succ]; exact tr_node.mpr ⟨a3, tr_atom.mpr a0, tr_atom.mpr a0, ih _ (lt_succ_self _)⟩
theorem lam_ne (h : x ≠ 0) : lam x = itl (lam (ex x)) (lam (re x)) (co x + 1) := (lam_ex.choose_spec.2 x).trans (if_neg h)
theorem lam_tr (x : 𝔐.N) : Tr sig4 sig4 (lam x) := by
  refine strong1 (R := fun x => Tr sig4 sig4 (lam x)) (by rdd [sig_tr.ap1, fn_lam.app1]) (fun x ih => ?_) x
  by_cases x0 : x = 0
  · rw [x0, lam_zero]; exact tr_atom.mpr lt_sig4.1
  · rw [lam_ne x0]; exact itl_tr (ih _ (ex_lt x0)) (ih _ (re_lt x0)) _
theorem th_tr (u i : 𝔐.N) : Tr sig4 sig4 (th i u) ∧ Tr sig4 sig4 (tc i u) := by
  obtain ⟨a0, a1, a2, a3⟩ := lt_sig4 (𝔐 := 𝔐)
  refine strong2 (R := fun u i => Tr sig4 sig4 (th i u) ∧ Tr sig4 sig4 (tc i u)) (by rdd [sig_tr.ap1, fn_th.app2, fn_tc.app2]) (fun u ih i => ?_) u i
  by_cases u0 : u = 0
  · rw [u0, th_seed, tc_nil]; exact ⟨tr_atom.mpr a2, tr_atom.mpr a0⟩
  · rw [th_ne u0, tc_ne u0]
    exact ⟨ups_tr (tr_node.mpr ⟨a2, (ih _ (t1_lt u0) _).1, (ih _ (t2_lt u0) _).1, (ih _ (t3_lt u0) _).2⟩) _, tr_node.mpr ⟨a1, (ih _ (ato_lt u0) _).1, lam_tr _, (ih _ (tl_lt u0) _).2⟩⟩

/-! ### The change -/

open Classical in
theorem gt_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 ∨ hd x = 0 then x else
    if lb x = 0 then node 0 (node 1 (atom 1) (F (t1 x)) (F (t3 x))) (F (t2 x)) (atom 0) else if lb x = 1 then node 0 (node 1 (F (t1 x)) (F (t2 x)) (atom 0)) (F (t3 x)) (atom 0) else node (lb x) (F (t1 x)) (F (t2 x)) (F (t3 x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 ∨ hd x = 0 then x else
    if lb x = 0 then node 0 (node 1 (atom 1) (ent s (t1 x)) (ent s (t3 x))) (ent s (t2 x)) (atom 0) else if lb x = 1 then node 0 (node 1 (ent s (t1 x)) (ent s (t2 x)) (atom 0)) (ent s (t3 x)) (atom 0) else node (lb x) (ent s (t1 x)) (ent s (t2 x)) (ent s (t3 x))) (by tdd)
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases h : x = 0 ∨ hd x = 0
  · rw [if_pos h, if_pos h]
  · have x0 : x ≠ 0 := fun k => h (.inl k)
    rw [if_neg h, if_neg h, val _ (t1_lt x0), val _ (t2_lt x0), val _ (t3_lt x0)]
/-- A kid and a link as a product and a sum. -/
noncomputable def gt (x : 𝔐.N) : 𝔐.N := gt_ex.choose x
theorem fn_gt : Fn fun v : Fin 1 → 𝔐.N => gt (v 0) := gt_ex.choose_spec.1
open Classical in
theorem gt_node (j a b c : 𝔐.N) : gt (node j a b c) = if j = 0 then node 0 (node 1 (atom 1) (gt a) (gt c)) (gt b) (atom 0) else if j = 1 then node 0 (node 1 (gt a) (gt b) (atom 0)) (gt c) (atom 0) else node j (gt a) (gt b) (gt c) := by
  rw [gt, gt_ex.choose_spec.2, if_neg (by rw [hd_node, not_or]; exact ⟨node_ne _ _ _ _, succ_ne_zero _⟩), lb_node, t1_node, t2_node, t3_node]; rfl
@[simp] theorem gt_atom (i : 𝔐.N) : gt (atom i) = atom i := by rw [gt, gt_ex.choose_spec.2, if_pos (.inr (hd_atom _))]
@[simp] theorem gt_n0 (a b c : 𝔐.N) : gt (node 0 a b c) = node 0 (node 1 (atom 1) (gt a) (gt c)) (gt b) (atom 0) := by rw [gt_node, if_pos rfl]
@[simp] theorem gt_n1 (a b c : 𝔐.N) : gt (node 1 a b c) = node 0 (node 1 (gt a) (gt b) (atom 0)) (gt c) (atom 0) := by rw [gt_node, if_neg one_ne, if_pos rfl]
@[simp] theorem gt_n2 (a b c : 𝔐.N) : gt (node (1 + 1) a b c) = node (1 + 1) (gt a) (gt b) (gt c) := by rw [gt_node, if_neg two_ne.1, if_neg two_ne.2]
@[simp] theorem gt_n3 (a b c : 𝔐.N) : gt (node (1 + 1 + 1) a b c) = node (1 + 1 + 1) (gt a) (gt b) (gt c) := by rw [gt_node, if_neg three_ne.1, if_neg three_ne.2.1]

theorem emb_l {j : 𝔐.N} (h : Emb s x ∨ Emb s y ∨ Emb s z) : Emb s (node j x y z) := emb_node.mpr (by tauto)
theorem emb_c {j : 𝔐.N} (h : Emb a x) (h' : Emb b y) (h'' : Emb c z) : Emb (node j a b c) (node j x y z) := emb_node.mpr (.inr (.inr (.inr ⟨_, _, _, rfl, h, h', h''⟩)))
theorem emb_a (i : 𝔐.N) : Emb (atom i) (atom i) := emb_atom.mpr rfl
/-- **The change keeps embeddings.** -/
theorem emb_gt (P Q : 𝔐.N) (ht : Tr P Q t) (h : Emb s t) : Emb (gt s) (gt t) := by
  refine strong2 (R := fun t s => Tr P Q t → Emb s t → Emb (gt s) (gt t)) (by rdd [sig_tr.ap1, sig_emb.ap2, fn_gt.app1]) (fun t ih s ht h => ?_) t s ht h
  rcases tr_cases ht with ⟨i, -, rfl⟩ | ⟨j, x, y, z, -, hx, hy, hz, rfl⟩
  · rw [emb_atom.mp h]; simpa using emb_a i
  obtain ⟨lx, ly, lz⟩ := lt_node j x y z
  rw [gt_node j x y z]
  rcases emb_node.mp h with h | h | h | ⟨a, b, c, rfl, h1, h2, h3⟩
  · have := ih x lx s hx h
    split_ifs
    · exact emb_l (.inl (emb_l (.inr (.inl this))))
    · exact emb_l (.inl (emb_l (.inl this)))
    · exact emb_l (.inl this)
  · have := ih y ly s hy h
    split_ifs
    · exact emb_l (.inr (.inl this))
    · exact emb_l (.inl (emb_l (.inr (.inl this))))
    · exact emb_l (.inr (.inl this))
  · have := ih z lz s hz h
    split_ifs
    · exact emb_l (.inl (emb_l (.inr (.inr this))))
    · exact emb_l (.inr (.inl this))
    · exact emb_l (.inr (.inr this))
  · have a1 := ih x lx a hx h1; have a2 := ih y ly b hy h2; have a3 := ih z lz c hz h3
    rw [gt_node j a b c]
    split_ifs
    · exact emb_c (emb_c (emb_a _) a1 a3) a2 (emb_a _)
    · exact emb_c (emb_c a1 a2 (emb_a _)) a3 (emb_a _)
    · exact emb_c a1 a2 a3

/-! ### Its value -/

theorem ad_one (e x : 𝔐.N) : ad (mp (om 0 0 0) e) x = ins e 0 x := by
  have : mp (om 0 0 0) e = om e 0 0 := by
    rw [mp, if_neg (om_ne _ _ _)]
    split_ifs with h
    · rw [h]
    · rw [ex_om, ad_zero]
  rw [this, ad_om, ad_zero]
theorem lam_val (h : NF x) : Ex (gt (lam x)) ∧ od (gt (lam x)) = x := by
  refine strong1 (R := fun x => NF x → Ex (gt (lam x)) ∧ od (gt (lam x)) = x) (by rdd [sig_nf.ap1, sig_ex.ap1, fn_gt.app1, fn_lam.app1, fn_od.app1]) (fun x ih h => ?_) x h
  rcases nf_iff.mp h with rfl | ⟨e, h1, h2, b⟩
  · rw [lam_zero, gt_atom, od_a0]; exact ⟨ex_iff.mpr (.inl rfl), rfl⟩
  have x0 : x ≠ 0 := by rw [e]; exact om_ne _ _ _
  obtain ⟨a1, a2⟩ := ih _ (ex_lt x0) h1; obtain ⟨b1, b2⟩ := ih _ (re_lt x0) h2
  have step {R : 𝔐.N} (hR : Ex (gt R)) : Ex (gt (node 0 (lam (ex x)) R (atom 0))) ∧ od (gt (node 0 (lam (ex x)) R (atom 0))) = ins (ex x) 0 (od (gt R)) := by
    rw [gt_n0, gt_atom, od_n0, od_n1, od_a1, a2, ad_one]
    refine ⟨ex_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, ex_iff.mpr (.inr (.inr (.inr ⟨_, _, rfl, ex_iff.mpr (.inr (.inl rfl)), a1, ?_⟩))), hR⟩))), rfl⟩
    exact (lT_iff 0 _).mpr (by rw [vl_a1]; exact tm_ne _ _ _)
  have key (k : 𝔐.N) : Ex (gt (itl (lam (ex x)) (lam (re x)) (k + 1))) ∧ od (gt (itl (lam (ex x)) (lam (re x)) (k + 1))) = om (ex x) k (re x) := by
    refine strong1 (R := fun k => Ex (gt (itl (lam (ex x)) (lam (re x)) (k + 1))) ∧ od (gt (itl (lam (ex x)) (lam (re x)) (k + 1))) = om (ex x) k (re x)) (by rdd [sig_ex.ap1, fn_gt.app1, fn_itl.app3, fn_od.app1, Fn.om]) (fun k ih => ?_) k
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · rw [itl_succ, itl_zero]
      refine ⟨(step b1).1, ?_⟩
      rw [(step b1).2, b2]; exact Skl.ins_top b
    · obtain ⟨c1, c2⟩ := ih k (lt_succ_self k)
      rw [itl_succ]
      refine ⟨(step c1).1, ?_⟩
      rw [(step c1).2, c2, Skl.ins_same, _root_.zero_add]
  rw [lam_ne x0]
  exact ⟨(key _).1, (key _).2.trans e.symm⟩
theorem ups_val (hx : Sr (gt x)) (k n : 𝔐.N) : Sr (gt (ups x k)) ∧ vl n (gt (ups x k)) = vl (n + k) (gt x) := by
  refine strong2 (R := fun k n => Sr (gt (ups x k)) ∧ vl n (gt (ups x k)) = vl (n + k) (gt x)) (by rdd [sig_sr.ap1, fn_gt.app1, fn_ups.app2, fn_vl.app2]) (fun k ih n => ?_) k n
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [ups_zero, RCA0.add_zero]; exact ⟨hx, rfl⟩
  · obtain ⟨a, b⟩ := ih k (lt_succ_self k) (n + 1)
    rw [ups_succ, gt_n3, gt_atom, vl_n3, b]
    exact ⟨sr_iff.mpr (.inr (.inr ⟨_, rfl, a⟩)), by congr 1; ac_rfl⟩
/-- **The value of the tree of an expression is the expression.** -/
theorem th_val (u i : 𝔐.N) : (HP i u → Sr (gt (th i u)) ∧ vl i (gt (th i u)) = tm (u + 1) 0 0) ∧ (HS i u → Go u → Am (gt (tc i u)) ∧ vl i (gt (tc i u)) = u) := by
  refine strong2 (R := fun u i => (HP i u → Sr (gt (th i u)) ∧ vl i (gt (th i u)) = tm (u + 1) 0 0) ∧ (HS i u → Go u → Am (gt (tc i u)) ∧ vl i (gt (tc i u)) = u))
    (by simp only [tm]; rdd [sig_hp.ap2, sig_hs.ap2, sig_go.ap1, sig_sr.ap1, sig_am.ap1, fn_gt.app1, fn_th.app2, fn_tc.app2, fn_vl.app2, Fn.cons]) (fun u ih i => ⟨fun h => ?_, fun h g => ?_⟩) u i
  · rcases hp_iff.mp h with rfl | ⟨e, l, h1, h2, h3, h4⟩
    · rw [th_seed, gt_atom, vl_a2]; exact ⟨sr_iff.mpr (.inl rfl), rfl⟩
    have u0 : u ≠ 0 := by rw [e]; exact mv_ne _ _ _ _
    obtain ⟨a1, a2⟩ := (ih _ (t1_lt u0) _).1 h1; obtain ⟨b1, b2⟩ := (ih _ (t2_lt u0) _).1 h2; obtain ⟨c1, c2⟩ := (ih _ (t3_lt u0) _).2 h3 h4
    have S : Sr (gt (node (1 + 1) (th (hd u) (t1 u)) (th (hd u) (t2 u)) (tc (hd u) (t3 u)))) := by rw [gt_n2]; exact sr_iff.mpr (.inr (.inl ⟨_, _, _, rfl, a1, b1, c1⟩))
    rw [th_ne u0]
    refine ⟨(ups_val S _ 0).1, ?_⟩
    rw [(ups_val S _ i).2, mns_add l, gt_n2, vl_n2, a2, b2, c2, ato_tm, ato_tm, pd_succ, pd_succ, ← e]
  · rcases hs_iff.mp h with rfl | ⟨o, h1, h2⟩
    · rw [tc_nil, gt_atom, vl_a0]; exact ⟨am_iff.mpr (.inr (.inl rfl)), rfl⟩
    have u0 : u ≠ 0 := fun k => o (by rw [k, op, hd_zero, hd_zero])
    obtain ⟨e, g1, -, g2⟩ := (go_iff.mp g).resolve_left u0
    obtain ⟨a1, a2⟩ := (ih _ (ato_lt u0) i).1 h1; obtain ⟨b1, b2⟩ := (ih _ (tl_lt u0) i).2 h2 g2; obtain ⟨c1, c2⟩ := lam_val g1
    rw [tc_ne u0, gt_n1]
    refine ⟨am_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, rfl, am_iff.mpr (.inr (.inr (.inr (.inr ⟨_, _, rfl, am_iff.mpr (.inl a1), c1, ?_⟩)))), b1⟩)))), ?_⟩
    · exact (lT_iff i _).mpr (by rw [a2]; exact tm_ne _ _ _)
    · have e' : ato u + 1 = op u := pd_add o
      rw [vl_n0, vl_n1, a2, b2, c2]
      have : smul (tm (ato u + 1) 0 0) (xp u) = tm (op u) (xp u) 0 := by
        by_cases f : xp u = 0
        · rw [f, smul_zero', e']
        · rw [smul_pos f, ad_zero, e']
      rw [this, Skl.sadd_first (by rw [← e]; exact g), ← e]

/-- **An embedding of the trees excludes the order in the other direction.** -/
theorem emb_value (hu : HP 0 x) (hv : HP 0 y) (h : Emb (th 0 x) (th 0 y)) : cE x y ≠ .gt := by
  obtain ⟨a1, a2⟩ := (th_val x 0).1 hu; obtain ⟨b1, b2⟩ := (th_val y 0).1 hv
  have := emb_mono (am_iff.mpr (.inl a1)) (am_iff.mpr (.inl b1)) (emb_gt _ _ (th_tr y 0).1 h) 0
  rwa [a2, b2, cC_one] at this
end

end LogicUnity.CrossRepo.WeakBase.Rcm
