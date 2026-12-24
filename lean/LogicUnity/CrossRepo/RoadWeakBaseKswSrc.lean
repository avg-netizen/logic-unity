import LogicUnity.CrossRepo.RoadWeakBaseKcnSen

/-!
# WEAK BASE, a symbol with two exchangeable places, part 1: canonical sources with sorted sums, in every model of RCA₀

Terms over one constant c, g (one place), h (two places) and f (three places), written as trees of Σ as in `RoadWeakBaseKtcTree` (`Fou`, `fo_iff`).

* **`Exm s t`: the embedding of terms in which the two places of h may be exchanged** (`exm_nn`): as `Emb`, and also h(x,y) goes into h(x',y') if x goes into y' and y into x'. `emb_exm`: it contains `Emb`; `exm_more`: it is larger; `exm_emb`: without h it is the same.
* `two n a b`: the move of two seeds over the sum of a and b, the larger value at the stage n first. `tid_two`: **the sum of two terms is reduced**, so tidy keeps this move.
* `J n t`: c ↦ move s s [] []; g(x) ↦ raise (J (n+1) x); f(x,y,z) ↦ move (J x) (J y) [J z] [0,1]; h(x,y) ↦ `two` of J x and J y. The number n is the stage at which the source is read, so that the
  sorting needs no lemma on the comparator at different stages. `J_leg`: the sources are legal. **`J_can`: J 0 t is canonical.**
* **`Z_refl`**: if the tree of J n u is embedded in that of J m v, then `Exm u v`.
* **`covc_good_exm`**: if each sequence of canonical codes has a good pair under covering, then each sequence of terms over c, g, h, f has a good pair under `Exm`.

Not proved: the converse. The names in this file are those of `RoadWeakBaseKcnSrc`, in another namespace.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ksw
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open RCA0 Ktc
open Uni (Fou fo_iff sig_noK)
open Kcn (GF sig_gf Tgf sig_tgf tgf_iff tid_red o1_ne rd01 digs_one mns_self rea_step cE_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The embedding with exchange -/

open Classical in
theorem exm_ex : ∃ E : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) ∧
    ∀ s t, E s t ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (E s (t1 t) ∨ E s (t2 t) ∨ E s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((E (t1 s) (t1 t) ∧ E (t2 s) (t2 t) ∧ E (t3 s) (t3 t)) ∨ (lb t = 0 ∧ E (t1 s) (t2 t) ∧ E (t2 s) (t1 t) ∧ E (t3 s) (t3 t)))))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun s t w => if (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (ent w (pair s (t1 t)) = 1 ∨ ent w (pair s (t2 t)) = 1 ∨ ent w (pair s (t3 t)) = 1 ∨
        (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((ent w (pair (t1 s) (t1 t)) = 1 ∧ ent w (pair (t2 s) (t2 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1) ∨
          (lb t = 0 ∧ ent w (pair (t1 s) (t2 t)) = 1 ∧ ent w (pair (t2 s) (t1 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1))))) then 1 else 0) (by tdd)
  refine ⟨fun s t => F s t = 1, by rdd [hF.app2], fun s t => ?_⟩
  obtain ⟨w, hw, val⟩ := e s t
  beta_reduce
  have key : F s t = 1 ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (ent w (pair s (t1 t)) = 1 ∨ ent w (pair s (t2 t)) = 1 ∨ ent w (pair s (t3 t)) = 1 ∨
        (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((ent w (pair (t1 s) (t1 t)) = 1 ∧ ent w (pair (t2 s) (t2 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1) ∨
          (lb t = 0 ∧ ent w (pair (t1 s) (t2 t)) = 1 ∧ ent w (pair (t2 s) (t1 t)) = 1 ∧ ent w (pair (t3 s) (t3 t)) = 1))))) := by
    conv_lhs => rw [hw]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun h => one_ne h.symm) h
  rw [key]
  refine or_congr_right (and_congr_right fun h => ?_)
  have h0 : t ≠ 0 := by rw [h]; exact node_ne _ _ _ _
  rw [val _ _ (add_lt_add_right (t1_lt h0) s), val _ _ (add_lt_add_right (t2_lt h0) s), val _ _ (add_lt_add_right (t3_lt h0) s)]
  refine or_congr_right (or_congr_right (or_congr_right (and_congr_right fun k => ?_)))
  have k0 : s ≠ 0 := by rw [k]; exact node_ne _ _ _ _
  rw [val _ _ (add_lt_add (t1_lt k0) (t1_lt h0)), val _ _ (add_lt_add (t2_lt k0) (t2_lt h0)), val _ _ (add_lt_add (t3_lt k0) (t3_lt h0)), val _ _ (add_lt_add (t1_lt k0) (t2_lt h0)), val _ _ (add_lt_add (t2_lt k0) (t1_lt h0))]

/-- **The embedding in which the two places of the symbol 0, that is of h, may be exchanged.** -/
def Exm (s t : 𝔐.N) : Prop := exm_ex.choose s t
theorem sig_exm : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Exm (v 0) (v 1) := exm_ex.choose_spec.1
theorem exm_iff {s t : 𝔐.N} : Exm s t ↔ (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (Exm s (t1 t) ∨ Exm s (t2 t) ∨ Exm s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ ((Exm (t1 s) (t1 t) ∧ Exm (t2 s) (t2 t) ∧ Exm (t3 s) (t3 t)) ∨ (lb t = 0 ∧ Exm (t1 s) (t2 t) ∧ Exm (t2 s) (t1 t) ∧ Exm (t3 s) (t3 t)))))) :=
  exm_ex.choose_spec.2 s t

section
variable {j j' x y z x' y' z' s t u v a b c n m : 𝔐.N}
theorem exm_atom {i : 𝔐.N} : Exm s (atom i) ↔ s = atom i := by rw [exm_iff]; simp
/-- **The clause for two nodes.** -/
theorem exm_nn : Exm (node j x y z) (node j' x' y' z') ↔ (Exm (node j x y z) x' ∨ Exm (node j x y z) y' ∨ Exm (node j x y z) z') ∨
    (j = j' ∧ Exm x x' ∧ Exm y y' ∧ Exm z z') ∨ (j = 0 ∧ j' = 0 ∧ Exm x y' ∧ Exm y x' ∧ Exm z z') := by
  rw [exm_iff]
  simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and, node_inj, and_true]
  constructor
  · rintro (h | h | h | ⟨rfl, h | ⟨h0, h⟩⟩)
    exacts [.inl (.inl h), .inl (.inr (.inl h)), .inl (.inr (.inr h)), .inr (.inl ⟨rfl, h⟩), .inr (.inr ⟨h0, h0, h⟩)]
  · rintro ((h | h | h) | ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩)
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr ⟨rfl, .inl h⟩)), .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩))]
theorem exm_in (h : Exm s x' ∨ Exm s y' ∨ Exm s z') : Exm s (node j' x' y' z') := by
  rw [exm_iff]; simp only [node_ne_atom, false_and, false_or, lb_node, t1_node, t2_node, t3_node, true_and]; tauto
/-- The usual embedding is one with exchange. -/
theorem emb_exm (h : Emb s t) : Exm s t := by
  refine strong2 (R := fun t s => Emb s t → Exm s t) (by rdd [sig_emb.ap2, sig_exm.ap2]) (fun t ih s h => ?_) t s h
  rcases emb_shape h with ⟨i, rfl⟩ | ⟨j', a, b, c, rfl⟩
  · exact exm_atom.mpr (emb_atom.mp h)
  · obtain ⟨la, lb, lc⟩ := lt_node j' a b c
    rcases emb_node.mp h with h | h | h | ⟨x', y', z', rfl, k1, k2, k3⟩
    · exact exm_in (.inl (ih _ la _ h))
    · exact exm_in (.inr (.inl (ih _ lb _ h)))
    · exact exm_in (.inr (.inr (ih _ lc _ h)))
    · exact exm_nn.mpr (.inr (.inl ⟨rfl, ih _ la _ k1, ih _ lb _ k2, ih _ lc _ k3⟩))
/-- **The exchange adds pairs**: h(c, g(c)) goes into h(g(c), c) only with it. -/
theorem exm_more : Exm (hh cc (gg cc)) (hh (gg cc) (cc : 𝔐.N)) ∧ ¬ Emb (hh cc (gg cc)) (hh (gg cc) (cc : 𝔐.N)) := by
  have c : Exm (cc : 𝔐.N) cc := exm_atom.mpr rfl
  refine ⟨exm_nn.mpr (.inr (.inr ⟨rfl, rfl, c, exm_nn.mpr (.inr (.inl ⟨rfl, c, c, c⟩)), c⟩)), fun h => ?_⟩
  rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
  · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    exacts [not_atom h, not_atom h, not_atom h, (lab_ne (𝔐 := 𝔐)).2.2.1 h]
  all_goals exact not_atom h
/-- On terms without h it is the usual embedding. -/
theorem exm_emb (hu : Tgf u) (hv : Tgf v) (h : Exm u v) : Emb u v := by
  refine strong2 (R := fun v u => Tgf v → Tgf u → Exm u v → Emb u v) (by rdd [sig_tgf.ap1, sig_emb.ap2, sig_exm.ap2]) (fun v ih u hv hu h => ?_) v u hv hu h
  obtain ⟨-, n2, n3, -, -, -⟩ := lab_ne (𝔐 := 𝔐)
  have cc' : Emb (cc : 𝔐.N) cc := emb_atom.mpr rfl
  have far {j x y z : 𝔐.N} : ¬ Exm (node j x y z) cc := fun h => node_ne_atom _ _ _ _ _ (exm_atom.mp h)
  rcases tgf_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
  · exact emb_atom.mpr (exm_atom.mp h)
  · have l : x' < gg x' := (lt_node _ _ _ _).2.2
    rcases tgf_iff.mp hu with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
    · exact c_emb sig_gf sig_all hv
    · rcases exm_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩ | ⟨h, -⟩
      exacts [absurd h far, absurd h far, emb_in (.inr (.inr (ih _ l _ a' hu h))), emb_nn.mpr (.inr ⟨rfl, cc', cc', ih _ l _ a' a h⟩), absurd h.symm n3]
    · rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨h, -⟩
      exacts [absurd h far, absurd h far, emb_in (.inr (.inr (ih _ l _ a' hu h))), absurd h.symm three_ne.2.2, absurd h.symm n2]
  · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
    rcases tgf_iff.mp hu with rfl | ⟨x, rfl, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
    · exact c_emb sig_gf sig_all hv
    · rcases exm_nn.mp h with (h | h | h) | ⟨h, -⟩ | ⟨h, -⟩
      exacts [emb_in (.inl (ih _ la _ a' hu h)), emb_in (.inr (.inl (ih _ lb _ b' hu h))), emb_in (.inr (.inr (ih _ lc _ c' hu h))), absurd h three_ne.2.2, absurd h.symm n3]
    · rcases exm_nn.mp h with (h | h | h) | ⟨-, h1, h2, h3⟩ | ⟨h, -⟩
      exacts [emb_in (.inl (ih _ la _ a' hu h)), emb_in (.inr (.inl (ih _ lb _ b' hu h))), emb_in (.inr (.inr (ih _ lc _ c' hu h))),
        emb_nn.mpr (.inr ⟨rfl, ih _ la _ a' a h1, ih _ lb _ b' b h2, ih _ lc _ c' c h3⟩), absurd h.symm n2]

/-! ### The sorted sum of two sources -/

/-- The word of a sum of two terms with exponent 0. -/
def w01 : 𝔐.N := cons 0 (cons 1 0)
/-- **The move of two seeds over the sum of a and b, the larger value first.** -/
noncomputable def two (n a b : 𝔐.N) : 𝔐.N := sel (cE (cp n a) (cp n b)) (mov 0 0 (cons b (cons a 0)) w01) (mov 0 0 (cons a (cons b 0)) w01) (mov 0 0 (cons a (cons b 0)) w01)
theorem fn_two : Fn fun v : Fin 3 → 𝔐.N => two (v 0) (v 1) (v 2) := by unfold two mov w01; odd [Fn.sel, ofn_cE.app2, fn_cp.app2]
theorem two_cases (n a b : 𝔐.N) : ∃ a' b', (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ two n a b = mov 0 0 (cons a' (cons b' 0)) w01 ∧ cE (cp n a') (cp n b') ≠ .lt := by
  cases h : cE (cp n a) (cp n b)
  · exact ⟨b, a, .inr ⟨rfl, rfl⟩, by rw [two, h]; rfl, by rw [cE_swap, h]; simp⟩
  · exact ⟨a, b, .inl ⟨rfl, rfl⟩, by rw [two, h]; rfl, by rw [h]; simp⟩
  · exact ⟨a, b, .inl ⟨rfl, rfl⟩, by rw [two, h]; rfl, by rw [h]; simp⟩

theorem lt12 : (0 : 𝔐.N) < 1 + 1 := Ktc.zero_lt_one'.trans (lt_succ_self _)
theorem nth2 (a b : 𝔐.N) : nth (cons a (cons b 0)) 1 = b := by
  have := nth_succ a (cons b 0) (0 : 𝔐.N); rwa [_root_.zero_add, nth_zero] at this
theorem rd_w01 : rd (1 + 1) w01 = seq (say 0) (say (1 : 𝔐.N)) := by
  rw [w01, rd_cons, rd_cons, rd_nil, proc_nil, proc_say, if_neg two_ne.2.symm]
theorem leg_two (ha : Leg a) (hb : Leg b) : Leg (mov 0 0 (cons a (cons b 0)) w01) := by
  rw [leg_mov, leng2]
  refine ⟨leg_seed, leg_seed, ⟨ls2 _ _, fun i hi => ?_⟩, ls2 _ _, scp_cons lt12 (scp_cons ((lt_succ_self _).trans (lt_succ_self _)) (scp_nil _))⟩
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rwa [nth_zero]
  · rw [nth_succ]; exact all1 hb j (lt_of_add_lt_add_right hi)
theorem cN_zero : cN (0 : 𝔐.N) 0 = .eq := by rw [cN_def]; simp
/-- The value of the move over a sorted sum. -/
theorem cp_two (h : cE (cp n a) (cp n b) ≠ .lt) : cp n (mov 0 0 (cons a (cons b 0)) w01) = mv n 0 0 (tm (cp n a + 1) 0 (tm (cp n b + 1) 0 0)) := by
  have k : ST cE (tm (cp n a + 1) 0 0) (tm (cp n b + 1) 0 0) ≠ .lt := by
    rw [ST_eq, cA, op_tm, op_tm, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, xp_tm, xp_tm, cN_zero]
    revert h; cases cE (cp n a) (cp n b) <;> simp
  rw [cp_mov, cp_seed, leng2, rd_w01, sm_seq, sm_say, sm_say, cpl_cons, cpl_cons, cpl_nil, leng2, if_pos lt12, if_pos (lt_succ_self _), nth_zero, nth2, sadd_cons (tm_ne _ _ _), son_tm, son_zero]
  revert k; cases ST cE (tm (cp n a + 1) 0 0) (tm (cp n b + 1) 0 0) <;> simp
/-- **A sum of two terms is reduced**: the move over it is not ≡ to its first atom. -/
theorem two_red : cE (mv n 0 0 (tm (a + 1) 0 (tm (b + 1) 0 0))) a ≠ .eq := fun k => by
  obtain ⟨-, -, -, h⟩ := parts (mv_ne n 0 0 (tm (a + 1) 0 (tm (b + 1) 0 0)))
  rw [t3_mv] at h
  refine h ?_
  rw [cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA, op_tm, op_tm, if_neg (succ_ne_zero _), if_neg (succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, eq_symm' k, xp_tm, xp_tm, cN_zero, tl_tm, tl_tm, cC_nil _ (tm_ne _ _ _)]; rfl
/-- **So tidy keeps it**, if it keeps the two terms. -/
theorem tid_two (ha : tid a = a) (hb : tid b = b) : tid (mv n 0 0 (tm (a + 1) 0 (tm (b + 1) 0 0))) = mv n 0 0 (tm (a + 1) 0 (tm (b + 1) 0 0)) := by
  have l : ldg (tm (a + 1) 0 (tm (b + 1) 0 0)) = a := by rw [ldg, op_tm, if_neg (not_or.mpr ⟨tm_ne _ _ _, succ_ne_zero _⟩), ato_tm, pd_succ]
  rw [tid_mv, tidl_some, tidl_some, tidl_nil, tid_seed, ha, hb]
  rcases clp_cases n 0 0 (tm (a + 1) 0 (tm (b + 1) 0 0)) with ⟨c, -⟩ | ⟨-, ⟨c, -⟩ | ⟨-, c⟩⟩
  · exact absurd c (cE_zero (mv_ne _ _ _ _))
  · rw [l] at c; exact absurd c two_red
  · exact c
theorem dig_zero (d i : 𝔐.N) : dig d i 0 = cons i 0 := by rw [dig, pwW_zero, wtg_nil]
theorem digs_two (o o' : 𝔐.N) : digs (1 + 1) 0 (tm o 0 (tm o' 0 0)) = w01 := by
  rw [digs_tm, digs_tm, digs_nil, dig_zero, dig_zero, _root_.zero_add, wjoin, wjoin, wsh_nil]; simp [Ktc.zero_lt_one', w01]
theorem rea_two (ha : rea n (cp n a) = a) (hb : rea n (cp n b) = b) : rea n (mv n 0 0 (tm (cp n a + 1) 0 (tm (cp n b + 1) 0 0))) = mov 0 0 (cons a (cons b 0)) w01 := by
  rw [rea_mv, rea_seed, real_some, real_some, real_nil, ha, hb, mns_self, rais_zero, show leng (tm (cp n a + 1) 0 (tm (cp n b + 1) 0 (0 : 𝔐.N))) = 1 + 1 from leng2 _ _, digs_two]

/-! ### The sources -/

open Classical in
theorem J_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ n t, F n t = if t = node 0 (t1 t) (t2 t) (t3 t) then two n (F n (t1 t)) (F n (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (F n (t1 t)) (F n (t2 t)) (cons (F n (t3 t)) 0) w01 else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (F (n + 1) (t3 t)) else mov 0 0 0 0 := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun n t s => if t = node 0 (t1 t) (t2 t) (t3 t) then two n (ent s (pair n (t1 t))) (ent s (pair n (t2 t))) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (ent s (pair n (t1 t))) (ent s (pair n (t2 t))) (cons (ent s (pair n (t3 t))) 0) w01 else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (ent s (pair (n + 1) (t3 t))) else mov 0 0 0 0) (by unfold mov rai w01; tdd [fn_two.app3])
  refine ⟨F, hF, fun n t => ?_⟩
  obtain ⟨s, h, val⟩ := e n t
  rw [h]
  have h0 {j : 𝔐.N} (b : t = node j (t1 t) (t2 t) (t3 t)) : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
  split_ifs with a b c
  · rw [val _ _ le_self_add (t1_lt (h0 a)), val _ _ le_self_add (t2_lt (h0 a))]
  · rw [val _ _ le_self_add (t1_lt (h0 b)), val _ _ le_self_add (t2_lt (h0 b)), val _ _ le_self_add (t3_lt (h0 b))]
  · rw [val _ _ le_rfl (t3_lt (h0 c))]
  · rfl
/-- **The source of a term, to be read at the stage n.** -/
noncomputable def J (n t : 𝔐.N) : 𝔐.N := J_ex.choose n t
theorem fn_J : Fn fun v : Fin 2 → 𝔐.N => J (v 0) (v 1) := J_ex.choose_spec.1
theorem J_def (n t : 𝔐.N) : open Classical in J n t = if t = node 0 (t1 t) (t2 t) (t3 t) then two n (J n (t1 t)) (J n (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (J n (t1 t)) (J n (t2 t)) (cons (J n (t3 t)) 0) w01 else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (J (n + 1) (t3 t)) else mov 0 0 0 0 := J_ex.choose_spec.2 n t
theorem J_cc : J n (cc : 𝔐.N) = mov 0 0 0 0 := by rw [J_def, if_neg cc_node, if_neg cc_node, if_neg cc_node]
theorem J_hh : J n (hh x y) = two n (J n x) (J n y) := by rw [hh, J_def, t1_node, t2_node, t3_node, if_pos rfl]
theorem J_ff : J n (ff x y z) = mov (J n x) (J n y) (cons (J n z) 0) w01 := by
  rw [ff, J_def, t1_node, t2_node, t3_node, if_neg fun h => two_ne.1 (node_inj.mp h).1, if_pos rfl]
theorem J_gg : J n (gg x) = rai (J (n + 1) x) := by
  rw [gg, J_def, t1_node, t2_node, t3_node, if_neg fun h => three_ne.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.2 (node_inj.mp h).1, if_pos rfl]

theorem sig_fou : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fou (v 0) := sig_cx sig_noK sig_all
theorem J_leg (h : Fou t) (n : 𝔐.N) : Leg (J n t) := by
  refine strong2 (R := fun t n => Fou t → Leg (J n t)) (by rdd [sig_fou.ap1, sig_leg.ap1, fn_J.app2]) (fun t ih n h => ?_) t n h
  rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [J_cc, leg_mov]; exact ⟨leg_seed, leg_seed, ⟨ls_nil, fun i hi => absurd (leng_nil (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩, ls_nil, scp_nil _⟩
  · rw [J_gg]; exact leg_rai.mpr (ih _ (lt_node _ _ _ _).2.2 _ a)
  · have ha := ih _ (lt_node _ _ _ _).1 n a
    have hb := ih _ (lt_node _ _ _ _).2.1 n b
    rw [J_hh]
    obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, -⟩ := two_cases n (J n x) (J n y) <;> rw [e]
    exacts [leg_two ha hb, leg_two hb ha]
  · rw [J_ff, leg_mov, leng1]
    exact ⟨ih _ (lt_node _ _ _ _).1 _ a, ih _ (lt_node _ _ _ _).2.1 _ b, ⟨ls1 _, all1 (ih _ (lt_node _ _ _ _).2.2 _ c)⟩, ls2 _ _, scp_cons Ktc.zero_lt_one' (scp_cons (lt_succ_self _) (scp_nil _))⟩
theorem cp_J_ff : cp n (J n (ff x y z)) = mv n (cp n (J n x)) (cp n (J n y)) (tm (cp n (J n z) + 1) (om 0 0 0) 0) := by
  rw [J_ff, w01, cp_mov, leng1, rd01, sm_loop, sm_say, cpl_cons, cpl_nil, leng1, if_pos Ktc.zero_lt_one', nth_zero, cf_say, smul_pos o1_ne, ad_zero]
theorem cp_J_cc : cp n (J n cc) = mv n 0 0 0 := by rw [J_cc, cp_mov, cp_seed, leng_nil, rd_nil, sm_nil]
/-- For all stages n: the value of J n t is tidy, and its real form is J n t. -/
theorem J_val (h : Fou t) (n : 𝔐.N) : cp n (J n t) ≠ 0 ∧ tid (cp n (J n t)) = cp n (J n t) ∧ rea n (cp n (J n t)) = J n t := by
  refine strong2 (R := fun t n => Fou t → cp n (J n t) ≠ 0 ∧ tid (cp n (J n t)) = cp n (J n t) ∧ rea n (cp n (J n t)) = J n t) (by simp only [ne_eq]; rdd [sig_fou.ap1, fn_cp.app2, fn_tid.app1, fn_rea.app2, fn_J.app2]) (fun t ih n h => ?_) t n h
  rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [cp_J_cc]
    refine ⟨mv_ne _ _ _ _, ?_, ?_⟩
    · rw [tid_mv, tid_seed, tidl_nil]
      have l : ldg (0 : 𝔐.N) = 0 := by rw [ldg, if_pos (.inl rfl)]
      rcases clp_cases n 0 0 (0 : 𝔐.N) with ⟨a, -⟩ | ⟨-, ⟨a, -⟩ | ⟨-, a⟩⟩
      · exact absurd a (cE_zero (mv_ne _ _ _ _))
      · rw [l] at a; exact absurd a (cE_zero (mv_ne _ _ _ _))
      · exact a
    · rw [rea_mv, rea_seed, real_nil, leng_nil, digs_nil, mns_self, rais_zero, J_cc]
  · obtain ⟨p, q, r⟩ := ih _ (lt_node _ _ _ _).2.2 (n + 1) a
    rw [J_gg, cp_rai]
    exact ⟨p, q, by rw [rea_step p ((hp_iff.mp (hp_cp (J_leg a (n + 1)) (n + 1))).resolve_left p).2.1, r]⟩
  · obtain ⟨-, q1, r1⟩ := ih _ (lt_node _ _ _ _).1 n a
    obtain ⟨-, q2, r2⟩ := ih _ (lt_node _ _ _ _).2.1 n b
    rw [J_hh]
    obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, k⟩ := two_cases n (J n x) (J n y) <;> rw [e, cp_two k]
    exacts [⟨mv_ne _ _ _ _, tid_two q1 q2, rea_two r1 r2⟩, ⟨mv_ne _ _ _ _, tid_two q2 q1, rea_two r2 r1⟩]
  · obtain ⟨-, q1, r1⟩ := ih _ (lt_node _ _ _ _).1 n a
    obtain ⟨-, q2, r2⟩ := ih _ (lt_node _ _ _ _).2.1 n b
    obtain ⟨-, q3, r3⟩ := ih _ (lt_node _ _ _ _).2.2 n c
    rw [cp_J_ff]
    refine ⟨mv_ne _ _ _ _, tid_red o1_ne q1 q2 q3, ?_⟩
    rw [rea_mv, r1, r2, real_some, real_nil, r3, mns_self, rais_zero, show leng (tm (cp n (J n z) + 1) (om 0 0 0) (0 : 𝔐.N)) = 1 from leng1 _, digs_one, J_ff]; rfl
/-- **The sources J 0 t are canonical.** -/
theorem J_can (h : Fou t) : can (J 0 t) = J 0 t := by rw [can, (J_val h 0).2.1, (J_val h 0).2.2]

/-! ### Their trees -/

/-- The tree of J n t. -/
noncomputable def Z (n t : 𝔐.N) : 𝔐.N := Rco.ts (J n t)
theorem fn_Z : Fn fun v : Fin 2 → 𝔐.N => Z (v 0) (v 1) := by unfold Z; rdd [Rco.fn_ts.app1, fn_J.app2]
theorem Z_cc : Z n (cc : 𝔐.N) = node (1 + 1) cc cc (atom 0) := by rw [Z, J_cc, Rco.ts_mov, Rco.ts_seed, leng_nil, rd_nil, sA_nil]; rfl
theorem Z_ff : Z n (ff x y z) = node (1 + 1) (Z n x) (Z n y) (node 1 (Z n z) (atom 1) (atom 0)) := by
  have l : lv (say (0 : 𝔐.N)) ≠ 0 := by rw [← cf_live, cf_say]; exact o1_ne
  rw [Z, J_ff, w01, Rco.ts_mov, leng1, rd01, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, sA_loop, if_neg l, sA_say, sA_say, leng1, leng_nil, if_pos Ktc.zero_lt_one', if_neg (not_lt_zero _), nth_zero]; rfl
theorem ts_two (a b : 𝔐.N) : Rco.ts (mov 0 0 (cons a (cons b 0)) w01) = node (1 + 1) cc cc (node 0 (Rco.ts a) (Rco.ts b) (atom 0)) := by
  rw [Rco.ts_mov, Rco.ts_seed, leng2, rd_w01, sA_seq, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, sA_say, sA_say, leng2, if_pos lt12, if_pos (lt_succ_self _), nth_zero, nth2]; rfl
/-- The tree of h(x,y) is that of the sorted sum. -/
theorem Z_hh (n x y : 𝔐.N) : ∃ a b, (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ Z n (hh x y) = node (1 + 1) cc cc (node 0 (Z n a) (Z n b) (atom 0)) := by
  obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, -⟩ := two_cases n (J n x) (J n y)
  · exact ⟨x, y, .inl ⟨rfl, rfl⟩, by rw [Z, J_hh, e, ts_two]; rfl⟩
  · exact ⟨y, x, .inr ⟨rfl, rfl⟩, by rw [Z, J_hh, e, ts_two]; rfl⟩
theorem Z_root (h : Fou t) (n : 𝔐.N) : Z n t = node (lb (Z n t)) (t1 (Z n t)) (t2 (Z n t)) (t3 (Z n t)) ∧ (lb (Z n t) = 1 + 1 ∨ lb (Z n t) = 1 + 1 + 1) := by
  refine strong2 (R := fun t n => Fou t → Z n t = node (lb (Z n t)) (t1 (Z n t)) (t2 (Z n t)) (t3 (Z n t)) ∧ (lb (Z n t) = 1 + 1 ∨ lb (Z n t) = 1 + 1 + 1)) (by tdd [sig_fou.ap1, fn_Z.app2]) (fun t ih n h => ?_) t n h
  rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [Z_cc]; simp
  · have k := (ih _ (lt_node _ _ _ _).2.2 (n + 1) a).1
    have e : Z n (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Z (n + 1) x) := by
      rw [Z, J_gg, Rco.ts_rai, if_neg]; · rfl
      intro c; exact node_ne_atom _ _ _ _ _ (k.symm.trans c)
    rw [e]; simp
  · obtain ⟨p, q, -, e⟩ := Z_hh n x y
    rw [e]; simp
  · rw [Z_ff]; simp
theorem Z_gg (h : Fou x) : Z n (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Z (n + 1) x) := by
  rw [Z, J_gg, Rco.ts_rai, if_neg]; · rfl
  intro k; exact node_ne_atom _ _ _ _ _ ((Z_root h (n + 1)).1.symm.trans k)
theorem Z_atom (h : Fou t) (n i : 𝔐.N) : ¬ Emb (Z n t) (atom i) := by rw [(Z_root h n).1]; exact not_atom
/-- The tree of a term goes into b₀(x, y, a₀) and into b₁(x, a₁, a₀) only through x or y. -/
theorem Z_low (h : Fou t) (hj : j = 0 ∨ j = 1) (k : Emb (Z n t) (node j x y (atom 0))) : Emb (Z n t) x ∨ Emb (Z n t) y := by
  obtain ⟨e, l⟩ := Z_root h n
  have na := Z_atom h n
  rw [e] at k na ⊢
  rcases emb_nn.mp k with (h | h | h) | ⟨h, -⟩
  · exact .inl h
  · exact .inr h
  · exact absurd h (na _)
  · rcases l with l | l <;> rcases hj with rfl | rfl <;> rw [l] at h
    exacts [absurd h two_ne.1, absurd h two_ne.2, absurd h three_ne.1, absurd h three_ne.2.1]
theorem Z_pow (h : Fou t) (k : Emb (Z n t) (node 1 x (atom 1) (atom 0))) : Emb (Z n t) x := (Z_low h (.inr rfl) k).resolve_right (Z_atom h n _)

/-- **The trees of the sources J make no false embedding**, for the embedding with exchange. The second part is for the sum in the tree of h(x,y). -/
theorem Z_both (v p u : 𝔐.N) : Fou v → Fou u → (Emb (Z (fst p) u) (Z (snd p) v) → Exm u v) ∧ (u = node 0 (t1 u) (t2 u) (t3 u) → Emb (t3 (Z (fst p) u)) (Z (snd p) v) → Exm u v) := by
  refine strong3 (R := fun v p u => Fou v → Fou u → (Emb (Z (fst p) u) (Z (snd p) v) → Exm u v) ∧ (u = node 0 (t1 u) (t2 u) (t3 u) → Emb (t3 (Z (fst p) u)) (Z (snd p) v) → Exm u v))
    (by tdd [sig_fou.ap1, sig_emb.ap2, sig_exm.ap2, fn_Z.app2]) (fun v IH p u hv hu => ?_) v p u
  generalize fst p = n, snd p = m
  have ih {v' : 𝔐.N} (l : v' < v) (k : Fou v') {u' : 𝔐.N} (hu' : Fou u') (n m : 𝔐.N) (h : Emb (Z n u') (Z m v')) : Exm u' v' := by
    have := (IH v' l (pair n m) u' k hu').1; rw [fst_pair, snd_pair] at this; exact this h
  have ih2 {v' : 𝔐.N} (l : v' < v) (k : Fou v') (n m : 𝔐.N) (s : u = node 0 (t1 u) (t2 u) (t3 u)) (h : Emb (t3 (Z n u)) (Z m v')) : Exm u v' := by
    have := (IH v' l (pair n m) u k hu).2 s; rw [fst_pair, snd_pair] at this; exact this h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  -- the sum of h(x,y)
  have sum : u = node 0 (t1 u) (t2 u) (t3 u) → Emb (t3 (Z n u)) (Z m v) → Exm u v := by
    intro s h
    rcases fo_iff.mp hu with e | ⟨x, e, -⟩ | ⟨x, y, e, a, b⟩ | ⟨x, y, z, e, -⟩
    · rw [e] at s; exact absurd s (atom_ne_node _ _ _ _ _)
    · rw [e] at s; exact absurd (node_inj.mp s).1.symm n3
    swap; · rw [e] at s; exact absurd (node_inj.mp s).1.symm n2
    obtain ⟨p, q, pq, eZ⟩ := Z_hh n x y
    have ih2' {v' : 𝔐.N} (l : v' < v) (k : Fou v') (m : 𝔐.N) (h : Emb (node 0 (Z n p) (Z n q) (atom 0)) (Z m v')) : Exm u v' :=
      ih2 l k n m s (by rw [e, eZ, t3_node]; exact h)
    rw [e, eZ, t3_node] at h
    rcases fo_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Z_cc] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h n2]
    · rw [Z_gg a'] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, exm_in (.inr (.inr (ih2' (lt_node _ _ _ _).2.2 a' _ h))), absurd h n3]
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Z_hh m x' y'
      rw [eZ'] at h
      have cc' : Exm (cc : 𝔐.N) cc := exm_atom.mpr rfl
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      swap; · exact absurd h n2
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
      · rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [exm_in (.inl (ih2' la a' _ h)), exm_in (.inr (.inl (ih2' lb b' _ h)))]
      · rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [exm_in (.inr (.inl (ih2' lb b' _ h))), exm_in (.inl (ih2' la a' _ h))]
      · exact absurd h not_atom
      · rw [e]
        rcases pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact exm_nn.mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h1, ih lb b' b _ _ h2, cc'⟩))
        · exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, ih lb b' a _ _ h1, ih la a' b _ _ h2, cc'⟩))
        · exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, ih lb b' a _ _ h2, ih la a' b _ _ h1, cc'⟩))
        · exact exm_nn.mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h2, ih lb b' b _ _ h1, cc'⟩))
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Z_ff] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact exm_in (.inl (ih2' la a' _ h))
      · exact exm_in (.inr (.inl (ih2' lb b' _ h)))
      · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        exacts [exm_in (.inr (.inr (ih2' lc c' _ h))), absurd h not_atom, absurd h not_atom, absurd h n1]
      · exact absurd h n2
  refine ⟨fun h => ?_, sum⟩
  have na := Z_atom hu n
  have low {j x y : 𝔐.N} := Z_low (n := n) (j := j) (x := x) (y := y) hu
  rcases fo_iff.mp hu with e | ⟨x, e, a⟩ | ⟨x, y, e, a, b⟩ | ⟨x, y, z, e, a, b, c⟩
  · rw [e]; exact emb_exm (c_emb sig_noK sig_all hv)
  · -- g(x)
    have eZ : Z n u = node (1 + 1 + 1) (atom 0) (atom 0) (Z (n + 1) x) := by rw [e, Z_gg a]
    rcases fo_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Z_cc, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.symm n6]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      rw [Z_gg a', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih l a' hu _ _ h)))
      · rw [e]; exact exm_nn.mpr (.inr (.inl ⟨rfl, exm_atom.mpr rfl, exm_atom.mpr rfl, ih l a' a _ _ h⟩))
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Z_hh m x' y'
      rw [eZ', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases low (.inl rfl) h with h | h
        exacts [exm_in (.inl (ih la a' hu _ _ h)), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inl (ih la a' hu _ _ h))]
      · exact absurd h.symm n6
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Z_ff, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · rw [← eZ] at h; exact exm_in (.inl (ih la a' hu _ _ h))
      · rw [← eZ] at h; exact exm_in (.inr (.inl (ih lb b' hu _ _ h)))
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih lc c' hu _ _ (Z_pow hu h))))
      · exact absurd h.symm n6
  · -- h(x,y): through the sum
    obtain ⟨p, q, -, eZ⟩ := Z_hh n x y
    refine sum (by rw [e]; simp [hh]) ?_
    rw [e, eZ] at h
    rw [e, eZ, t3_node]
    exact (emb_sub h).2.2
  · -- f(x,y,z)
    have eZ : Z n u = node (1 + 1) (Z n x) (Z n y) (node 1 (Z n z) (atom 1) (atom 0)) := by rw [e, Z_ff]
    rcases fo_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Z_cc, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h (Z_atom a _ _)]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      rw [Z_gg a', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih l a' hu _ _ h)))
      · exact absurd h n6
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Z_hh m x' y'
      rw [eZ', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases low (.inl rfl) h with h | h
        exacts [exm_in (.inl (ih la a' hu _ _ h)), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inl (ih la a' hu _ _ h))]
      · exact absurd h (Z_atom a _ _)
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Z_ff, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, h3⟩
      · rw [← eZ] at h; exact exm_in (.inl (ih la a' hu _ _ h))
      · rw [← eZ] at h; exact exm_in (.inr (.inl (ih lb b' hu _ _ h)))
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih lc c' hu _ _ (Z_pow hu h))))
      · rw [e]; exact exm_nn.mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h1, ih lb b' b _ _ h2, ih lc c' c _ _ (Z_pow c (emb_sub h3).1)⟩))
/-- **If the tree of J n u is embedded in that of J m v, then u is embedded in v, with exchange.** -/
theorem Z_refl (hu : Fou u) (hv : Fou v) (h : Emb (Z n u) (Z m v)) : Exm u v := by
  have := (Z_both v (pair n m) u hv hu).1; rw [fst_pair, snd_pair] at this; exact this h
end

/-! ### From canonical codes to terms -/

/-- **If each sequence of canonical codes has a good pair under covering, then each sequence of terms over c, g, h, f has a good pair under the embedding with exchange**, in every model of RCA₀. -/
theorem covc_good_exm (w : GoodPairs {U : 𝔐.N | Cod U} Cov) : GoodPairs {t : 𝔐.N | Fou t} Exm := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun t => prt (J 0 t)) (by rdd [fn_prt.app1, fn_J.app2])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {t : 𝔐.N | Fou t}) (fun t k => by rw [v]; exact Urd.cod_print (J_leg k 0)) F f dom
  rw [v, v] at e
  have hi := J_leg (dom i) 0
  have hj := J_leg (dom j) 0
  have L {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp e
  rw [J_can (dom i), J_can (dom j)] at k
  exact ⟨i, j, l, Z_refl (dom i) (dom j) k⟩

end LogicUnity.CrossRepo.WeakBase.Ksw
