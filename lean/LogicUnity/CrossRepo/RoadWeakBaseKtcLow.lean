import LogicUnity.CrossRepo.RoadWeakBaseKtcUp
import LogicUnity.CrossRepo.RoadWeakBaseKtcWord

/-!
# WEAK BASE, the case of Kruskal's theorem, part 4: from recognized tapes to terms, in every model of RCA₀

* `Tu_refl`: if the exponent of the label u is embedded in that of v, then u is embedded in v.
* `G`: a map from the terms in `Nt` to sources; s is the seed. c ↦ move s s [s] [0]; f(x,y,z) ↦ move (G x) (G y) [G z] [0]; g(x) ↦ raise (G x); h(x,y) ↦ move s s [G x, G y] [0,1]; k(x,e) ↦ move s s [G x] (Wd e).
  `leg_one`, `ts_one`: the move p q [k] [0] is legal iff p, q, k are, and its tree is b₂ of their trees. **`G_leg`**: the sources of terms are legal. **`Y_refl`**: if the tree of G u is embedded in that of G v, then u is embedded in v.
* **`cov_good_nt`**: if each sequence of recognized tapes has a good pair under covering, then each sequence in `Nt` has a good pair. **`cov_iff_nt`**: the equivalence. `cov_iff_ls`: the same for the recognized tapes that are proper lists.
* `no_map`: a good set has no map without false embeddings from a larger set with an element that is embedded in none of its elements. **`no_map_fu`**: so there is no such map from all terms over c, g, h, k, f to `Nt`, if `Nt` is good.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ktc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Exponents -/

section
variable {x y z t e j u v : 𝔐.N}
/-- A dead exponent contains no power and no letter. -/
theorem no_dead (he : Ex e) (h : lT e = 0) : ¬ Emb (atom 1) e ∧ ∀ x y z, ¬ Emb (node 1 x y z) e := by
  have key : ∀ e p : 𝔐.N, Ex e → lT e = 0 → ¬ Emb (atom 1) e ∧ ¬ Emb (node 1 (hd p) (hd (tl p)) (tl (tl p))) e := by
    refine strong2 (by tdd [sig_ex.ap1, fn_lT.app1, sig_emb.ap2]) (fun e ih p he h => ?_)
    rcases ex_iff.mp he with rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, k3⟩
    · exact ⟨fun h => one_ne (atom_inj.mp (emb_atom.mp h)), not_atom⟩
    · rw [lT_def, kn_a1] at h; exact absurd h one_ne
    · rw [lT_def, kn_n0, t1_node, t2_node] at h
      by_cases c : lT a = 0
      swap; · rw [if_neg c] at h; exact absurd h c
      rw [if_pos c] at h
      have A := ih _ (lt_node 0 a b (atom 0)).1 p k1 c
      have B := ih _ (lt_node 0 a b (atom 0)).2.1 p k2 h
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases emb_node.mp h with h | h | h | ⟨_, _, _, e, -⟩
        exacts [A.1 h, B.1 h, one_ne (atom_inj.mp (emb_atom.mp h)), atom_ne_node _ _ _ _ _ e]
      · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
        exacts [A.2 h, B.2 h, not_atom h, one_ne e]
    · rw [lT_def, kn_n1, t1_node] at h; exact absurd h k3
  exact ⟨(key e 0 he h).1, fun x y z => by have := (key e (cons x (cons y z)) he h).2; simpa using this⟩
theorem ex_a0 : Ex (atom 0 : 𝔐.N) := ex_iff.mpr (.inl rfl)
theorem ex_a1 : Ex (atom 1 : 𝔐.N) := ex_iff.mpr (.inr (.inl rfl))
theorem ex0 (h : Ex x) (k : Ex y) : Ex (node 0 x y (atom 0)) := ex_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, h, k⟩)))
theorem ex1 (h : Ex x) (k : Ex y) (l : lT x ≠ 0) : Ex (node 1 x y (atom 0)) := ex_iff.mpr (.inr (.inr (.inr ⟨_, _, rfl, h, k, l⟩)))
theorem Jn_dead (h : Lab e) : Ex (Jn e) ∧ lT (Jn e) = 0 := by
  have z : lT (atom 0 : 𝔐.N) = 0 := by rw [lT_def, kn_a0]
  have s {a b : 𝔐.N} (h : lT a = 0) (k : lT b = 0) : lT (node 0 a b (atom 0)) = 0 := by rw [lT_def, kn_n0, t1_node, t2_node, if_pos h, k]
  refine strong1 (R := fun e => Lab e → Ex (Jn e) ∧ lT (Jn e) = 0) (by rdd [sig_lab.ap1, sig_ex.ap1, fn_lT.app1, fn_Jn.app1]) (fun e ih h => ?_) e h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · rw [Jn_cc]; exact ⟨ex_a0, z⟩
  · rw [Jn_hh]; exact ⟨ex0 ex_a0 ex_a0, s z z⟩
  · obtain ⟨k, l⟩ := ih _ (lt_node _ _ _ _).2.1 b
    rw [Jn_kk]; exact ⟨ex0 ex_a0 k, s z l⟩
theorem Tu_ex' (h : Lab e) : Ex (Tu e) ∧ lT (Tu e) ≠ 0 := by
  have z : lT (atom 1 : 𝔐.N) ≠ 0 := by rw [lT_def, kn_a1]; exact one_ne
  have s {a b : 𝔐.N} (h : lT a ≠ 0) : lT (node 0 a b (atom 0)) ≠ 0 := by rw [lT_def, kn_n0, t1_node, t2_node, if_neg h]; exact h
  have p {a b : 𝔐.N} (h : lT a ≠ 0) : lT (node 1 a b (atom 0)) ≠ 0 := by rw [lT_def, kn_n1, t1_node]; exact h
  refine strong1 (R := fun e => Lab e → Ex (Tu e) ∧ lT (Tu e) ≠ 0) (by simp only [ne_eq]; rdd [sig_lab.ap1, sig_ex.ap1, fn_lT.app1, fn_Tu.app1]) (fun e ih h => ?_) e h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · rw [Tu_cc]; exact ⟨ex1 ex_a1 ex_a1 z, p z⟩
  · have k := ih _ (lt_node _ _ _ _).1 a
    rw [Tu_hh]; exact ⟨ex1 (ex0 k.1 (ih _ (lt_node _ _ _ _).2.1 b).1) ex_a1 (s k.2), p (s k.2)⟩
  · have k := ih _ (lt_node _ _ _ _).1 a
    rw [Tu_kk]; exact ⟨ex1 (ex0 k.1 (Jn_dead b).1) (ih _ (lt_node _ _ _ _).2.1 b).1 (s k.2), p (s k.2)⟩
/-- The exponent of a label is a power. -/
theorem Tu_node (h : Lab e) : ∃ x y, Tu e = node 1 x y (atom 0) := by
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · rw [Tu_cc]; exact ⟨_, _, rfl⟩
  · rw [Tu_hh]; exact ⟨_, _, rfl⟩
  · rw [Tu_kk]; exact ⟨_, _, rfl⟩
theorem Tu_atom (h : Lab e) (i : 𝔐.N) : ¬ Emb (Tu e) (atom i) := by obtain ⟨x, y, k⟩ := Tu_node h; rw [k]; exact not_atom
theorem Tu_Jn (h : Lab e) (k : Lab t) : ¬ Emb (Tu e) (Jn t) := by obtain ⟨x, y, l⟩ := Tu_node h; rw [l]; exact (no_dead (Jn_dead k).1 (Jn_dead k).2).2 _ _ _

/-- **The exponents of labels make no false embedding.** -/
theorem Tu_refl (hu : Lab u) (hv : Lab v) (h : Emb (Tu u) (Tu v)) : Emb u v := by
  have key : ∀ v u : 𝔐.N, Lab v → Lab u → (Emb (Tu u) (Tu v) → Emb u v) ∧ (u = hh (t1 u) (t2 u) → Lab (t1 u) → Lab (t2 u) → Emb (node 0 (Tu (t1 u)) (Tu (t2 u)) (atom 0)) (Tu v) → Emb u v) := by
    refine strong2 (by unfold hh cc; tdd [sig_lab.ap1, sig_emb.ap2, fn_Tu.app1]) fun v ih u hv hu => ?_
    -- the statement for a sum, first
    have B : u = hh (t1 u) (t2 u) → Lab (t1 u) → Lab (t2 u) → Emb (node 0 (Tu (t1 u)) (Tu (t2 u)) (atom 0)) (Tu v) → Emb u v := by
      intro e a b h
      rcases lab_cases hv with rfl | ⟨x, y, rfl, k1, k2⟩ | ⟨x, y, rfl, k1, k2⟩
      · rw [Tu_cc] at h
        rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd e n01]
      · have la : x < hh x y := (lt_node _ _ _ _).1
        have lb : y < hh x y := (lt_node _ _ _ _).2.1
        rw [Tu_hh] at h
        rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
          · exact emb_in (.inl ((ih _ la u k1 hu).2 e a b h))
          · exact emb_in (.inr (.inl ((ih _ lb u k2 hu).2 e a b h)))
          · exact absurd h not_atom
          · rw [e]; exact emb_nn.mpr (.inr ⟨rfl, (ih _ la _ k1 a).1 h1, (ih _ lb _ k2 b).1 h2, emb_atom.mpr rfl⟩)
        · exact absurd h not_atom
        · exact absurd h not_atom
        · exact absurd e n01
      · have la : x < kk x y := (lt_node _ _ _ _).1
        have lb : y < kk x y := (lt_node _ _ _ _).2.1
        rw [Tu_kk] at h
        rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
          · exact emb_in (.inl ((ih _ la u k1 hu).2 e a b h))
          · exact absurd (emb_sub h).1 (Tu_Jn a k2)
          · exact absurd h not_atom
          · exact absurd h2 (Tu_Jn b k2)
        · exact emb_in (.inr (.inl ((ih _ lb u k2 hu).2 e a b h)))
        · exact absurd h not_atom
        · exact absurd e n01
    refine ⟨fun h => ?_, B⟩
    rcases lab_cases hu with rfl | ⟨a, b, rfl, l1, l2⟩ | ⟨a, b, rfl, l1, l2⟩
    · exact c_emb sig_low sig_all hv
    · rw [Tu_hh] at h
      have p : t1 (hh a b) = a ∧ t2 (hh a b) = b := by unfold hh; rw [t1_node, t2_node]; exact ⟨rfl, rfl⟩
      rw [p.1, p.2] at B
      exact B rfl l1 l2 (emb_sub h).1
    · rcases lab_cases hv with rfl | ⟨x, y, rfl, k1, k2⟩ | ⟨x, y, rfl, k1, k2⟩
      · rw [Tu_cc, Tu_kk] at h
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
        exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h not_atom]
      · have la : x < hh x y := (lt_node _ _ _ _).1
        have lb : y < hh x y := (lt_node _ _ _ _).2.1
        have L := ih _ la _ k1 hu
        have R := ih _ lb _ k2 hu
        rw [Tu_hh, Tu_kk] at h
        rw [Tu_kk] at L R
        rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
          · exact emb_in (.inl (L.1 h))
          · exact emb_in (.inr (.inl (R.1 h)))
          · exact absurd h not_atom
          · exact absurd e.symm n01
        · exact absurd h not_atom
        · exact absurd h not_atom
        · exact absurd h (Tu_atom l2 _)
      · have la : x < kk x y := (lt_node _ _ _ _).1
        have lb : y < kk x y := (lt_node _ _ _ _).2.1
        have L := ih _ la _ k1 hu
        have R := ih _ lb _ k2 hu
        rw [Tu_kk, Tu_kk] at h
        rw [Tu_kk] at L R
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h, h', -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
          · exact emb_in (.inl (L.1 h))
          · exact absurd h ((no_dead (Jn_dead k2).1 (Jn_dead k2).2).2 _ _ _)
          · exact absurd h not_atom
          · exact absurd e.symm n01
        · exact emb_in (.inr (.inl (R.1 h)))
        · exact absurd h not_atom
        · have : Emb (Tu a) (Tu x) := by
            rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
            · exact (emb_sub h).1
            · exact absurd (emb_sub h).1 (Tu_Jn l1 k2)
            · exact absurd h not_atom
            · exact h
          exact emb_nn.mpr (.inr ⟨rfl, (ih _ la _ k1 l1).1 this, (ih _ lb _ k2 l2).1 h', emb_atom.mpr rfl⟩)
  exact (key v u hv hu).1 h
/-- An exponent contains neither b₂ nor b₃. -/
theorem no_ex (he : Ex e) (h0 : j ≠ 0) (h1 : j ≠ 1) : ¬ Emb (node j x y z) e := by
  refine strong1 (R := fun e => Ex e → ¬ Emb (node j x y z) e) (by rdd [sig_ex.ap1, sig_emb.ap2]) (fun e ih he h => ?_) e he
  rcases ex_iff.mp he with rfl | rfl | ⟨a, b, rfl, k1, k2⟩ | ⟨a, b, rfl, k1, k2, k3⟩
  · exact not_atom h
  · exact not_atom h
  · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 k1 h, ih _ (lt_node _ _ _ _).2.1 k2 h, not_atom h, h0 e]
  · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 k1 h, ih _ (lt_node _ _ _ _).2.1 k2 h, not_atom h, h1 e]
end

/-! ### The sources -/

open Classical in
theorem G_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node 0 (t1 t) (t2 t) (t3 t) then mov 0 0 (cons (F (t1 t)) (cons (F (t2 t)) 0)) (cons 0 (cons 1 0)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then mov 0 0 (cons (F (t1 t)) 0) (Wd (t2 t)) else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (F (t1 t)) (F (t2 t)) (cons (F (t3 t)) 0) (cons 0 0) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (F (t3 t)) else mov 0 0 (cons 0 0) (cons 0 0) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node 0 (t1 t) (t2 t) (t3 t) then mov 0 0 (cons (ent s (t1 t)) (cons (ent s (t2 t)) 0)) (cons 0 (cons 1 0)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then mov 0 0 (cons (ent s (t1 t)) 0) (Wd (t2 t)) else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (ent s (t1 t)) (ent s (t2 t)) (cons (ent s (t3 t)) 0) (cons 0 0) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (ent s (t3 t)) else mov 0 0 (cons 0 0) (cons 0 0)) (by unfold mov rai; tdd [fn_Wd.app1, fn_Bw.app3])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  have key {j : 𝔐.N} (b : t = node j (t1 t) (t2 t) (t3 t)) : ent s (t1 t) = F (t1 t) ∧ ent s (t2 t) = F (t2 t) ∧ ent s (t3 t) = F (t3 t) := by
    have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    exact ⟨val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)⟩
  split_ifs with b c d e
  · rw [(key b).1, (key b).2.1]
  · rw [(key c).1]
  · rw [(key d).1, (key d).2.1, (key d).2.2]
  · rw [(key e).2.2]
  · rfl
/-- **The source of a term.** -/
noncomputable def G (t : 𝔐.N) : 𝔐.N := G_ex.choose t
theorem fn_G : Fn fun v : Fin 1 → 𝔐.N => G (v 0) := G_ex.choose_spec.1

section
variable {x y z t e u v : 𝔐.N}
theorem G_def (t : 𝔐.N) : open Classical in G t = if t = node 0 (t1 t) (t2 t) (t3 t) then mov 0 0 (cons (G (t1 t)) (cons (G (t2 t)) 0)) (cons 0 (cons 1 0)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then mov 0 0 (cons (G (t1 t)) 0) (Wd (t2 t)) else if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (G (t1 t)) (G (t2 t)) (cons (G (t3 t)) 0) (cons 0 0) else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (G (t3 t)) else mov 0 0 (cons 0 0) (cons 0 0) := G_ex.choose_spec.2 t
theorem G_cc : G (cc : 𝔐.N) = mov 0 0 (cons 0 0) (cons 0 0) := by rw [G_def, if_neg cc_node, if_neg cc_node, if_neg cc_node, if_neg cc_node]
theorem G_hh : G (hh x y) = mov 0 0 (cons (G x) (cons (G y) 0)) (cons 0 (cons 1 0)) := by rw [hh, G_def, t1_node, t2_node, t3_node, if_pos rfl]
theorem G_kk : G (kk x y) = mov 0 0 (cons (G x) 0) (Wd y) := by rw [kk, G_def, t1_node, t2_node, t3_node, if_neg n10, if_pos rfl]
theorem G_ff : G (ff x y z) = mov (G x) (G y) (cons (G z) 0) (cons 0 0) := by
  rw [ff, G_def, t1_node, t2_node, t3_node, if_neg fun h => two_ne.1 (node_inj.mp h).1, if_neg fun h => two_ne.2 (node_inj.mp h).1, if_pos rfl]
theorem G_gg : G (gg x) = rai (G x) := by
  rw [gg, G_def, t1_node, t2_node, t3_node, if_neg fun h => three_ne.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.2 (node_inj.mp h).1, if_pos rfl]

theorem zero_lt_one' : (0 : 𝔐.N) < 1 := lt_of_le_of_ne _root_.zero_le one_ne.symm
theorem leng1 (a : 𝔐.N) : leng (cons a 0) = 1 := by rw [leng_cons, leng_nil, _root_.zero_add]
theorem leng2 (a b : 𝔐.N) : leng (cons a (cons b 0)) = 1 + 1 := by rw [leng_cons, leng1]
theorem ls1 (a : 𝔐.N) : Ls (cons a 0) := ls_cons.mpr ls_nil
theorem ls2 (a b : 𝔐.N) : Ls (cons a (cons b 0)) := ls_cons.mpr (ls1 b)
theorem all1 {a : 𝔐.N} (h : Leg a) : ∀ i, i < 1 → Leg (nth (cons a 0) i) := fun i hi => by
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rwa [nth_zero]
  · exact absurd (lt_of_add_lt_add_right (hi.trans_eq (_root_.zero_add _).symm)) (not_lt_zero j)
/-- **A move with one kid and the word [0] is legal, for all legal parts.** -/
theorem leg_one {p q k : 𝔐.N} : Leg (mov p q (cons k 0) (cons 0 0)) ↔ Leg p ∧ Leg q ∧ Leg k := by
  rw [leg_mov, leng1]
  constructor
  · rintro ⟨a, b, ⟨-, c⟩, -⟩; exact ⟨a, b, by have := c 0 zero_lt_one'; rwa [nth_zero] at this⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, ⟨ls1 _, all1 c⟩, ls1 _, scp_cons zero_lt_one' (scp_nil _)⟩
/-- **Its tree is b₂ of the three trees.** -/
theorem ts_one (p q k : 𝔐.N) : Rco.ts (mov p q (cons k 0) (cons 0 0)) = node (1 + 1) (Rco.ts p) (Rco.ts q) (Rco.ts k) := by
  rw [Rco.ts_mov, leng1, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, rd_cons, rd_nil, proc_nil, sA_say, leng1, if_pos zero_lt_one', nth_zero]

/-- **The source of a term is legal.** -/
theorem G_leg (h : Nt t) : Leg (G t) := by
  refine strong1 (R := fun t => Nt t → Leg (G t)) (by rdd [sig_nt.ap1, sig_leg.ap1, fn_G.app1]) (fun t ih h => ?_) t h
  rcases nt_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩ | ⟨x, rfl, a⟩
  · rw [G_cc]; exact leg_one.mpr ⟨leg_seed, leg_seed, leg_seed⟩
  · have ha := ih _ (lt_node _ _ _ _).1 a
    have hb := ih _ (lt_node _ _ _ _).2.1 b
    rw [G_hh, leg_mov, leng2]
    refine ⟨leg_seed, leg_seed, ⟨ls2 _ _, fun i hi => ?_⟩, ls2 _ _, scp_cons (zero_lt_one'.trans (lt_succ_self _)) (scp_cons ((lt_succ_self _).trans (lt_succ_self _)) (scp_nil _))⟩
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · rwa [nth_zero]
    · rw [nth_succ]; exact all1 hb j (lt_of_add_lt_add_right hi)
  · have ha := ih _ (lt_node _ _ _ _).1 a
    rw [G_kk, leg_mov, leng1]
    exact ⟨leg_seed, leg_seed, ⟨ls1 _, all1 ha⟩, ls_Wd b, scp_Wd b⟩
  · rw [G_ff]; exact leg_one.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, ih _ (lt_node _ _ _ _).2.2 c⟩
  · rw [G_gg]; exact leg_rai.mpr (ih _ (lt_node _ _ _ _).2.2 a)

/-! ### Their trees -/

/-- The tree of the source of a term. -/
noncomputable def Y (t : 𝔐.N) : 𝔐.N := Rco.ts (G t)
theorem fn_Y : Fn fun v : Fin 1 → 𝔐.N => Y (v 0) := by unfold Y; rdd [Rco.fn_ts.app1, fn_G.app1]
theorem Y_cc : Y (cc : 𝔐.N) = node (1 + 1) cc cc cc := by rw [Y, G_cc, ts_one, Rco.ts_seed]; rfl
theorem Y_ff : Y (ff x y z) = node (1 + 1) (Y x) (Y y) (Y z) := by rw [Y, G_ff, ts_one]; rfl
theorem Y_hh : Y (hh x y) = node (1 + 1) cc cc (node 0 (Y x) (Y y) (atom 0)) := by
  have l : (0 : 𝔐.N) < 1 + 1 := zero_lt_one'.trans (lt_succ_self _)
  have n : nth (cons (Rco.ts (G x)) (cons (Rco.ts (G y)) 0)) 1 = Rco.ts (G y) := by
    have := nth_succ (Rco.ts (G x)) (cons (Rco.ts (G y)) 0) (0 : 𝔐.N); rwa [_root_.zero_add, nth_zero] at this
  have r : rd (1 + 1) (cons 0 (cons 1 0)) = seq (say 0) (say (1 : 𝔐.N)) := by
    rw [rd_cons, rd_cons, rd_nil, proc_nil, proc_say, if_neg (lab_ne (𝔐 := 𝔐)).2.2.2.1]
  rw [Y, G_hh, Rco.ts_mov, leng2, r, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil,
    sA_seq, sA_say, sA_say, leng2, if_pos l, if_pos (lt_succ_self _), nth_zero, n, Rco.ts_seed]; rfl
theorem Y_kk (h : Lab y) : Y (kk x y) = node (1 + 1) cc cc (node 1 (node 0 (Y x) (Jn y) (atom 0)) (Tu y) (atom 0)) := by
  rw [Y, G_kk, Rco.ts_mov, leng1, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, tree_word h, Rco.ts_seed]; rfl
/-- The tree of the source of a term has the root b₂ or b₃. -/
theorem Y_root (h : Nt t) : Y t = node (lb (Y t)) (t1 (Y t)) (t2 (Y t)) (t3 (Y t)) ∧ (lb (Y t) = 1 + 1 ∨ lb (Y t) = 1 + 1 + 1) := by
  refine strong1 (R := fun t => Nt t → Y t = node (lb (Y t)) (t1 (Y t)) (t2 (Y t)) (t3 (Y t)) ∧ (lb (Y t) = 1 + 1 ∨ lb (Y t) = 1 + 1 + 1)) (by tdd [sig_nt.ap1, fn_Y.app1]) (fun t ih h => ?_) t h
  rcases nt_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩ | ⟨x, rfl, a⟩
  · rw [Y_cc]; simp
  · rw [Y_hh]; simp
  · rw [Y_kk b]; simp
  · rw [Y_ff]; simp
  · have k := (ih _ (lt_node _ _ _ _).2.2 a).1
    have e : Y (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Y x) := by
      rw [Y, G_gg, Rco.ts_rai, if_neg]; · rfl
      intro c; exact node_ne_atom _ _ _ _ _ (k.symm.trans c)
    rw [e]; simp
theorem Y_node (h : Nt t) : ∃ j x y z, Y t = node j x y z ∧ (j = 1 + 1 ∨ j = 1 + 1 + 1) := ⟨_, _, _, _, Y_root h⟩
theorem Y_gg (h : Nt x) : Y (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Y x) := by
  obtain ⟨j, a, b, c, e, -⟩ := Y_node h
  rw [Y, G_gg, Rco.ts_rai, if_neg]; · rfl
  intro k; exact node_ne_atom _ _ _ _ _ (e.symm.trans k)
theorem Y_atom (h : Nt t) (i : 𝔐.N) : ¬ Emb (Y t) (atom i) := by obtain ⟨j, a, b, c, e, -⟩ := Y_node h; rw [e]; exact not_atom
theorem Y_no_ex (h : Nt t) (he : Ex e) : ¬ Emb (Y t) e := by
  obtain ⟨j, a, b, c, k, l | l⟩ := Y_node h <;> rw [k, l]
  · exact no_ex he two_ne.1 two_ne.2
  · exact no_ex he three_ne.1 three_ne.2.1

/-- u is a sum or a power, W the third branch of its tree. -/
def Sp (u W : 𝔐.N) : Prop := (u = hh (t1 u) (t2 u) ∧ Nt (t1 u) ∧ Nt (t2 u) ∧ W = node 0 (Y (t1 u)) (Y (t2 u)) (atom 0)) ∨
  (u = kk (t1 u) (t2 u) ∧ Nt (t1 u) ∧ Lab (t2 u) ∧ W = node 1 (node 0 (Y (t1 u)) (Jn (t2 u)) (atom 0)) (Tu (t2 u)) (atom 0))
theorem sig_sp : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Sp (v 0) (v 1) := by unfold Sp hh kk cc; tdd [sig_nt.ap1, sig_lab.ap1, fn_Y.app1, fn_Jn.app1, fn_Tu.app1]
/-- W contains the tree of a term. -/
theorem sp_no (h : Sp u t) : (∀ i, ¬ Emb t (atom i)) ∧ ∀ e, Ex e → ¬ Emb t e := by
  rcases h with ⟨-, a, b, rfl⟩ | ⟨-, a, b, rfl⟩
  · exact ⟨fun i => not_atom, fun e he k => Y_no_ex a he (emb_sub k).1⟩
  · exact ⟨fun i => not_atom, fun e he k => Y_no_ex a he (emb_sub (emb_sub k).1).1⟩

/-- **The trees of the sources of terms make no false embedding.** -/
theorem Y_refl (hu : Nt u) (hv : Nt v) (h : Emb (Y u) (Y v)) : Emb u v := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  have key : ∀ v u : 𝔐.N, Nt v → Nt u → (Emb (Y u) (Y v) → Emb u v) ∧ (Sp u (t3 (Y u)) → Emb (t3 (Y u)) (Y v) → Emb u v) := by
    refine strong2 (by tdd [sig_nt.ap1, sig_emb.ap2, fn_Y.app1, sig_sp.ap2]) fun v ih u hv hu => ?_
    have B : Sp u (t3 (Y u)) → Emb (t3 (Y u)) (Y v) → Emb u v := by
      intro s
      obtain ⟨na, ne⟩ := sp_no s
      have sub {v' : 𝔐.N} (l : v' < v) (k : Nt v') (h : Emb (t3 (Y u)) (Y v')) : Emb u v' := (ih _ l u k hu).2 s h
      generalize t3 (Y u) = W at s na ne sub ⊢
      -- W has not the symbol j
      have root {j a b c x' y' z' : 𝔐.N} (h0 : j ≠ 0) (h1 : j ≠ 1) (e : W = node j x' y' z') : False := by
        rcases s with ⟨-, -, -, k⟩ | ⟨-, -, -, k⟩ <;> rw [k, node_inj] at e
        · exact h0 e.1.symm
        · exact h1 e.1.symm
      intro h
      rcases nt_cases hv with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩ | ⟨x, rfl, a⟩
      · rw [Y_cc, emb_node] at h
        rcases h with h | h | h | ⟨x', y', z', e, -⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · exact absurd h (na _)
        · exact (root (a := 0) (b := 0) (c := 0) two_ne.1 two_ne.2 e).elim
      · have la : x < hh x y := (lt_node _ _ _ _).1
        have lb : y < hh x y := (lt_node _ _ _ _).2.1
        rw [Y_hh, emb_node] at h
        rcases h with h | h | h | ⟨x', y', z', e, -⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · rcases emb_node.mp h with h | h | h | ⟨x', y', z', e, h1, h2, -⟩
          · exact emb_in (.inl (sub la a h))
          · exact emb_in (.inr (.inl (sub lb b h)))
          · exact absurd h (na _)
          · rcases s with ⟨k0, k1, k2, k⟩ | ⟨-, -, -, k⟩ <;> rw [k, node_inj] at e
            · obtain ⟨-, rfl, rfl, -⟩ := e
              rw [k0]; exact emb_nn.mpr (.inr ⟨rfl, (ih _ la _ a k1).1 h1, (ih _ lb _ b k2).1 h2, emb_atom.mpr rfl⟩)
            · exact absurd e.1.symm n1
        · exact (root (a := 0) (b := 0) (c := 0) two_ne.1 two_ne.2 e).elim
      · have la : x < kk x y := (lt_node _ _ _ _).1
        have eJ := (Jn_dead b).1
        have eT := (Tu_ex' b).1
        rw [Y_kk b, emb_node] at h
        rcases h with h | h | h | ⟨x', y', z', e, -⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · rcases emb_node.mp h with h | h | h | ⟨x', y', z', e, h1, h2, -⟩
          · rcases emb_node.mp h with h | h | h | ⟨x', y', z', e, h1, h2, -⟩
            · exact emb_in (.inl (sub la a h))
            · exact absurd h (ne _ eJ)
            · exact absurd h (na _)
            · rcases s with ⟨k0, k1, k2, k⟩ | ⟨-, -, -, k⟩ <;> rw [k, node_inj] at e
              · obtain ⟨-, rfl, rfl, -⟩ := e; exact absurd h2 (Y_no_ex k2 eJ)
              · exact absurd e.1.symm n1
          · exact absurd h (ne _ eT)
          · exact absurd h (na _)
          · rcases s with ⟨-, -, -, k⟩ | ⟨k0, k1, k2, k⟩ <;> rw [k, node_inj] at e
            · exact absurd e.1 n1
            · obtain ⟨-, rfl, rfl, -⟩ := e
              have : Emb (Y (t1 u)) (Y x) := by
                rcases emb_nn.mp h1 with (h | h | h) | ⟨-, h, -⟩
                · exact (emb_sub h).1
                · exact absurd (emb_sub h).1 (Y_no_ex k1 eJ)
                · exact absurd h not_atom
                · exact h
              rw [k0]; exact emb_nn.mpr (.inr ⟨rfl, (ih _ la _ a k1).1 this, Tu_refl k2 b h2, emb_atom.mpr rfl⟩)
        · exact (root (a := 0) (b := 0) (c := 0) two_ne.1 two_ne.2 e).elim
      · obtain ⟨la, lb, lc⟩ : x < ff x y z ∧ y < ff x y z ∧ z < ff x y z := lt_node _ _ _ _
        rw [Y_ff, emb_node] at h
        rcases h with h | h | h | ⟨x', y', z', e, -⟩
        · exact emb_in (.inl (sub la a h))
        · exact emb_in (.inr (.inl (sub lb b h)))
        · exact emb_in (.inr (.inr (sub lc c h)))
        · exact (root (a := 0) (b := 0) (c := 0) two_ne.1 two_ne.2 e).elim
      · have la : x < gg x := (lt_node _ _ _ _).2.2
        rw [Y_gg a, emb_node] at h
        rcases h with h | h | h | ⟨x', y', z', e, -⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · exact emb_in (.inr (.inr (sub la a h)))
        · exact (root (a := 0) (b := 0) (c := 0) three_ne.1 three_ne.2.1 e).elim
    refine ⟨?_, B⟩
    -- a tree with the root b₂ or b₃ goes into the tree of a smaller term, or to the root
    have down {j p q r : 𝔐.N} (E : Y u = node j p q r) (h0 : j ≠ 0) (h1 : j ≠ 1) (h : Emb (Y u) (Y v)) : Emb u v ∨ Emb p cc ∨
        (∃ x y z, v = ff x y z ∧ j = 1 + 1 ∧ Nt x ∧ Nt y ∧ Nt z ∧ Emb p (Y x) ∧ Emb q (Y y) ∧ Emb r (Y z)) ∨ ∃ x, v = gg x ∧ j = 1 + 1 + 1 ∧ Nt x ∧ Emb r (Y x) := by
      have na := Y_atom hu
      have ne {e : 𝔐.N} (k : Ex e) := Y_no_ex hu k
      have sub {v' : 𝔐.N} (l : v' < v) (k : Nt v') (h : Emb (Y u) (Y v')) : Emb u v' := (ih _ l u k hu).1 h
      rcases nt_cases hv with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩ | ⟨x, rfl, a⟩
      · rw [Y_cc] at h
        rw [E] at h na
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
        exacts [absurd h (na _), absurd h (na _), absurd h (na _), .inr (.inl h)]
      · have la : x < hh x y := (lt_node _ _ _ _).1
        have lb : y < hh x y := (lt_node _ _ _ _).2.1
        have sa := sub la a
        have sb := sub lb b
        rw [Y_hh] at h
        rw [E] at h na sa sb
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
          · exact .inl (emb_in (.inl (sa h)))
          · exact .inl (emb_in (.inr (.inl (sb h))))
          · exact absurd h (na _)
          · exact absurd e h0
        · exact .inr (.inl h)
      · have la : x < kk x y := (lt_node _ _ _ _).1
        have sa := sub la a
        have eJ := ne (Jn_dead b).1
        have eT := ne (Tu_ex' b).1
        rw [Y_kk b] at h
        rw [E] at h na sa eJ eT
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
          · rcases emb_nn.mp h with (h | h | h) | ⟨e, -⟩
            · exact .inl (emb_in (.inl (sa h)))
            · exact absurd h eJ
            · exact absurd h (na _)
            · exact absurd e h0
          · exact absurd h eT
          · exact absurd h (na _)
          · exact absurd e h1
        · exact .inr (.inl h)
      · obtain ⟨la, lb, lc⟩ : x < ff x y z ∧ y < ff x y z ∧ z < ff x y z := lt_node _ _ _ _
        have sa := sub la a
        have sb := sub lb b
        have sc := sub lc c
        rw [Y_ff] at h
        rw [E] at h sa sb sc
        rcases emb_nn.mp h with (h | h | h) | ⟨e, h⟩
        · exact .inl (emb_in (.inl (sa h)))
        · exact .inl (emb_in (.inr (.inl (sb h))))
        · exact .inl (emb_in (.inr (.inr (sc h))))
        · exact .inr (.inr (.inl ⟨_, _, _, rfl, e, a, b, c, h⟩))
      · have la : x < gg x := (lt_node _ _ _ _).2.2
        have sa := sub la a
        rw [Y_gg a] at h
        rw [E] at h na sa
        rcases emb_nn.mp h with (h | h | h) | ⟨e, -, -, h⟩
        · exact absurd h (na _)
        · exact absurd h (na _)
        · exact .inl (emb_in (.inr (.inr (sa h))))
        · exact .inr (.inr (.inr ⟨_, rfl, e, a, h⟩))
    intro h
    rcases nt_cases hu with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩ | ⟨x, rfl, a⟩
    · exact c_emb sig_all sig_lab hv
    · have p : t1 (hh x y) = x ∧ t2 (hh x y) = y := by unfold hh; rw [t1_node, t2_node]; exact ⟨rfl, rfl⟩
      rw [Y_hh] at B h
      rw [t3_node] at B
      exact B (.inl (by rw [p.1, p.2]; exact ⟨rfl, a, b, rfl⟩)) (emb_sub h).2.2
    · have p : t1 (kk x y) = x ∧ t2 (kk x y) = y := by unfold kk; rw [t1_node, t2_node]; exact ⟨rfl, rfl⟩
      rw [Y_kk b] at B h
      rw [t3_node] at B
      exact B (.inr (by rw [p.1, p.2]; exact ⟨rfl, a, b, rfl⟩)) (emb_sub h).2.2
    · rcases down Y_ff two_ne.1 two_ne.2 h with h | h | ⟨x', y', z', rfl, -, k1, k2, k3, h1, h2, h3⟩ | ⟨_, -, e, -⟩
      · exact h
      · exact absurd h (Y_atom a _)
      · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
        exact emb_nn.mpr (.inr ⟨rfl, (ih _ la _ k1 a).1 h1, (ih _ lb _ k2 b).1 h2, (ih _ lc _ k3 c).1 h3⟩)
      · exact absurd e n6
    · rcases down (Y_gg a) three_ne.1 three_ne.2.1 h with h | h | ⟨_, _, _, -, e, -⟩ | ⟨x', rfl, -, k, h⟩
      · exact h
      · exact absurd (atom_inj.mp (emb_atom.mp h)) n2
      · exact absurd e.symm n6
      · have la : x' < gg x' := (lt_node _ _ _ _).2.2
        exact emb_nn.mpr (.inr ⟨rfl, emb_atom.mpr rfl, emb_atom.mpr rfl, (ih _ la _ k a).1 h⟩)
  exact (key v u hv hu).1 h
end

/-! ### The equivalence -/

/-- **If each sequence of recognized tapes has a good pair under covering, then each sequence in `Nt` has a good pair**, in every model of RCA₀. Only tapes that are proper lists are used. -/
theorem cov_good_nt (w : GoodPairs {U : 𝔐.N | Ls U ∧ Rcg U} Cov) : GoodPairs {t : 𝔐.N | Nt t} Emb := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun t => app stm (RR 0 (G t))) (by rdd [fn_app.app2, fn_RR.app2, fn_G.app1])
  have L {t : 𝔐.N} (k : Nt t) : Ls (app stm (RR 0 (G t))) := Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (G_leg k) 0).1.1
  have R {t : 𝔐.N} (k : Nt t) := Urd.prs_rows (G_leg k)
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {t : 𝔐.N | Nt t}) (fun t k => by rw [v]; exact ⟨L k, (R k).1⟩) F f dom
  rw [v, v] at e
  exact ⟨i, j, l, Y_refl (dom i) (dom j) ((Rco.cov_rows (G_leg (dom i)) (G_leg (dom j)) (R (dom i)).2.symm (R (dom j)).2.symm (L (dom i)) (L (dom j)) (R (dom i)).1 (R (dom j)).1).mp e)⟩
/-- **The covering principle for recognized tapes is Kruskal's theorem for the terms in `Nt`**, in every model of RCA₀. -/
theorem cov_iff_nt : GoodPairs {U : 𝔐.N | Rcg U} Cov ↔ GoodPairs {t : 𝔐.N | Nt t} Emb :=
  ⟨fun w => cov_good_nt fun F f dom => w F f fun n => (dom n).2, good_cov⟩
/-- The same for the recognized tapes that are proper lists. So the two forms of the covering principle are equivalent. -/
theorem cov_iff_ls : GoodPairs {U : 𝔐.N | Ls U ∧ Rcg U} Cov ↔ GoodPairs {t : 𝔐.N | Nt t} Emb :=
  ⟨cov_good_nt, fun w F f dom => good_cov w F f fun n => (dom n).2⟩

/-! ### No map of all terms -/

/-- **T is good, S contains T and an element y that is embedded in no element of T. Then no function of the model maps S to T without false embeddings.** The iterates y, F y, F (F y), … have no good pair. -/
theorem no_map {S T : 𝔐.N → Prop} {E : 𝔐.N → 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0)) (hE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (w : GoodPairs {x | T x} E) (sub : ∀ x, T x → S x)
    {y : 𝔐.N} (hy : S y) (far : ∀ x, T x → ¬ E y x) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ x, S x → T (f.val x)) ∧ ∀ x x', S x → S x' → E (f.val x) (f.val x') → E x x' := by
  rintro ⟨F, f, into, refl⟩
  have hf : Fn fun v : Fin 1 → 𝔐.N => f.val (v 0) := ⟨(IsFun.graph f (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
  obtain ⟨P, p, p0, ps⟩ := rec_ex (R := fun _ x x' => x' = f.val x) (by rdd [hf.app1]) (P := S) hS (a := y) hy fun _ x hx => ⟨_, sub _ (into x hx), rfl⟩
  have hp : Fn fun v : Fin 1 → 𝔐.N => p.val (v 0) := ⟨(IsFun.graph p (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
  have inT (n : 𝔐.N) : T (p.val (n + 1)) := by rw [(ps n).2]; exact into _ (ps n).1
  have bad : ∀ i j : 𝔐.N, i < j → ¬ E (p.val i) (p.val j) := by
    refine strong2 (by rdd [hE.ap2, hp.app1]) fun i ih j l e => ?_
    obtain ⟨m, rfl⟩ := (zero_or_succ j).resolve_left fun h => not_lt_zero i (h ▸ l)
    rcases zero_or_succ i with rfl | ⟨k, rfl⟩
    · rw [p0] at e; exact far _ (inT m) e
    · rw [(ps k).2, (ps m).2] at e
      exact ih k (lt_succ_self k) m (lt_of_add_lt_add_right l) (refl _ _ (ps k).1 (ps m).1 e)
  obtain ⟨Q, q, v⟩ := fn_set (𝔐 := 𝔐) (g := fun n => p.val (n + 1)) (by rdd [hp.app1])
  obtain ⟨i, j, l, e⟩ := w Q q fun n => by rw [v]; exact inT n
  rw [v, v] at e
  exact bad _ _ (add_lt_add_left l 1) e

/-- The term k(c, g(c)): the second place of k holds a g. -/
def kg : 𝔐.N := kk cc (gg cc)
theorem kg_fu : Fu (kg : 𝔐.N) := (cx_kk sig_all sig_all).mpr ⟨trivial, trivial, cx_cc sig_all sig_all, (cx_gg sig_all sig_all).mpr ⟨trivial, cx_cc sig_all sig_all⟩⟩
theorem gg_lab {e : 𝔐.N} (h : Lab e) : ¬ Emb (gg cc) e := by
  obtain ⟨-, -, n3, -, n5, -⟩ := lab_ne (𝔐 := 𝔐)
  refine strong1 (R := fun e => Lab e → ¬ Emb (gg cc) e) (by rdd [sig_lab.ap1, sig_emb.ap2]) (fun e ih h k => ?_) e h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · exact not_atom k
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, n3 e.symm]
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, n5 e.symm]
/-- **k(c, g(c)) is embedded in no term of `Nt`.** -/
theorem kg_far {t : 𝔐.N} (h : Nt t) : ¬ Emb kg t := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  refine strong1 (R := fun t => Nt t → ¬ Emb kg t) (by rdd [sig_nt.ap1, sig_emb.ap2]) (fun t ih h k => ?_) t h
  rcases nt_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩ | ⟨x, rfl, a⟩
  · exact not_atom k
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, not_atom h, n1 e.symm]
  · rcases emb_nn.mp k with (h | h | h) | ⟨-, -, h, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 (lab_nt b) h, not_atom h, gg_lab b h]
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [ih _ (lt_node _ _ _ _).1 a h, ih _ (lt_node _ _ _ _).2.1 b h, ih _ (lt_node _ _ _ _).2.2 c h, n4 e]
  · rcases emb_nn.mp k with (h | h | h) | ⟨e, -⟩
    exacts [not_atom h, not_atom h, ih _ (lt_node _ _ _ _).2.2 a h, n5 e]
/-- **If the covering principle holds, no function of the model maps all terms over c, g, h, k, f to `Nt` without false embeddings.** -/
theorem no_map_fu (w : GoodPairs {U : 𝔐.N | Rcg U} Cov) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ x, Fu x → Nt (f.val x)) ∧ ∀ x x', Fu x → Fu x' → Emb (f.val x) (f.val x') → Emb x x' :=
  no_map sig_fu sig_emb (cov_iff_nt.mp w) (fun _ => nt_fu) kg_fu fun _ => kg_far

end LogicUnity.CrossRepo.WeakBase.Ktc
