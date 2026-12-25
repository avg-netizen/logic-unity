import LogicUnity.CrossRepo.RoadWeakBaseFinSepMain

/-!
# WEAK BASE, the finite form of covering for recognized tapes implies the finite form of Kruskal's theorem for the terms over c, g, h, f

In every model of RCA₀, then as a derivation in RCA₀.
* `one_rows`, `two_rows`, `cc_rows`: the number of rows of the sources `Ktc.G t` of terms, by recursion on t. **`rows_le`**: at most 2^(4(k + |t| + 1)²) at the stage k, |t| the number of symbols.
* `gi cc n` is the term gⁿ(c); its tape has 12n + 42 rows (`gi_rows`): linear in n.
* `pad t P Q R` = f(t, g^P(c), h(g^Q(c), g^R(c))). **`pad_emb`**: if one such term is embedded in another one, then t is embedded in t′; and if t = t′, then P ≤ P′, Q ≤ Q′ and R ≤ R′.
* **`fou_of_flm`**: `Fnl.Flm` implies `Fin3 Fou`. A bad sequence of terms with at most k + i symbols has tapes with exponentially many rows; it is slowed down with `pad` and the numbers of `clock` and `beat`.
* **`flm_fou_prv`**: RCA₀ derives `flmArSent ⟹ fouSent`. The converse is not claimed.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 sy fn_sy sy_gg sy_ff sy_cc)
open LogicUnity.CrossRepo.WeakBase.Fsp.Tib (sy_hh)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou fo_iff fo_nt)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh ff emb_nn not_atom G_cc G_gg G_hh G_ff G_leg Y_refl)
open LogicUnity.CrossRepo.WeakBase.Feq (wn wn_kid wn_nil lb_eq le_wit G_step G_mono one_le_G nu5)
open LogicUnity.CrossRepo.WeakBase.WoK (gi fn_gi gi_zero gi_succ)

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c k p q r s t t' x y z m n P Q R P' Q' R' : 𝔐.N}

/-! ### The number of rows -/

theorem leng_one (z : 𝔐.N) : leng (cons z 0) = 1 := by rw [leng_cons, leng_nil, _root_.zero_add]
theorem one_rows (k p q z : 𝔐.N) : leng (RR k (mov p q (cons z 0) (cons 0 0))) = 3 * leng (RR k p) + 2 * leng (RR k q) + leng (RR k z) + 12 * (k + 1) := by
  rw [Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, Urd.blk]
  change _ + (_ + wn _ _) = _
  rw [leng_one, wn_kid (lt_succ_self 0 |>.trans_eq (_root_.zero_add 1)), wn_nil, Urd.leng_Lb, Urd.nth_Rl _ _ _ (by rw [leng_one]; exact (lt_succ_self 0).trans_eq (_root_.zero_add 1)), nth_zero]
  change _ + (Feq.lb k _ _ + (Feq.lb k _ _ + _ + 0)) = _
  rw [lb_eq]; ring
theorem two_rows (k p q x y : 𝔐.N) : leng (RR k (mov p q (cons x (cons y 0)) (cons 0 (cons 1 0)))) = 4 * leng (RR k p) + 3 * leng (RR k q) + leng (RR k x) + leng (RR k y) + 18 * (k + 1) := by
  have l2 : leng (cons x (cons y 0)) = 1 + 1 := by rw [leng_cons, leng_one]
  have h0 : (0 : 𝔐.N) < 1 + 1 := ((lt_succ_self 0).trans_eq (_root_.zero_add 1)).trans (lt_succ_self 1)
  have h1 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
  rw [Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, Urd.blk]
  change _ + (_ + wn _ _) = _
  rw [l2, wn_kid h0, wn_kid h1, wn_nil, Urd.leng_Lb, Urd.nth_Rl _ _ _ (by rw [l2]; exact h0), Urd.nth_Rl _ _ _ (by rw [l2]; exact h1), nth_zero,
    show nth (cons x (cons y 0)) 1 = y by rw [show (1 : 𝔐.N) = 0 + 1 by rw [_root_.zero_add], nth_succ, nth_zero]]
  change _ + (Feq.lb k _ _ + (Feq.lb k _ _ + _ + (Feq.lb k _ _ + _ + 0))) = _
  rw [lb_eq]; ring
theorem seed_rows (k : 𝔐.N) : leng (RR k 0) = 5 := by rw [RR_seed, Urd.leng_fac, nu5]
/-- The rows of c at the stage k. -/
theorem cc_rows (k : 𝔐.N) : leng (RR k (Ktc.G cc)) = 12 * k + 42 := by rw [G_cc, one_rows, seed_rows]; ring

/-- **The number of rows of the source of a term** with at most `sy t` symbols, at the stage k. -/
theorem rows_le (t k : 𝔐.N) (h : Fou t) : leng (RR k (Ktc.G t)) ≤ Feq.G (k + sy t + 1) := by
  revert h
  refine strong2 (R := fun t k => Fou t → leng (RR k (Ktc.G t)) ≤ Feq.G (k + sy t + 1)) (by rdd [FinSep.sig_fo.ap1, fn_leng.app1, fn_RR.app2, Ktc.fn_G.app1, Feq.fn_G.app1, fn_sy.app1]) (fun t ih k h => ?_) t k
  rcases fo_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · rw [cc_rows, sy_cc]
    refine le_trans ?_ (G_step (k + 1))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl (one_le_G _))
    exact le_wit (16 * k * k + 52 * k + 22) (by ring)
  · have := ih x (lt_node _ _ _ _).2.2 (k + 1) hx
    rw [G_gg, RR_rai, sy_gg]
    exact this.trans (G_mono (le_of_eq (by ring)))
  · obtain ⟨lx, ly, -⟩ : x < hh x y ∧ y < hh x y ∧ _ := lt_node _ _ _ _
    have a := ih x lx k hx
    have b := ih y ly k hy
    rw [G_hh, two_rows, seed_rows, sy_hh]
    generalize sy x = X at *
    generalize sy y = Y at *
    have a := a.trans (G_mono (le_wit (Y + 1) (by ring) : k + X + 1 ≤ k + X + Y + 1 + 1))
    have b := b.trans (G_mono (le_wit (X + 1) (by ring) : k + Y + 1 ≤ k + X + Y + 1 + 1))
    have o := one_le_G (k + X + Y + 1 + 1)
    have e : k + (1 + X + Y + 1) + 1 = (k + X + Y + 1 + 1) + 1 := by ring
    rw [e]
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + 1 + 1) = g at *
    refine (add_le_add (add_le_add (add_le_add_right a _) b) le_rfl).trans ?_
    calc 4 * 5 + 3 * 5 + g + g + 18 * (k + 1) = 2 * g + (18 * k + 53) * 1 := by ring
      _ ≤ 2 * g + (18 * k + 53) * g := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
      _ = (18 * k + 55) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k + X + Y) * (k + X + Y) + 78 * k + 96 * X + 96 * Y + 89) (by ring)) le_rfl
  · obtain ⟨lx, ly, lz⟩ : x < ff x y z ∧ y < ff x y z ∧ z < ff x y z := lt_node _ _ _ _
    have a := ih x lx k hx
    have b := ih y ly k hy
    have c := ih z lz k hz
    rw [G_ff, one_rows, sy_ff]
    generalize sy x = X at *
    generalize sy y = Y at *
    generalize sy z = Z at *
    have a := a.trans (G_mono (le_wit (Y + Z) (by ring) : k + X + 1 ≤ k + X + Y + Z + 1))
    have b := b.trans (G_mono (le_wit (X + Z) (by ring) : k + Y + 1 ≤ k + X + Y + Z + 1))
    have c := c.trans (G_mono (le_wit (X + Y) (by ring) : k + Z + 1 ≤ k + X + Y + Z + 1))
    have o := one_le_G (k + X + Y + Z + 1)
    have e : k + (1 + X + Y + Z) + 1 = (k + X + Y + Z + 1) + 1 := by ring
    rw [e]
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + Z + 1) = g at *
    refine (add_le_add (add_le_add (add_le_add (mul_le _ _ _ _ le_rfl a) (mul_le _ _ _ _ le_rfl b)) c) le_rfl).trans ?_
    calc 3 * g + 2 * g + g + 12 * (k + 1) = 6 * g + (12 * k + 12) * 1 := by ring
      _ ≤ 6 * g + (12 * k + 12) * g := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
      _ = (12 * k + 18) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k + X + Y + Z) * (k + X + Y + Z) + 52 * k + 64 * X + 64 * Y + 64 * Z + 46) (by ring)) le_rfl

/-! ### The terms gⁿ(c) -/

theorem gi_fo (n : 𝔐.N) : Fou (gi cc n) := by
  refine strong1 (R := fun n => Fou (gi cc n)) (by rdd [FinSep.sig_fo.ap1, fn_gi.app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero]; exact fo_iff.mpr (.inl rfl)
  · rw [gi_succ]; exact fo_iff.mpr (.inr (.inl ⟨_, rfl, ih n (lt_succ_self n)⟩))
theorem gi_stage (n k : 𝔐.N) : leng (RR k (Ktc.G (gi cc n))) = 12 * (k + n) + 42 := by
  refine strong2 (R := fun n k => leng (RR k (Ktc.G (gi cc n))) = 12 * (k + n) + 42) (by gdd [fn_leng.app1, fn_RR.app2, Ktc.fn_G.app1, fn_gi.app2]) (fun n ih k => ?_) n k
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero, cc_rows]; ring
  · rw [gi_succ, G_gg, RR_rai, ih n (lt_succ_self n)]; ring
theorem gi_rows (n : 𝔐.N) : leng (RR 0 (Ktc.G (gi cc n))) = 12 * n + 42 := by rw [gi_stage, _root_.zero_add]
/-- Only c and terms with the root g go into gⁿ(c). -/
theorem gi_no {j : 𝔐.N} (hj : j ≠ 1 + 1 + 1) (x y z n : 𝔐.N) : ¬ Emb (node j x y z) (gi cc n) := by
  refine strong1 (R := fun n => ¬ Emb (node j x y z) (gi cc n)) (by rdd [sig_emb.ap2, fn_gi.app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero]; exact not_atom
  · rw [gi_succ]
    intro h
    rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    exacts [not_atom h, not_atom h, ih n (lt_succ_self n) h, hj h]
theorem gi_le (h : Emb (gi cc m) (gi cc n)) : m ≤ n := by
  revert h
  refine strong2 (R := fun n m => Emb (gi cc m) (gi cc n) → m ≤ n) (by rdd [sig_emb.ap2, fn_gi.app2]) (fun n ih m h => ?_) n m
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact _root_.zero_le
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero, gi_succ] at h; exact absurd h not_atom
  rw [gi_succ cc m, gi_succ cc n] at h
  rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
  · exact absurd h not_atom
  · exact absurd h not_atom
  · exact (ih n (lt_succ_self n) (m + 1) (by rw [gi_succ]; exact h)).trans le_self_add
  · exact add_le_add_left (ih n (lt_succ_self n) _ h) 1

/-! ### Padding -/

theorem node_mono {j a b c a' b' c' : 𝔐.N} (h : a ≤ a') (k : b ≤ b') (l : c ≤ c') : node j a b c ≤ node j a' b' c' := by
  unfold node
  exact cons_mono le_rfl (cons_mono h (cons_mono k l))
/-- An embedded term has a smaller or equal code. -/
theorem emb_le (h : Emb s t) : s ≤ t := by
  revert h
  refine strong2 (R := fun t s => Emb s t → s ≤ t) (by rdd [sig_emb.ap2]) (fun t ih s h => ?_) t s
  rcases Ktc.emb_shape h with ⟨i, rfl⟩ | ⟨j, x, y, z, rfl⟩
  · exact (emb_atom.mp h).le
  · obtain ⟨lx, ly, lz⟩ := lt_node j x y z
    rcases emb_node.mp h with h | h | h | ⟨x', y', z', rfl, h1, h2, h3⟩
    exacts [(ih x lx s h).trans lx.le, (ih y ly s h).trans ly.le, (ih z lz s h).trans lz.le, node_mono (ih x lx _ h1) (ih y ly _ h2) (ih z lz _ h3)]

/-- **f(t, g^P(c), h(g^Q(c), g^R(c))).** -/
noncomputable def pad (t P Q R : 𝔐.N) : 𝔐.N := ff t (gi cc P) (hh (gi cc Q) (gi cc R))
theorem fn_pad : Fn fun v : Fin 4 → 𝔐.N => pad (v 0) (v 1) (v 2) (v 3) := by unfold pad ff hh cc; rdd [fn_gi.app2]
theorem pad_fo (h : Fou t) (P Q R : 𝔐.N) : Fou (pad t P Q R) :=
  fo_iff.mpr (.inr (.inr (.inr ⟨_, _, _, rfl, h, gi_fo _, fo_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, gi_fo _, gi_fo _⟩)))⟩)))
theorem pad_rows (t P Q R : 𝔐.N) : leng (RR 0 (Ktc.G (pad t P Q R))) = 3 * leng (RR 0 (Ktc.G t)) + 24 * P + 12 * Q + 12 * R + 233 := by
  rw [pad, G_ff, one_rows, G_hh, two_rows, seed_rows, gi_rows, gi_rows, gi_rows]; ring
/-- **What an embedding of padded terms gives.** -/
theorem pad_emb (h : Emb (pad t P Q R) (pad t' P' Q' R')) : Emb t t' ∧ (t = t' → P ≤ P' ∧ Q ≤ Q' ∧ R ≤ R') := by
  have n2 : (1 + 1 : 𝔐.N) ≠ 1 + 1 + 1 := fun h => three_ne.2.2 h.symm
  have n0 : (0 : 𝔐.N) ≠ 1 + 1 + 1 := fun h => three_ne.1 h.symm
  rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, h3⟩
  · exact ⟨(Ktc.emb_sub h).1, fun e => absurd (emb_le h) (not_le_of_gt (by rw [← e]; exact (lt_node _ _ _ _).1))⟩
  · exact absurd h (gi_no n2 _ _ _ _)
  · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    exacts [absurd h (gi_no n2 _ _ _ _), absurd h (gi_no n2 _ _ _ _), absurd h not_atom, absurd h two_ne.1]
  · refine ⟨h1, fun _ => ⟨gi_le h2, ?_⟩⟩
    rcases emb_nn.mp h3 with (h | h | h) | ⟨-, a, b, -⟩
    exacts [absurd h (gi_no n0 _ _ _ _), absurd h (gi_no n0 _ _ _ _), absurd h not_atom, ⟨gi_le a, gi_le b⟩]

/-! ### The finite forms -/

/-- **The finite form of covering for recognized tapes implies the finite form of Kruskal's theorem for the terms over c, g, h, f.** -/
theorem fou_of_flm (w : Fnl.Flm 𝔐) : Fin3 (𝔐 := 𝔐) Fou := by
  intro k
  by_contra bad
  push Not at bad
  obtain ⟨k1, h1⟩ := Feq.G_hh (k + 1)
  obtain ⟨K1, I, P, Q, hI, hP, hQ, cl⟩ := Gts.Fns.clock k1
  obtain ⟨S, R, hS, hR, bt⟩ := Ftm.beat (11 : 𝔐.N)
  obtain ⟨n, hn⟩ := w (12 * K1 + 368)
  obtain ⟨s, hs, b⟩ := bad (12 * K1 + 368 + n)
  have IK i : I i ≤ K1 + i := (le_add_self.trans ((le_self_add.trans (Fnf.lt_pw le_rfl _)).trans (Feq.pw_two_G (k + 1 + I i)))).trans ((h1 (I i)).trans ((le_self_add.trans le_self_add).trans (cl i).1))
  have St t : S t ≤ t := (le_wit (S t * 11) (by ring) : S t ≤ S t * (11 + 1)).trans (bt t).1
  have lt {t : 𝔐.N} (l : t < n) : I (S t) < 12 * K1 + 368 + n :=
    (IK _).trans_lt (add_lt_add_of_le_of_lt (le_wit (11 * K1 + 368) (by ring)) ((St t).trans_lt l))
  -- the padded terms
  let u (t : 𝔐.N) : 𝔐.N := pad (ent s (I (S t))) (P (S t)) (Q (S t)) (R t)
  have hu : Fn fun v : Fin 1 → 𝔐.N => u (v 0) := by simp only [u]; rdd [fn_pad.app4, hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1]
  have fo {t : 𝔐.N} (l : t < n) : Fou (u t) := pad_fo (hs _ (lt l)).1 _ _ _
  have hT : Fn fun v : Fin 1 → 𝔐.N => app stm (RR 0 (Ktc.G (u (v 0)))) := by rdd [fn_app.app2, fn_RR.app2, Ktc.fn_G.app1, hu.app1]
  have L {t : 𝔐.N} (k : Fou t) : Ls (app stm (RR 0 (Ktc.G t))) := Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (G_leg (fo_nt k)) 0).1.1
  have Rw {t : 𝔐.N} (k : Fou t) := Urd.prs_rows (G_leg (fo_nt k))
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun t => app stm (RR 0 (Ktc.G (u t)))) hT n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n fun t => app stm (RR 0 (Ktc.G (u t)))) fun t l => by
    rw [val t l]
    refine ⟨L (fo l), (Rw (fo l)).1, ?_⟩
    obtain ⟨f1, f2⟩ := hs _ (lt l)
    have r1 : leng (RR 0 (Ktc.G (ent s (I (S t))))) ≤ Fnl.hh k1 (I (S t)) :=
      (rows_le _ 0 f1).trans ((G_mono (by rw [_root_.zero_add]; exact (add_le_add_left f2 1).trans (le_of_eq (by ring)))).trans (h1 _))
    have c1 := (cl (S t)).1
    obtain ⟨b1, b2, -⟩ := bt t
    have st : leng (stm : 𝔐.N) = 3 := by rw [Urd.ls_stm.2, Feq.nu3]
    rw [Skl.leng_app, st]
    simp only [u]
    rw [pad_rows]
    generalize leng (RR 0 (Ktc.G (ent s (I (S t))))) = r at *
    generalize Fnl.hh k1 (I (S t)) = g at *
    calc 3 + (3 * r + 24 * P (S t) + 12 * Q (S t) + 12 * R t + 233) ≤ 3 + (3 * g + 24 * P (S t) + 12 * Q (S t) + 12 * 11 + 233) :=
          add_le_add_right (add_le_add_left (add_le_add (add_le_add_left (add_le_add_left (mul_le _ _ _ _ le_rfl r1) _) _) (mul_le _ _ _ _ le_rfl b2)) _) _
      _ ≤ 12 * (g + (1 + 1) * P (S t) + Q (S t)) + 368 := le_wit (9 * g) (by ring)
      _ ≤ 12 * (K1 + S t) + 368 := add_le_add_left (mul_le _ _ _ _ le_rfl c1) _
      _ = 12 * K1 + 368 + S t * (11 + 1) := by ring
      _ ≤ _ := add_le_add_right b1 _
  rw [val i (l.trans l'), val j l'] at cv
  have hi := fo (l.trans l')
  have hj := fo l'
  have e := Y_refl (fo_nt hi) (fo_nt hj) ((Rco.cov_rows (G_leg (fo_nt hi)) (G_leg (fo_nt hj)) (Rw hi).2.symm (Rw hj).2.symm (L hi) (L hj) (Rw hi).1 (Rw hj).1).mp cv)
  -- the numbers go on lexicographically
  have o1 : ∀ t, I (S (t + 1)) = I (S t) + 1 ∨ (I (S (t + 1)) = I (S t) ∧ (P (S (t + 1)) < P (S t) ∨ (P (S (t + 1)) = P (S t) ∧ (Q (S (t + 1)) < Q (S t) ∨ (Q (S (t + 1)) = Q (S t) ∧ R (t + 1) < R t))))) := fun t => by
    rcases (bt t).2.2 with h | ⟨h, h'⟩
    · rw [h]
      rcases (cl (S t)).2 with h | ⟨h, k⟩ | ⟨h, k, m⟩
      exacts [.inl h, .inr ⟨h, .inl k⟩, .inr ⟨h, .inr ⟨k, .inl m⟩⟩]
    · rw [h]; exact .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, h'⟩⟩⟩
  have o : i < j → I (S i) < I (S j) ∨ (I (S j) = I (S i) ∧ (P (S j) < P (S i) ∨ (P (S j) = P (S i) ∧ (Q (S j) < Q (S i) ∨ (Q (S j) = Q (S i) ∧ R j < R i))))) := by
    refine strong1 (R := fun j => i < j → I (S i) < I (S j) ∨ (I (S j) = I (S i) ∧ (P (S j) < P (S i) ∨ (P (S j) = P (S i) ∧ (Q (S j) < Q (S i) ∨ (Q (S j) = Q (S i) ∧ R j < R i))))))
      (by rdd [hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1]) (fun j ih h => ?_) j
    obtain ⟨t, rfl⟩ := (zero_or_succ j).resolve_left (_root_.zero_le.trans_lt h).ne'
    rcases ((lt_succ_le _ _).mp h).lt_or_eq with h' | rfl
    · have a := ih t (lt_succ_self t) h'
      rcases o1 t with q | ⟨q, q'⟩
      · left; rw [q]
        rcases a with a | ⟨a, -⟩
        · exact a.trans (lt_succ_self _)
        · rw [a]; exact lt_succ_self _
      · rw [q]
        rcases a with a | ⟨a, a'⟩
        · exact .inl a
        refine .inr ⟨a, ?_⟩
        rcases q' with q | ⟨q, q'⟩ <;> rcases a' with a | ⟨a, a'⟩
        · exact .inl (q.trans a)
        · exact .inl (q.trans_eq a)
        · rw [q]; exact .inl a
        rw [q]
        refine .inr ⟨a, ?_⟩
        rcases q' with q | ⟨q, q'⟩ <;> rcases a' with a | ⟨a, a'⟩
        · exact .inl (q.trans a)
        · exact .inl (q.trans_eq a)
        · rw [q]; exact .inl a
        · rw [q]; exact .inr ⟨a, q'.trans a'⟩
    · rcases o1 i with q | q
      · rw [q]; exact .inl (lt_succ_self _)
      · exact .inr q
  obtain ⟨e1, e2⟩ := pad_emb e
  rcases o l with h | ⟨h, h'⟩
  · exact b _ _ h (lt l') e1
  · obtain ⟨p1, p2, p3⟩ := e2 (by rw [h])
    rcases h' with h | ⟨-, h | ⟨-, h⟩⟩
    exacts [absurd p1 (not_le_of_gt h), absurd p2 (not_le_of_gt h), absurd p3 (not_le_of_gt h)]
end

open LogicUnity.CrossRepo.WeakBase.Syn in
/-- **RCA₀ derives: the finite form of covering for recognized tapes implies the finite form of Kruskal's theorem for the terms over c, g, h, f.** -/
theorem flm_fou_prv : Prv RCA (Fnl.flmArSent ⟹ FinSep.fouSent) := Uni.prv_imp Fnl.aFlm.df FinSep.aFou.df fun _ _ => fou_of_flm

#print axioms fou_of_flm
#print axioms flm_fou_prv
end LogicUnity.CrossRepo.WeakBase.FinTap
