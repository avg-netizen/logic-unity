import LogicUnity.CrossRepo.RoadWeakBaseFinCodSen
import LogicUnity.CrossRepo.RoadWeakBaseFinTapMain

/-!
# WEAK BASE: the finite form of covering for canonical codes implies the finite form for descents in M_ℓ

In every model of RCA₀. The terms are those of `RoadWeakBaseCovLowSrc` (`Fk`: over c, g, h, f and the κ_b), with the canonical sources `Jk 0 t`; the relation is `Exk` (embedding with exchange in h).
* `leng_ww`: the word of a label b has at most as many letters as b has nodes. **`rows_fk`**: the source of a term t has at most 2^(4(k + wt t + 1)²) rows at the stage k.
* `wt_Qk`: the term `Qk u` of an expression u has at most 1024·2^(400 qs u) nodes. **`rows_Qk`**: for u with at most k + i symbols the source of `Qk u` has at most 2^(k'^(i+1)) rows.
* `padk t P Q R` = f(t, g^P(c), f(g^R(c), g^Q(c), c)). `h` is not used here, since `Exk` may exchange its places. `padk_emb`: what an embedding of such terms gives.
* **`pad_slow_cod`**: `Flc` gives for each k a number n such that n terms, the source of the term number i with at most 2^(k^(i+1)) rows, have a good pair.
* **`sml_of_flc`**, **`flc_sml_prv`**: RCA₀ derives `flcArSent ⟹ smlSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_le lt_pw pw_mul)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh kk ff emb_nn not_atom)
open LogicUnity.CrossRepo.WeakBase.Ksw (two two_cases w01)
open LogicUnity.CrossRepo.WeakBase.Feq (wn wn_kid wn_link wn_nil lb_eq le_wit G_step G_mono one_le_G)
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz qs_ne lz_ne sy_s0 lz_zero Sml)
open LogicUnity.CrossRepo.WeakBase.FinTap (wt fn_wt wt_atom wt_node wt_cc wt_L0 wt_pos wt_gg wt_hh wt_kk wt_ff leng_one two_rows seed_rows word_rows wt_Kl wt_fL wt_ta wt_Re E2 e2_le e2_pos e2_fac smlSent aSml)
open LogicUnity.CrossRepo.WeakBase.Swo (zz)
open LogicUnity.CrossRepo.WeakBase.WoK (gi fn_gi gi_zero gi_succ)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c i j k m n p s t u x y z P Q R P' Q' R' t' : 𝔐.N}

/-! ### The number of rows -/

theorem leng_whi (w : 𝔐.N) (h : Ls w) : leng (whi w) = leng w := by
  refine strong1 (R := fun w => Ls w → leng (whi w) = leng w) (by rdd [sig_ls.ap1, fn_leng.app1, fn_whi.app1]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0, whi_nil]
  obtain ⟨e, h'⟩ := Urd.ls_ne h w0
  rw [e, whi_cons, leng_cons, leng_cons, ih _ (tl_lt w0) h']
/-- **The word of a label b has at most as many letters as b has nodes.** -/
theorem leng_ww (h : NxE.Clo.Lb b) : leng (ww b) ≤ wt b := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → leng (ww b) ≤ wt b) (by rdd [sig_lb.ap1, fn_leng.app1, fn_ww.app1, fn_wt.app1]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, hP, hb⟩
  · rw [ww_L0, leng_nil]; exact _root_.zero_le
  · have w := (Skl.raise_spec (pu_ww hb)).1.1
    have i1 := ih _ (lt_Kl _ _).1 hP
    have i2 := ih _ (lt_Kl _ _).2 hb
    have fpw : wt P ≤ wt (fp P b) := by
      unfold fp; split_ifs
      · exact le_rfl
      · rw [wt_node]; exact le_wit (1 + wt (tb b) + wt (atom 0 : 𝔐.N)) (by ring)
    rw [ww_Kl, wjoin, Skl.leng_app, (Skl.wsh_spec _ _ w).2.1, leng_cons, leng_whi _ (wl_ls (pu_ww hb).1), Kl, wt_node]
    exact (add_le_add i1 (add_le_add_left i2 1)).trans ((add_le_add_left fpw _).trans (le_wit (wt (atom 0 : 𝔐.N)) (by ring)))
/-- The rows of the source of c. -/
theorem jcc_rows (k n : 𝔐.N) : leng (RR k (Jk n cc)) = 6 * k + 21 := by
  rw [Jk_cc, Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, Urd.blk]
  change _ + (_ + wn _ _) = _
  rw [wn_nil]
  change _ + (Feq.lb k _ _ + 0) = _
  rw [lb_eq, seed_rows]; ring
/-- The rows of the source of f(x, y, z). -/
theorem jff_rows (k n x y z : 𝔐.N) : leng (RR k (Jk n (ff x y z))) = 3 * leng (RR k (Jk n x)) + 2 * leng (RR k (Jk n y)) + leng (RR k (Jk n z)) + 12 * (k + 1) + 1 := by
  rw [Jk_ff, Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, Urd.blk]
  change _ + (_ + wn _ _) = _
  rw [leng_one, w01, wn_kid (lt_succ_self 0 |>.trans_eq (_root_.zero_add 1)), wn_link le_rfl, wn_nil, Urd.leng_Lb, Urd.nth_Rl _ _ _ (by rw [leng_one]; exact (lt_succ_self 0).trans_eq (_root_.zero_add 1)), nth_zero]
  change _ + (Feq.lb k _ _ + (Feq.lb k _ _ + _ + (1 + 0))) = _
  rw [lb_eq]; ring
/-- The rows of the source of h(x, y). -/
theorem jhh_rows (k n x y : 𝔐.N) : leng (RR k (Jk n (hh x y))) = leng (RR k (Jk n x)) + leng (RR k (Jk n y)) + 18 * (k + 1) + 35 := by
  obtain ⟨a, b, h, e, -⟩ := two_cases n (Jk n x) (Jk n y)
  rw [Jk_hh, e, w01, two_rows, seed_rows]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
/-- The rows of the source of κ_b(x). -/
theorem jkk_rows (hb : Gl b) (k n x : 𝔐.N) : leng (RR k (Jk n (kk b x))) ≤ 21 + 6 * k + (wt b + 2) * (17 + 6 * k + leng (RR k (Jk n x))) := by
  rw [Jk_kk, kap]
  have nf := nf_pow hb
  have w := (Skl.dig_spec nf (d := 1) Ktc.zero_lt_one').1
  refine (word_rows (wl_ls w) k _).trans (add_le_add_right (mul_le _ _ _ _ ?_ le_rfl) _)
  have e : pwW (om (xl b) 0 0) = ww (Kl L0 b) := by rw [← xl_pow]; exact (gl_pow hb).2.2
  have l : NxE.Clo.Lb (Kl L0 b) := lb_Kl.mpr ⟨lb_L0, hb.1⟩
  have u := (Skl.raise_spec (pu_ww hb.1)).1.1
  rw [dig, leng_cons, e, (Skl.wtg_spec _ (pu_ww l).1).2.1, ww_Kl, ww_L0, wjoin, Skl.leng_app, (Skl.wsh_spec _ _ u).2.1, leng_nil, leng_cons, leng_whi _ (wl_ls (pu_ww hb.1).1)]
  exact (add_le_add_left (add_le_add_right (add_le_add_left (leng_ww hb.1) 1) 0) 1).trans (le_of_eq (by ring))
/-- **The number of rows of the source of a term**, by the number of nodes. -/
theorem rows_fk (t k n : 𝔐.N) (h : Fk t) : leng (RR k (Jk n t)) ≤ Feq.G (k + wt t + 1) := by
  revert h
  refine strong3 (R := fun t k n => Fk t → leng (RR k (Jk n t)) ≤ Feq.G (k + wt t + 1)) (by rdd [sig_fk.ap1, fn_leng.app1, fn_RR.app2, fn_Jk.app2, Feq.fn_G.app1, fn_wt.app1]) (fun t ih k n h => ?_) t k n
  rcases fk_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨b, x, rfl, hb, hx⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · rw [jcc_rows, wt_cc]
    refine le_trans ?_ (G_step (k + 1))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl (one_le_G _))
    exact le_wit (16 * k * k + 58 * k + 43) (by ring)
  · have := ih x (lt_node _ _ _ _).2.2 (k + 1) (n + 1) hx
    rw [Jk_gg, RR_rai, wt_gg]
    exact this.trans (G_mono (le_wit 2 (by ring)))
  · obtain ⟨lx, ly, -⟩ : x < hh x y ∧ y < hh x y ∧ _ := lt_node _ _ _ _
    have a := ih x lx k n hx
    have b := ih y ly k n hy
    rw [jhh_rows, wt_hh]
    generalize wt x = X at *
    generalize wt y = Y at *
    have a := a.trans (G_mono (le_wit (Y + 1) (by ring) : k + X + 1 ≤ k + X + Y + 1 + 1))
    have b := b.trans (G_mono (le_wit (X + 1) (by ring) : k + Y + 1 ≤ k + X + Y + 1 + 1))
    have o := one_le_G (k + X + Y + 1 + 1)
    have e : k + (X + Y + 2) + 1 = (k + X + Y + 1 + 1) + 1 := by ring
    rw [e]
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + 1 + 1) = g at *
    refine (add_le_add (add_le_add (add_le_add a b) le_rfl) le_rfl).trans ?_
    calc g + g + 18 * (k + 1) + 35 = 2 * g + (18 * k + 53) * 1 := by ring
      _ ≤ 2 * g + (18 * k + 53) * g := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
      _ = (18 * k + 55) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k + X + Y) * (k + X + Y) + 78 * k + 96 * X + 96 * Y + 89) (by ring)) le_rfl
  · have a := ih x (lt_node _ _ _ _).2.1 k n hx
    refine (jkk_rows hb.1 k n x).trans ?_
    rw [wt_kk]
    generalize wt x = X at *
    generalize wt b = Y at *
    have a := a.trans (G_mono (le_wit Y (by ring) : k + X + 1 ≤ k + X + Y + 1))
    have o := one_le_G (k + X + Y + 1)
    refine le_trans ?_ (G_mono (le_wit 1 (by ring) : (k + X + Y + 1) + 1 ≤ k + (Y + X + 2) + 1))
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + 1) = g at *
    refine (add_le_add_right (mul_le _ _ _ _ le_rfl (add_le_add_right a _)) _).trans ?_
    calc 21 + 6 * k + (Y + 2) * (17 + 6 * k + g) = (21 + 6 * k + (Y + 2) * (17 + 6 * k)) * 1 + (Y + 2) * g := by ring
      _ ≤ (21 + 6 * k + (Y + 2) * (17 + 6 * k)) * g + (Y + 2) * g := add_le_add_left (mul_le _ _ _ _ le_rfl o) _
      _ = (57 + 18 * k + 18 * Y + 6 * (k * Y)) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k * k + X * X + Y * Y) + 32 * X * (k + Y) + 26 * (k * Y) + 46 * k + 46 * Y + 64 * X + 7) (by ring)) le_rfl
  · obtain ⟨lx, ly, lz⟩ : x < ff x y z ∧ y < ff x y z ∧ z < ff x y z := lt_node _ _ _ _
    have a := ih x lx k n hx
    have b := ih y ly k n hy
    have c := ih z lz k n hz
    rw [jff_rows, wt_ff]
    generalize wt x = X at *
    generalize wt y = Y at *
    generalize wt z = Z at *
    have a := a.trans (G_mono (le_wit (Y + Z) (by ring) : k + X + 1 ≤ k + X + Y + Z + 1))
    have b := b.trans (G_mono (le_wit (X + Z) (by ring) : k + Y + 1 ≤ k + X + Y + Z + 1))
    have c := c.trans (G_mono (le_wit (X + Y) (by ring) : k + Z + 1 ≤ k + X + Y + Z + 1))
    have o := one_le_G (k + X + Y + Z + 1)
    have e : k + (X + Y + Z + 1) + 1 = (k + X + Y + Z + 1) + 1 := by ring
    rw [e]
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + Z + 1) = g at *
    refine (add_le_add_left (add_le_add_left (add_le_add (add_le_add (mul_le _ _ _ _ le_rfl a) (mul_le _ _ _ _ le_rfl b)) c) _) _).trans ?_
    calc 3 * g + 2 * g + g + 12 * (k + 1) + 1 = 6 * g + (12 * k + 13) * 1 := by ring
      _ ≤ 6 * g + (12 * k + 13) * g := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
      _ = (12 * k + 19) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k + X + Y + Z) * (k + X + Y + Z) + 52 * k + 64 * X + 64 * Y + 64 * Z + 45) (by ring)) le_rfl

/-! ### The terms of the expressions -/

theorem wt_labu (u : 𝔐.N) : wt (lab u) ≤ 145 * E2 (400 * qs u) := by
  have a := wt_ta (tt_Re u)
  have b := e2_le ((mul_le _ _ _ _ le_rfl (wt_Re u).1).trans (le_of_eq (by ring)) : 10 * wt (Re u) ≤ 400 * qs u)
  have o := e2_pos (400 * qs u)
  calc wt (lab u) ≤ 2 * (64 * E2 (400 * qs u)) + 17 * E2 (400 * qs u) := (wt_fL _).trans (add_le_add (mul_le _ _ _ _ le_rfl (a.trans (mul_le _ _ _ _ le_rfl b))) ((le_of_eq (by ring)).trans (mul_le _ _ _ _ le_rfl o)))
    _ = _ := by ring
theorem wt_Qk (u : 𝔐.N) : wt (Qk u) ≤ 1024 * E2 (400 * qs u) ∧ wt (Lk u) ≤ 1024 * E2 (400 * lz u) := by
  refine strong1 (R := fun u => wt (Qk u) ≤ 1024 * E2 (400 * qs u) ∧ wt (Lk u) ≤ 1024 * E2 (400 * lz u)) (by rdd [fn_wt.app1, fn_Qk.app1, fn_Lk.app1, fn_qs.app1, fn_lz.app1, fn_pw.app2]) (fun u ih => ?_) u
  have wz : wt (zz : 𝔐.N) = 4 := by rw [show (zz : 𝔐.N) = gg cc from rfl, wt_gg, wt_cc]; ring
  have small {m : 𝔐.N} (n : 𝔐.N) (h : m ≤ 1024) : m ≤ 1024 * E2 n := h.trans ((le_of_eq (by ring)).trans (mul_le _ _ _ _ le_rfl (e2_pos n)))
  by_cases h : u = 0
  · rw [h, Qk_seed, Lk_nil, wz, wt_cc]; exact ⟨small _ (le_wit 1020 (by ring)), small _ (le_wit 1023 (by ring))⟩
  have a1 := (ih _ (t1_lt h)).1
  have a2 := (ih _ (t2_lt h)).1
  have a3 := (ih _ (t3_lt h)).2
  constructor
  · have o := e2_pos (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))
    have b1 := a1.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t2 u) + lz (t3 u))) (by ring) : 400 * qs (t1 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b2 := a2.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + lz (t3 u))) (by ring) : 400 * qs (t2 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b3 := a3.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + qs (t2 u))) (by ring) : 400 * lz (t3 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b4 := (wt_labu (t2 u)).trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + lz (t3 u))) (by ring) : 400 * qs (t2 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have r : 401 * E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) ≤ E2 (400 * qs u) := e2_fac 400 (by rw [qs_ne h]; exact le_wit (400 * hd u) (by ring)) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) = M at *
    have fin {A : 𝔐.N} (h : A ≤ 3 * (1024 * M) + 20 * M) : A ≤ 1024 * (401 * M) := h.trans (le_wit (407532 * M) (by ring))
    refine fin ?_
    by_cases h0 : hd u = 0
    · rw [Qk_0 h h0, wt_ff]
      exact (add_le_add (add_le_add (add_le_add b1 b2) b3) o).trans (le_wit (19 * M) (by ring))
    by_cases h1 : hd u = 1
    · rw [Qk_1 h h1, wt_hh, wt_ff, wz]
      calc wt (Qk (t2 u)) + (4 + wt (Qk (t2 u)) + wt (Lk (t3 u)) + 1) + 2 = (wt (Qk (t2 u)) + wt (Qk (t2 u)) + wt (Lk (t3 u))) + 7 * 1 := by ring
        _ ≤ (1024 * M + 1024 * M + 1024 * M) + 7 * M := add_le_add (add_le_add (add_le_add b2 b2) b3) (mul_le _ _ _ _ le_rfl o)
        _ ≤ _ := le_wit (13 * M) (by ring)
    have q (c : Qk u = kk (lab (t2 u)) (ff zz zz (Lk (t3 u))) ∨ Qk u = gg (ff zz zz (Lk (t3 u)))) : wt (Qk u) ≤ 3 * (1024 * M) + 20 * M := by
      rcases c with e | e
      · rw [e, wt_kk, wt_ff, wz]
        calc wt (lab (t2 u)) + (4 + 4 + wt (Lk (t3 u)) + 1) + 2 = (wt (Lk (t3 u)) + wt (lab (t2 u))) + 11 * 1 := by ring
          _ ≤ (1024 * M + 145 * M) + 11 * M := add_le_add (add_le_add b3 b4) (mul_le _ _ _ _ le_rfl o)
          _ ≤ _ := le_wit (1912 * M) (by ring)
      · rw [e, wt_gg, wt_ff, wz]
        calc 4 + 4 + wt (Lk (t3 u)) + 1 + 3 = wt (Lk (t3 u)) + 12 * 1 := by ring
          _ ≤ 1024 * M + 12 * M := add_le_add b3 (mul_le _ _ _ _ le_rfl o)
          _ ≤ _ := le_wit (2056 * M) (by ring)
    exact q (by rw [Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_neg h0, if_neg h1]; split_ifs; exacts [.inl rfl, .inr rfl])
  · have c1 := (ih _ (ato_lt h)).1
    have c2 := (ih _ (tl_lt h)).2
    have o := e2_pos (400 * (qs (ato u) + lz (tl u)))
    have b1 := c1.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * lz (tl u)) (by ring) : 400 * qs (ato u) ≤ 400 * (qs (ato u) + lz (tl u)))))
    have b2 := c2.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * qs (ato u)) (by ring) : 400 * lz (tl u) ≤ 400 * (qs (ato u) + lz (tl u)))))
    have r : 401 * E2 (400 * (qs (ato u) + lz (tl u))) ≤ E2 (400 * lz u) := e2_fac 400 (by rw [lz_ne h]; exact le_wit 400 (by ring)) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (400 * (qs (ato u) + lz (tl u))) = M at *
    rw [Lk_ne h, wt_ff, wt_cc]
    calc wt (Qk (ato u)) + 1 + wt (Lk (tl u)) + 1 = (wt (Qk (ato u)) + wt (Lk (tl u))) + 2 * 1 := by ring
      _ ≤ (1024 * M + 1024 * M) + 2 * M := add_le_add (add_le_add b1 b2) (mul_le _ _ _ _ le_rfl o)
      _ ≤ _ := le_wit (408574 * M) (by ring)
/-- **The rows of the sources of `Qk u`.** -/
theorem rows_Qk (k : 𝔐.N) : ∃ k' : 𝔐.N, ∀ u i : 𝔐.N, qs u ≤ k + i → leng (RR 0 (Jk 0 (Qk u))) ≤ Fnl.hh k' i := by
  refine ⟨E2 (800 * k + 2849), fun u i h => ?_⟩
  refine (rows_fk _ 0 0 (fk_Qk' u).1).trans ?_
  have o := e2_pos (400 * qs u)
  have a : 0 + wt (Qk u) + 1 ≤ E2 (400 * (k + i) + 1024) := by
    refine le_trans ?_ (e2_fac 1024 (add_le_add_left (mul_le _ _ _ _ le_rfl h) _) (le_rfl : (1024 + 1 : 𝔐.N) ≤ 1024 + 1))
    calc 0 + wt (Qk u) + 1 ≤ 0 + 1024 * E2 (400 * qs u) + E2 (400 * qs u) := add_le_add (add_le_add_right (wt_Qk u).1 _) o
      _ = _ := by ring
  refine (G_mono a).trans ?_
  unfold Feq.G Fnl.hh
  refine pw_le le_self_add ?_
  rw [pw_mul]
  calc 4 * (E2 (400 * (k + i) + 1024) * E2 (400 * (k + i) + 1024)) = 4 * E2 (400 * (k + i) + 1024 + (400 * (k + i) + 1024)) := by rw [E2, E2, ← pw_add]
    _ ≤ E2 ((800 * k + 2849) * (i + 1)) := e2_fac 3 (le_wit (800 * (k * i) + 2049 * i + 798) (by ring)) (le_of_eq (by ring))

/-! ### Padding -/

/-- An embedded tree has at most as many nodes. -/
theorem emb_wt (h : Emb s t) : wt s ≤ wt t := by
  revert h
  refine strong2 (R := fun t s => Emb s t → wt s ≤ wt t) (by rdd [sig_emb.ap2, fn_wt.app1]) (fun t ih s h => ?_) t s
  rcases Ktc.emb_shape h with ⟨i, rfl⟩ | ⟨j, x, y, z, rfl⟩
  · rw [emb_atom.mp h]
  · obtain ⟨lx, ly, lz⟩ := lt_node j x y z
    rw [wt_node]
    rcases emb_node.mp h with h | h | h | ⟨x', y', z', rfl, h1, h2, h3⟩
    · exact (ih x lx s h).trans (le_wit (1 + wt y + wt z) (by ring))
    · exact (ih y ly s h).trans (le_wit (1 + wt x + wt z) (by ring))
    · exact (ih z lz s h).trans (le_wit (1 + wt x + wt y) (by ring))
    · rw [wt_node]; exact add_le_add (add_le_add (add_le_add_right (ih x lx _ h1) _) (ih y ly _ h2)) (ih z lz _ h3)
/-- The same for the embedding with exchange. -/
theorem exk_wt (h : Exk s t) : wt s ≤ wt t := by
  revert h
  refine strong2 (R := fun t s => Exk s t → wt s ≤ wt t) (by rdd [sig_exk.ap2, fn_wt.app1]) (fun t ih s h => ?_) t s
  rcases exk_iff.mp h with ⟨-, rfl⟩ | ⟨e, h⟩
  · exact le_rfl
  have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
  have l1 := t1_lt t0; have l2 := t2_lt t0; have l3 := t3_lt t0
  have w : wt t = 1 + wt (t1 t) + wt (t2 t) + wt (t3 t) := by conv_lhs => rw [e, wt_node]
  rw [w]
  rcases h with ⟨-, h⟩ | h | h | ⟨e', h⟩
  · exact (ih _ l1 s h).trans (le_wit (1 + wt (t2 t) + wt (t3 t)) (by ring))
  · exact (ih _ l2 s h).trans (le_wit (1 + wt (t1 t) + wt (t3 t)) (by ring))
  · exact (ih _ l3 s h).trans (le_wit (1 + wt (t1 t) + wt (t2 t)) (by ring))
  · have w' : wt s = 1 + wt (t1 s) + wt (t2 s) + wt (t3 s) := by conv_lhs => rw [e', wt_node]
    rw [w']
    rcases h with ⟨⟨-, h1⟩ | ⟨-, h1⟩, h2, h3⟩ | ⟨-, h1, h2, h3⟩
    · exact add_le_add (add_le_add (add_le_add_right (ih _ l1 _ h1) _) (ih _ l2 _ h2)) (ih _ l3 _ h3)
    · exact add_le_add (add_le_add (add_le_add_right (emb_wt h1) _) (ih _ l2 _ h2)) (ih _ l3 _ h3)
    · exact (add_le_add (add_le_add (add_le_add_right (ih _ l2 _ h1) _) (ih _ l1 _ h2)) (ih _ l3 _ h3)).trans (le_of_eq (by ring))
/-- The first part of an embedded f-term is embedded. -/
theorem exk_fst (h : Exk (ff x y z) s) : Exk x s := by
  revert h
  refine strong1 (R := fun s => Exk (ff x y z) s → Exk x s) (by unfold ff; rdd [sig_exk.ap2]) (fun s ih h => ?_) s
  rcases exk_iff.mp h with ⟨e, e'⟩ | ⟨e, h⟩
  · rw [← e'] at e; exact absurd e (node_ne_atom _ _ _ _ _)
  have s0 : s ≠ 0 := by rw [e]; exact node_ne _ _ _ _
  refine exk_iff.mpr (.inr ⟨e, ?_⟩)
  rcases h with ⟨o, h⟩ | h | h | ⟨e', h⟩
  · exact .inl ⟨o, ih _ (t1_lt s0) h⟩
  · exact .inr (.inl (ih _ (t2_lt s0) h))
  · exact .inr (.inr (.inl (ih _ (t3_lt s0) h)))
  · have l : lb s = 1 + 1 := ((node_inj.mp e').1).symm
    simp only [ff, t1_node, t2_node, t3_node] at h
    rcases h with ⟨⟨o, h⟩ | ⟨o, -⟩, -⟩ | ⟨o, -⟩
    · exact .inl ⟨o, h⟩
    · exact absurd (l.symm.trans o) two_ne.2
    · exact absurd (l.symm.trans o) two_ne.1
/-- No term with the root f goes into gⁿ(c). -/
theorem gi_nof (x y z n : 𝔐.N) : ¬ Exk (ff x y z) (gi cc n) := by
  refine strong1 (R := fun n => ¬ Exk (ff x y z) (gi cc n)) (by unfold ff; rdd [sig_exk.ap2, fn_gi.app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero]; exact nk_cc
  · rw [gi_succ]; exact fun h => ih n (lt_succ_self n) (kfg h)
theorem gi_lek (h : Exk (gi cc m) (gi cc n)) : m ≤ n := by
  revert h
  refine strong2 (R := fun n m => Exk (gi cc m) (gi cc n) → m ≤ n) (by rdd [sig_exk.ap2, fn_gi.app2]) (fun n ih m h => ?_) n m
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact _root_.zero_le
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero, gi_succ] at h; exact absurd h nk_cc
  rw [gi_succ cc m, gi_succ cc n] at h
  rcases kgg h with h | h
  · exact (ih n (lt_succ_self n) (m + 1) (by rw [gi_succ]; exact h)).trans le_self_add
  · exact add_le_add_left (ih n (lt_succ_self n) _ h) 1
theorem fk_cc : Fk (cc : 𝔐.N) := fk_iff.mpr (.inl rfl)
theorem fk_gi (n : 𝔐.N) : Fk (gi cc n) := by
  refine strong1 (R := fun n => Fk (gi cc n)) (by rdd [sig_fk.ap1, fn_gi.app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [gi_zero]; exact fk_cc
  · rw [gi_succ]; exact fk_iff.mpr (.inr (.inl ⟨_, rfl, ih n (lt_succ_self n)⟩))
theorem jgi_stage (p k n : 𝔐.N) : leng (RR k (Jk n (gi cc p))) = 6 * (k + p) + 21 := by
  refine strong3 (R := fun p k n => leng (RR k (Jk n (gi cc p))) = 6 * (k + p) + 21) (by gdd [fn_leng.app1, fn_RR.app2, fn_Jk.app2, fn_gi.app2]) (fun p ih k n => ?_) p k n
  rcases zero_or_succ p with rfl | ⟨p, rfl⟩
  · rw [gi_zero, jcc_rows]; ring
  · rw [gi_succ, Jk_gg, RR_rai, ih p (lt_succ_self p)]; ring
/-- **f(t, g^P(c), f(g^R(c), g^Q(c), c)).** -/
noncomputable def padk (t P Q R : 𝔐.N) : 𝔐.N := ff t (gi cc P) (ff (gi cc R) (gi cc Q) cc)
theorem fn_padk : Fn fun v : Fin 4 → 𝔐.N => padk (v 0) (v 1) (v 2) (v 3) := by unfold padk ff cc; rdd [fn_gi.app2]
theorem padk_fk (h : Fk t) (P Q R : 𝔐.N) : Fk (padk t P Q R) := fk_ff h (fk_gi _) (fk_ff (fk_gi _) (fk_gi _) fk_cc)
theorem padk_rows (t P Q R : 𝔐.N) : leng (RR 0 (Jk 0 (padk t P Q R))) = 3 * leng (RR 0 (Jk 0 t)) + 12 * P + 12 * Q + 18 * R + 194 := by
  rw [padk, jff_rows, jff_rows, jgi_stage, jgi_stage, jgi_stage, jcc_rows]; ring
/-- **What an embedding of padded terms gives.** -/
theorem padk_emb (h : Exk (padk t P Q R) (padk t' P' Q' R')) : Exk t t' ∧ (t = t' → P ≤ P' ∧ Q ≤ Q' ∧ R ≤ R') := by
  rcases kff h with (h | h | h) | ⟨h1, h2, h3⟩
  · refine ⟨exk_fst h, fun e => absurd (exk_wt h) (not_le_of_gt ?_)⟩
    rw [← e, wt_ff]; exact (lt_succ_self _).trans_le (le_wit (wt (gi cc P) + wt (ff (gi cc R) (gi cc Q) cc)) (by ring))
  · exact absurd h (gi_nof _ _ _ _)
  · rcases kff h with (h | h | h) | ⟨-, -, h⟩
    exacts [absurd h (gi_nof _ _ _ _), absurd h (gi_nof _ _ _ _), absurd h nk_cc, absurd h nk_cc]
  · refine ⟨h1, fun _ => ⟨gi_lek h2, ?_⟩⟩
    rcases kff h3 with (h | h | h) | ⟨a, b, -⟩
    exacts [absurd h (gi_nof _ _ _ _), absurd h (gi_nof _ _ _ _), absurd h nk_cc, ⟨gi_lek b, gi_lek a⟩]

/-! ### Slowing down -/

/-- The covering of the canonical codes of two terms gives the embedding with exchange. -/
theorem exk_of_cov (ht : Fk s) (hs : Fk t) (h : Cov (prt (Jk 0 s)) (prt (Jk 0 t))) : Exk s t := by
  have hi := Jk_leg ht 0
  have hj := Jk_leg hs 0
  have L {p : 𝔐.N} (h : Leg p) : Ls (prt p) := ls_cod (Urd.cod_print h)
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp h
  rw [Jk_can ht, Jk_can hs] at k
  exact Zk_refk ht hs k
theorem prt_rows (h : Fk t) : leng (prt (Jk 0 t)) = 3 + leng (RR 0 (Jk 0 t)) := by rw [prt, Skl.leng_app, Urd.ls_stm.2, Feq.nu3, Jk_can h]
/-- **Slowing down, for canonical codes.** The proof is that of `FinTap.pad_slow`. -/
theorem pad_slow_cod (w : Flc 𝔐) (k : 𝔐.N) : ∃ n0 : 𝔐.N, ∀ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) → (∀ i, i < n0 → Fk (T i) ∧ leng (RR 0 (Jk 0 (T i))) ≤ Fnl.hh k i) →
    ∃ i j, i < j ∧ j < n0 ∧ Exk (T i) (T j) := by
  obtain ⟨K1, I, P, Q, hI, hP, hQ, cl⟩ := Gts.Fns.clock (k + (1 + 1))
  obtain ⟨S, R, hS, hR, bt⟩ := Ftm.beat (11 : 𝔐.N)
  obtain ⟨n, hn⟩ := w (12 * K1 + 400)
  refine ⟨12 * K1 + 400 + n, fun T hT0 hs => ?_⟩
  by_contra bad
  push Not at bad
  have IK i : I i ≤ K1 + i := (le_add_self.trans (Fnl.lin_le k (I i))).trans ((Fnl.hh_mono le_rfl _).trans ((le_self_add.trans le_self_add).trans (cl i).1))
  have St t : S t ≤ t := (le_wit (S t * 11) (by ring) : S t ≤ S t * (11 + 1)).trans (bt t).1
  have lt {t : 𝔐.N} (l : t < n) : I (S t) < 12 * K1 + 400 + n :=
    (IK _).trans_lt (add_lt_add_of_le_of_lt (le_wit (11 * K1 + 400) (by ring)) ((St t).trans_lt l))
  -- the padded terms
  let u (t : 𝔐.N) : 𝔐.N := padk (T (I (S t))) (P (S t)) (Q (S t)) (R t)
  have hu : Fn fun v : Fin 1 → 𝔐.N => u (v 0) := by simp only [u]; rdd [fn_padk.app4, hT0.app1, hI.app1, hP.app1, hQ.app1, hS.app1, hR.app1]
  have fo {t : 𝔐.N} (l : t < n) : Fk (u t) := padk_fk (hs _ (lt l)).1 _ _ _
  have hT : Fn fun v : Fin 1 → 𝔐.N => prt (Jk 0 (u (v 0))) := by rdd [fn_prt.app1, fn_Jk.app2, hu.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun t => prt (Jk 0 (u t))) hT n
  obtain ⟨i, j, l, l', cv⟩ := hn (mkS n fun t => prt (Jk 0 (u t))) fun t l => by
    rw [val t l]
    refine ⟨Urd.cod_print (Jk_leg (fo l) 0), ?_⟩
    obtain ⟨f1, f2⟩ := hs _ (lt l)
    have r1 : leng (RR 0 (Jk 0 (T (I (S t))))) ≤ Fnl.hh (k + (1 + 1)) (I (S t)) := f2.trans (Fnl.hh_mono le_self_add _)
    have c1 := (cl (S t)).1
    obtain ⟨b1, b2, -⟩ := bt t
    rw [prt_rows (fo l)]
    simp only [u]
    rw [padk_rows]
    generalize leng (RR 0 (Jk 0 (T (I (S t))))) = r at *
    generalize Fnl.hh (k + (1 + 1)) (I (S t)) = g at *
    calc 3 + (3 * r + 12 * P (S t) + 12 * Q (S t) + 18 * R t + 194) ≤ 3 + (3 * g + 12 * P (S t) + 12 * Q (S t) + 18 * 11 + 194) :=
          add_le_add_right (add_le_add_left (add_le_add (add_le_add_left (add_le_add_left (mul_le _ _ _ _ le_rfl r1) _) _) (mul_le _ _ _ _ le_rfl b2)) _) _
      _ ≤ 12 * (g + (1 + 1) * P (S t) + Q (S t)) + 400 := le_wit (9 * g + 12 * P (S t) + 5) (by ring)
      _ ≤ 12 * (K1 + S t) + 400 := add_le_add_left (mul_le _ _ _ _ le_rfl c1) _
      _ = 12 * K1 + 400 + S t * (11 + 1) := by ring
      _ ≤ _ := add_le_add_right b1 _
  rw [val i (l.trans l'), val j l'] at cv
  have hi := fo (l.trans l')
  have hj := fo l'
  have e := exk_of_cov hi hj cv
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
  obtain ⟨e1, e2⟩ := padk_emb e
  rcases o l with h | ⟨h, h'⟩
  · exact bad _ _ h (lt l') e1
  · obtain ⟨p1, p2, p3⟩ := e2 (by rw [h])
    rcases h' with h | ⟨-, h | ⟨-, h⟩⟩
    exacts [absurd p1 (not_le_of_gt h), absurd p2 (not_le_of_gt h), absurd p3 (not_le_of_gt h)]

/-- **The finite form of covering for canonical codes implies the finite form for descents in M_ℓ**, in every model of RCA₀. -/
theorem sml_of_flc (w : Flc 𝔐) : Sml 𝔐 := fun k => by
  obtain ⟨k', hk⟩ := rows_Qk k
  obtain ⟨n, hn⟩ := pad_slow_cod w k'
  refine ⟨n, fun s hs => ?_⟩
  by_contra bad
  push Not at bad
  obtain ⟨i, j, l, l', e⟩ := hn (fun i => Qk (ent s i)) (by rdd [fn_Qk.app1]) fun i l => ⟨(fk_Qk' _).1, hk _ _ (hs i l).2⟩
  refine Qk_refl (hs i (l.trans l')).1 (hs j l').1 e ?_
  obtain ⟨d, rfl⟩ := exists_add_of_le ((succ_le _ _).mpr l)
  have down (m : 𝔐.N) : i + 1 + m < n → cE (ent s (i + 1 + m)) (ent s i) = .lt := by
    refine strong1 (R := fun m => i + 1 + m < n → cE (ent s (i + 1 + m)) (ent s i) = .lt) (by odd [OFn.sig, ofn_cE.app2]) (fun m ih lm => ?_) m
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [_root_.add_zero] at lm ⊢; exact bad i lm
    · rw [← _root_.add_assoc] at lm ⊢
      exact cE_lt_trans (bad _ lm) (ih m (lt_succ_self m) ((lt_succ_self _).trans lm))
  rw [cE_swap, down d l']; rfl
end

/-- **RCA₀ derives: the finite form of covering for canonical codes implies the finite form for descents in M_ℓ.** -/
theorem flc_sml_prv : Syn.Prv Syn.RCA (flcArSent ⟹ smlSent) := Uni.prv_imp aFlc.df aSml.df fun _ _ => sml_of_flc

end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flc_sml_prv
