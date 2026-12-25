import LogicUnity.CrossRepo.RoadWeakBaseFinTapQn
import LogicUnity.CrossRepo.RoadWeakBaseFinTapDesc

/-!
# WEAK BASE, the terms of M_ℓ in `Nt`: how many rows their tapes have

In every model of RCA₀.
* `wt t`: the number of nodes of a tree. `Ln_le`: the word of a label e has at most 2·wt e + 1 letters. **`rows_nt`**: the source of a term t in `Nt` has at most 2^(4(k + wt t + 1)²) rows at the stage k.
* `wt_lab`: the label of the exponent `lab u` has at most 725·2^(400 qs u) nodes, qs u the number of symbols of u. **`wt_Qn`**: `Qn u` has at most 1024·2^(400 qs u) nodes.
* **`rows_Qn`**: for each k there is k' such that for u with at most k + i symbols the tape of `Qn u` has at most 2^(k'^(i+1)) rows.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_le lt_pw pw_mul pw_succ pw_base)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh kk ff Nt sig_nt nt_cases Lab sig_lab lab_cases Ln fn_Ln Ln_cc Ln_hh Ln_kk Wd ls_Wd leng_Bw K fn_K K_a0 K_a1 K_n0 K_n1 K_lab G_cc G_gg G_hh G_kk G_ff)
open LogicUnity.CrossRepo.WeakBase.Feq (wn wn_kid wn_link wn_nil lb_eq le_wit G_step G_mono one_le_G)
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz qs_ne lz_ne sy_s0 lz_zero)
open LogicUnity.CrossRepo.WeakBase.Swo (zz)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {b c d e i j k s t u w x y z L N P S T : 𝔐.N}

/-! ### The number of nodes -/

open Classical in
theorem wt_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node (lb t) (t1 t) (t2 t) (t3 t) then 1 + F (t1 t) + F (t2 t) + F (t3 t) else 1 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node (lb t) (t1 t) (t2 t) (t3 t) then 1 + ent s (t1 t) + ent s (t2 t) + ent s (t3 t) else 1) (by tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with c
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0), val _ (t3_lt h0)]
  · rfl
/-- **The number of nodes of a tree.** -/
noncomputable def wt (t : 𝔐.N) : 𝔐.N := wt_ex.choose t
theorem fn_wt : Fn fun v : Fin 1 → 𝔐.N => wt (v 0) := wt_ex.choose_spec.1
theorem wt_atom (i : 𝔐.N) : wt (atom i) = 1 := by rw [wt, wt_ex.choose_spec.2, if_neg (atom_ne_node _ _ _ _ _)]
theorem wt_node (j x y z : 𝔐.N) : wt (node j x y z) = 1 + wt x + wt y + wt z := by rw [wt, wt_ex.choose_spec.2, t1_node, t2_node, t3_node, lb_node, if_pos rfl]; rfl
theorem wt_cc : wt (cc : 𝔐.N) = 1 := wt_atom _
theorem wt_L0 : wt (L0 : 𝔐.N) = 1 := wt_atom _
theorem wt_pos (t : 𝔐.N) : 1 ≤ wt t := by
  rw [wt, wt_ex.choose_spec.2]; split_ifs
  · exact le_wit _ (by simp only [_root_.add_assoc]; rfl)
  · exact le_rfl
theorem wt_gg (x : 𝔐.N) : wt (gg x) = wt x + 3 := by rw [gg, wt_node, wt_cc]; ring
theorem wt_hh (x y : 𝔐.N) : wt (hh x y) = wt x + wt y + 2 := by rw [hh, wt_node, wt_cc]; ring
theorem wt_kk (x y : 𝔐.N) : wt (kk x y) = wt x + wt y + 2 := by rw [kk, wt_node, wt_cc]; ring
theorem wt_ff (x y z : 𝔐.N) : wt (ff x y z) = wt x + wt y + wt z + 1 := by rw [ff, wt_node]; ring

/-! ### The rows of a source -/

/-- The rows under a word. -/
theorem wn_le (h : Ls w) (L o K : 𝔐.N) : wn (dat L o 1 K) w ≤ leng w * (leng L + leng (nth K 0) + 1) := by
  refine strong1 (R := fun w => Ls w → wn (dat L o 1 K) w ≤ leng w * (leng L + leng (nth K 0) + 1)) (by rdd [sig_ls.ap1, Feq.fn_wn.app2, fn_leng.app1, fn_nth.app2]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0, wn_nil]; exact _root_.zero_le
  obtain ⟨i, w, rfl⟩ : ∃ i v, w = cons i v := ⟨_, _, (Urd.ls_ne h w0).1⟩
  have a := ih w (by have := tl_lt (cons_ne i w); rwa [tl_cons] at this) (ls_cons.mp h)
  rw [leng_cons]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [wn_kid (lt_of_le_of_ne _root_.zero_le one_ne.symm)]
    exact (add_le_add_right a _).trans (le_wit 1 (by ring))
  · rw [wn_link le_add_self]
    exact (add_le_add_right a _).trans (le_wit (leng L + leng (nth K 0)) (by ring))
/-- The rows of k(x, e): one term under a word. -/
theorem word_rows (h : Ls w) (k z : 𝔐.N) : leng (RR k (mov 0 0 (cons z 0) w)) ≤ 21 + 6 * k + leng w * (17 + 6 * k + leng (RR k z)) := by
  rw [Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, Urd.blk]
  change _ + (_ + wn _ _) ≤ _
  rw [leng_one]
  refine (add_le_add_right (add_le_add_right (wn_le h _ _ _) _) _).trans ?_
  rw [Urd.leng_Lb, Urd.nth_Rl _ _ _ (by rw [leng_one]; exact (lt_succ_self 0).trans_eq (_root_.zero_add 1)), nth_zero]
  change _ + (Feq.lb k _ _ + _ * (Feq.lb k _ _ + _ + 1)) ≤ _
  rw [lb_eq, seed_rows]
  exact le_of_eq (by ring)
theorem Ln_le (h : Lab e) : Ln e ≤ 2 * wt e := by
  refine strong1 (R := fun e => Lab e → Ln e ≤ 2 * wt e) (by rdd [sig_lab.ap1, fn_Ln.app1, fn_wt.app1]) (fun e ih h => ?_) e h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · rw [Ln_cc, wt_cc]; exact le_of_eq (by ring)
  · rw [Ln_hh, wt_hh]
    exact (add_le_add_left (add_le_add (ih _ (lt_node _ _ _ _).1 a) (ih _ (lt_node _ _ _ _).2.1 b)) _).trans (le_wit 3 (by ring))
  · rw [Ln_kk, wt_kk]
    exact (add_le_add (ih _ (lt_node _ _ _ _).1 a) (ih _ (lt_node _ _ _ _).2.1 b)).trans (le_wit 4 (by ring))
/-- **The number of rows of the source of a term in `Nt`**, by the number of nodes. -/
theorem rows_nt (t k : 𝔐.N) (h : Nt t) : leng (RR k (Ktc.G t)) ≤ Feq.G (k + wt t + 1) := by
  revert h
  refine strong2 (R := fun t k => Nt t → leng (RR k (Ktc.G t)) ≤ Feq.G (k + wt t + 1)) (by rdd [sig_nt.ap1, fn_leng.app1, fn_RR.app2, Ktc.fn_G.app1, Feq.fn_G.app1, fn_wt.app1]) (fun t ih k h => ?_) t k
  rcases nt_cases h with rfl | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩ | ⟨x, rfl, hx⟩
  · rw [cc_rows, wt_cc]
    refine le_trans ?_ (G_step (k + 1))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl (one_le_G _))
    exact le_wit (16 * k * k + 52 * k + 22) (by ring)
  · obtain ⟨lx, ly, -⟩ : x < hh x y ∧ y < hh x y ∧ _ := lt_node _ _ _ _
    have a := ih x lx k hx
    have b := ih y ly k hy
    rw [G_hh, two_rows, seed_rows, wt_hh]
    generalize wt x = X at *
    generalize wt y = Y at *
    have a := a.trans (G_mono (le_wit (Y + 1) (by ring) : k + X + 1 ≤ k + X + Y + 1 + 1))
    have b := b.trans (G_mono (le_wit (X + 1) (by ring) : k + Y + 1 ≤ k + X + Y + 1 + 1))
    have o := one_le_G (k + X + Y + 1 + 1)
    have e : k + (X + Y + 2) + 1 = (k + X + Y + 1 + 1) + 1 := by ring
    rw [e]
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + 1 + 1) = g at *
    refine (add_le_add (add_le_add (add_le_add_right a _) b) le_rfl).trans ?_
    calc 4 * 5 + 3 * 5 + g + g + 18 * (k + 1) = 2 * g + (18 * k + 53) * 1 := by ring
      _ ≤ 2 * g + (18 * k + 53) * g := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
      _ = (18 * k + 55) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k + X + Y) * (k + X + Y) + 78 * k + 96 * X + 96 * Y + 89) (by ring)) le_rfl
  · have a := ih x (lt_node _ _ _ _).1 k hx
    have l : leng (Wd y) ≤ 2 * wt y + 1 := by
      rw [Wd, leng_cons, (leng_Bw hy _ _).1]; exact add_le_add_left (Ln_le hy) _
    rw [G_kk, wt_kk]
    refine (word_rows (ls_Wd hy) k _).trans ?_
    generalize wt x = X at *
    generalize wt y = Y at *
    have a := a.trans (G_mono (le_wit Y (by ring) : k + X + 1 ≤ k + X + Y + 1))
    have o := one_le_G (k + X + Y + 1)
    refine le_trans ?_ (G_mono (le_wit 1 (by ring) : (k + X + Y + 1) + 1 ≤ k + (X + Y + 2) + 1))
    refine le_trans ?_ (G_step _)
    generalize Feq.G (k + X + Y + 1) = g at *
    refine (add_le_add_right (mul_le _ _ _ _ l (add_le_add_right a _)) _).trans ?_
    calc 21 + 6 * k + (2 * Y + 1) * (17 + 6 * k + g) = (21 + 6 * k + (2 * Y + 1) * (17 + 6 * k)) * 1 + (2 * Y + 1) * g := by ring
      _ ≤ (21 + 6 * k + (2 * Y + 1) * (17 + 6 * k)) * g + (2 * Y + 1) * g := add_le_add_left (mul_le _ _ _ _ le_rfl o) _
      _ = (39 + 12 * k + 36 * Y + 12 * (k * Y)) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k * k + X * X + Y * Y) + 32 * X * (k + Y) + 20 * (k * Y) + 52 * k + 28 * Y + 64 * X + 25) (by ring)) le_rfl
  · obtain ⟨lx, ly, lz⟩ : x < ff x y z ∧ y < ff x y z ∧ z < ff x y z := lt_node _ _ _ _
    have a := ih x lx k hx
    have b := ih y ly k hy
    have c := ih z lz k hz
    rw [G_ff, one_rows, wt_ff]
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
    refine (add_le_add (add_le_add (add_le_add (mul_le _ _ _ _ le_rfl a) (mul_le _ _ _ _ le_rfl b)) c) le_rfl).trans ?_
    calc 3 * g + 2 * g + g + 12 * (k + 1) = 6 * g + (12 * k + 12) * 1 := by ring
      _ ≤ 6 * g + (12 * k + 12) * g := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
      _ = (12 * k + 18) * g := by ring
      _ ≤ _ := mul_le _ _ _ _ (le_wit (16 * (k + X + Y + Z) * (k + X + Y + Z) + 52 * k + 64 * X + 64 * Y + 64 * Z + 46) (by ring)) le_rfl
  · have := ih x (lt_node _ _ _ _).2.2 (k + 1) hx
    rw [G_gg, RR_rai, wt_gg]
    exact this.trans (G_mono (le_wit 2 (by ring)))

/-! ### The nodes of the exponents -/

/-- 2^n. -/
noncomputable abbrev E2 (n : 𝔐.N) : 𝔐.N := pw (1 + 1) n
theorem e2_le (h : x ≤ y) : E2 x ≤ E2 y := pw_le le_self_add h
theorem e2_pos (x : 𝔐.N) : 1 ≤ E2 x := le_add_self.trans (lt_pw le_rfl x)
theorem wt_tb (b : 𝔐.N) : wt (tb b) ≤ wt b := by
  refine strong1 (R := fun b => wt (tb b) ≤ wt b) (by rdd [fn_wt.app1, fn_tb.app1]) (fun b ih => ?_) b
  rw [tb, tb_ex.choose_spec.2]
  split_ifs with h k
  · rw [wt_atom]; exact wt_pos _
  · have a := ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _))
    rw [wt_node, wt_atom]
    conv_rhs => rw [h, wt_node]
    exact add_le_add (add_le_add (add_le_add_right (wt_pos _) _) a) (wt_pos _)
  · rw [wt_atom]; exact wt_pos _
theorem wt_Kl (P b : 𝔐.N) : wt (Kl P b) ≤ wt P + 2 * wt b + 4 := by
  rw [Kl, wt_node, wt_atom]
  by_cases h : b = L0
  · rw [h, fp_L0, wt_L0]; exact le_wit 3 (by ring)
  · rw [fp_ne h, wt_node, wt_atom]
    calc 1 + (1 + wt P + wt (tb b) + 1) + wt b + 1 ≤ 1 + (1 + wt P + wt b + 1) + wt b + 1 := add_le_add_left (add_le_add_left (add_le_add_right (add_le_add_left (add_le_add_right (wt_tb b) _) _) _) _) _
      _ = _ := by ring
theorem wt_fL (x : 𝔐.N) : wt (fL x) ≤ 2 * wt x + 17 := by
  refine (wt_Kl _ _).trans ?_
  rw [wt_L0]
  refine (add_le_add_left (add_le_add_right (mul_le _ _ _ _ le_rfl (wt_Kl x L0)) _) _).trans ?_
  rw [wt_L0]; exact le_of_eq (by ring)
theorem wt_PI (B S : 𝔐.N) : wt (NxE.Clo.PI B S) ≤ 2 * wt B + 2 * wt S + 33 := by
  refine (wt_Kl _ _).trans ((add_le_add_left (add_le_add (wt_fL B) (mul_le _ _ _ _ le_rfl (wt_Kl S L0))) _).trans ?_)
  rw [wt_L0]; exact le_of_eq (by ring)
theorem wt_srt (x y : 𝔐.N) : wt (srt x y) ≤ 2 * wt x + 2 * wt y + 33 := by
  obtain ⟨B, S, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, -⟩ := srt_cases x y <;> rw [e]
  · exact wt_PI _ _
  · exact (wt_PI _ _).trans (le_of_eq (by ring))
theorem wt_VV (P T : 𝔐.N) : wt (VV P T) ≤ 2 * wt P + 2 * wt T + 21 :=
  (wt_Kl _ _).trans ((add_le_add_left (add_le_add_left (wt_fL P) _) _).trans (le_of_eq (by ring)))
theorem wt_tow (c : 𝔐.N) : wt (tow c) + 5 ≤ 12 * E2 (wt c) := by
  refine strong1 (R := fun c => wt (tow c) + 5 ≤ 12 * E2 (wt c)) (by rdd [fn_wt.app1, fn_tow.app1, fn_pw.app2]) (fun c ih => ?_) c
  rcases tow_cases c with ⟨h, e⟩ | e
  · have a := ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _))
    have w : wt (t2 c) + 1 ≤ wt c := by
      conv_rhs => rw [h, wt_node, wt_atom]
      exact le_wit 2 (by ring)
    rw [e]
    calc wt (Kl L0 (tow (t2 c))) + 5 ≤ wt (L0 : 𝔐.N) + 2 * wt (tow (t2 c)) + 4 + 5 := add_le_add_left (wt_Kl _ _) _
      _ = 2 * (wt (tow (t2 c)) + 5) := by rw [wt_L0]; ring
      _ ≤ 2 * (12 * E2 (wt (t2 c))) := mul_le _ _ _ _ le_rfl a
      _ = 12 * E2 (wt (t2 c) + 1) := by rw [E2, E2, pw_succ]; ring
      _ ≤ _ := mul_le _ _ _ _ le_rfl (e2_le w)
  · rw [e]
    calc wt (Kl L0 L0 : 𝔐.N) + 5 ≤ wt (L0 : 𝔐.N) + 2 * wt (L0 : 𝔐.N) + 4 + 5 := add_le_add_left (wt_Kl _ _) _
      _ = 12 * 1 := by rw [wt_L0]; ring
      _ ≤ _ := mul_le _ _ _ _ le_rfl (e2_pos _)
/-- Two exponents in one. -/
theorem e2_two (a b c : 𝔐.N) : (c + 1) * E2 (a + b) ≤ E2 (a + b + c) := by rw [E2, E2, pw_add _ (a + b) c, mul_comm]; exact mul_le _ _ _ _ le_rfl (lt_pw le_rfl c)
theorem wt_ta (h : Tt t) : wt (ta t) ≤ 64 * E2 (10 * wt t) := by
  refine strong1 (R := fun t => Tt t → wt (ta t) ≤ 64 * E2 (10 * wt t)) (by rdd [sig_tt.ap1, fn_wt.app1, fn_ta.app1, fn_pw.app2]) (fun t ih h => ?_) t h
  rcases tt_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, c, rfl, -, a⟩
  · rw [ta_cc]
    refine (wt_PI _ _).trans ?_
    rw [wt_L0]
    exact (le_wit 27 (by ring) : (2 * 1 + 2 * 1 + 33 : 𝔐.N) ≤ 64 * 1).trans (mul_le _ _ _ _ le_rfl (e2_pos _))
  · have a := ih _ (lt_node _ _ _ _).1 a
    have b := ih _ (lt_node _ _ _ _).2.1 b
    rw [ta_hh, wt_hh]
    refine (wt_srt _ _).trans ?_
    have p := e2_le (le_self_add : 10 * wt x ≤ 10 * wt x + 10 * wt y)
    have q := e2_le (le_add_self : 10 * wt y ≤ 10 * wt x + 10 * wt y)
    have r := e2_two (10 * wt x) (10 * wt y) 20
    have o := e2_pos (10 * wt x + 10 * wt y)
    rw [show 10 * (wt x + wt y + 2) = 10 * wt x + 10 * wt y + 20 by ring]
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (10 * wt x + 10 * wt y) = M at *
    calc 2 * wt (ta x) + 2 * wt (ta y) + 33 = 2 * wt (ta x) + 2 * wt (ta y) + 33 * 1 := by rw [mul_one]
      _ ≤ 2 * (64 * M) + 2 * (64 * M) + 33 * M :=
          add_le_add (add_le_add (mul_le _ _ _ _ le_rfl (a.trans (mul_le _ _ _ _ le_rfl p))) (mul_le _ _ _ _ le_rfl (b.trans (mul_le _ _ _ _ le_rfl q)))) (mul_le _ _ _ _ le_rfl o)
      _ ≤ 64 * ((20 + 1) * M) := le_wit (1055 * M) (by ring)
  · have a := ih _ (lt_node _ _ _ _).1 a
    have b : wt (tow c) ≤ 12 * E2 (wt c) := le_self_add.trans (wt_tow c)
    rw [ta_kk, wt_kk]
    refine (wt_VV _ _).trans ((add_le_add_left (add_le_add_left (mul_le _ _ _ _ le_rfl (wt_srt _ _)) _) _).trans ?_)
    have p := e2_le (le_self_add : 10 * wt x ≤ 10 * wt x + 10 * wt c)
    have q := e2_le (le_wit (10 * wt x + 9 * wt c) (by ring) : wt c ≤ 10 * wt x + 10 * wt c)
    have r := e2_two (10 * wt x) (10 * wt c) 20
    have o := e2_pos (10 * wt x + 10 * wt c)
    rw [show 10 * (wt x + wt c + 2) = 10 * wt x + 10 * wt c + 20 by ring]
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (10 * wt x + 10 * wt c) = M at *
    calc 2 * (2 * wt (ta x) + 2 * wt (tow c) + 33) + 2 * wt (tow c) + 21 = 4 * wt (ta x) + 6 * wt (tow c) + 87 * 1 := by ring
      _ ≤ 4 * (64 * M) + 6 * (12 * M) + 87 * M :=
          add_le_add (add_le_add (mul_le _ _ _ _ le_rfl (a.trans (mul_le _ _ _ _ le_rfl p))) (mul_le _ _ _ _ le_rfl (b.trans (mul_le _ _ _ _ le_rfl q)))) (mul_le _ _ _ _ le_rfl o)
      _ ≤ 64 * ((20 + 1) * M) := le_wit (929 * M) (by ring)
theorem wt_nd (c : 𝔐.N) : wt (nd c) = wt c + 3 := by rw [nd, wt_node, wt_atom]; ring
theorem wt_tw : wt (tw : 𝔐.N) = 4 := by rw [tw, wt_node, wt_atom]; ring
theorem wt_cl (s : 𝔐.N) : wt (cl s) ≤ 3 * lz s + 7 := by
  refine strong1 (R := fun s => wt (cl s) ≤ 3 * lz s + 7) (by rdd [fn_wt.app1, fn_cl.app1, fn_lz.app1]) (fun s ih => ?_) s
  by_cases h : s = 0
  · rw [h, cl_nil, wt_nd, wt_tw]; exact le_wit (3 * lz (0 : 𝔐.N)) (by ring)
  · rw [cl_ne h, wt_nd, lz_ne h]
    exact (add_le_add_left (ih _ (tl_lt h)) _).trans (le_wit (3 * qs (ato s) + 3) (by ring))
theorem wt_cm (N : 𝔐.N) : wt (cm N) ≤ 3 * qs N + 10 := by
  unfold cm
  split_ifs with h
  · exact (wt_cl 0).trans (by rw [lz_zero]; exact le_wit (3 * qs N) (by ring))
  · rw [wt_nd, qs_ne h]
    exact (add_le_add_left (wt_cl _) _).trans (le_wit (3 * (hd N + 1 + qs (t1 N) + qs (t2 N))) (by ring))
theorem wt_Re (u : 𝔐.N) : wt (Re u) ≤ 40 * qs u ∧ wt (Su u) ≤ 40 * lz u := by
  refine strong1 (R := fun u => wt (Re u) ≤ 40 * qs u ∧ wt (Su u) ≤ 40 * lz u) (by rdd [fn_wt.app1, fn_Re.app1, fn_Su.app1, fn_qs.app1, fn_lz.app1]) (fun u ih => ?_) u
  by_cases h : u = 0
  · rw [h, Re_0, Su_0, wt_cc, sy_s0, lz_zero]; exact ⟨le_wit 79 (by ring), le_wit 39 (by ring)⟩
  · constructor
    · rw [Re_ne h, wt_kk, qs_ne h]
      exact (add_le_add_left (add_le_add (ih _ (t3_lt h)).2 (wt_cm _)) _).trans (le_wit (40 * hd u + 28 + 40 * qs (t1 u) + 37 * qs (t2 u)) (by ring))
    · rw [Su_ne h, wt_hh, wt_kk, wt_tw, lz_ne h]
      exact (add_le_add_left (add_le_add (add_le_add_left (add_le_add_left (ih _ (ato_lt h)).1 _) _) (ih _ (tl_lt h)).2) _).trans (le_wit 72 (by ring))
theorem wt_K (h : Ex e) : wt (K e) ≤ 5 * wt e := by
  refine strong1 (R := fun e => Ex e → wt (K e) ≤ 5 * wt e) (by rdd [sig_ex.ap1, fn_wt.app1, fn_K.app1]) (fun e ih h => ?_) e h
  rcases ex_iff.mp h with rfl | rfl | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, rfl, ha, hb, -⟩
  · rw [K_a0, wt_hh, wt_cc, wt_atom]; exact le_wit 1 (by ring)
  · rw [K_a1, wt_kk, wt_cc, wt_atom]; exact le_wit 1 (by ring)
  · rw [K_n0, wt_hh, wt_node, wt_atom]
    exact (add_le_add_left (add_le_add (ih _ (lt_node _ _ _ _).1 ha) (ih _ (lt_node _ _ _ _).2.1 hb)) _).trans (le_wit 8 (by ring))
  · rw [K_n1, wt_kk, wt_node, wt_atom]
    exact (add_le_add_left (add_le_add (ih _ (lt_node _ _ _ _).1 ha) (ih _ (lt_node _ _ _ _).2.1 hb)) _).trans (le_wit 8 (by ring))
theorem wt_lab (u : 𝔐.N) : wt (K (lab u)) ≤ 725 * E2 (400 * qs u) := by
  have a := wt_ta (tt_Re u)
  have b := e2_le ((mul_le _ _ _ _ le_rfl (wt_Re u).1).trans (le_of_eq (by ring)) : 10 * wt (Re u) ≤ 400 * qs u)
  have o := e2_pos (400 * qs u)
  refine (wt_K (ex_fb (fb_lab u))).trans ?_
  calc 5 * wt (lab u) ≤ 5 * (2 * (64 * E2 (400 * qs u)) + 17 * E2 (400 * qs u)) := mul_le _ _ _ _ le_rfl ((wt_fL _).trans (add_le_add (mul_le _ _ _ _ le_rfl (a.trans (mul_le _ _ _ _ le_rfl b))) ((le_of_eq (by ring)).trans (mul_le _ _ _ _ le_rfl o))))
    _ = _ := by ring

/-! ### The nodes and the rows of `Qn` -/

theorem e2_fac {a m n : 𝔐.N} (c : 𝔐.N) (h : a + c ≤ n) (l : m ≤ c + 1) : m * E2 a ≤ E2 n := by
  refine le_trans ?_ (e2_le h)
  rw [E2, E2, pw_add _ a c, mul_comm]; exact mul_le _ _ _ _ le_rfl (l.trans (lt_pw le_rfl c))
theorem wt_Qn (u : 𝔐.N) : wt (Qn u) ≤ 1024 * E2 (400 * qs u) ∧ wt (nv (Lk u)) ≤ 1024 * E2 (400 * lz u) := by
  refine strong1 (R := fun u => wt (Qn u) ≤ 1024 * E2 (400 * qs u) ∧ wt (nv (Lk u)) ≤ 1024 * E2 (400 * lz u)) (by rdd [fn_wt.app1, fn_Qn.app1, fn_nv.app1, fn_Lk.app1, fn_qs.app1, fn_lz.app1, fn_pw.app2]) (fun u ih => ?_) u
  have wz : wt (nv (zz : 𝔐.N)) = 4 := by rw [show (zz : 𝔐.N) = gg cc from rfl, nv_gg, nv_cc, wt_gg, wt_cc]; ring
  have small {m : 𝔐.N} (n : 𝔐.N) (h : m ≤ 1024) : m ≤ 1024 * E2 n := h.trans ((le_of_eq (by ring)).trans (mul_le _ _ _ _ le_rfl (e2_pos n)))
  by_cases h : u = 0
  · rw [h, Qn, Qk_seed, Lk_nil, wz, nv_cc, wt_cc]; exact ⟨small _ (le_wit 1020 (by ring)), small _ (le_wit 1023 (by ring))⟩
  have a1 := (ih _ (t1_lt h)).1
  have a2 := (ih _ (t2_lt h)).1
  have a3 := (ih _ (t3_lt h)).2
  constructor
  · have lab' := wt_lab (t2 u)
    have o := e2_pos (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))
    have b1 := a1.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t2 u) + lz (t3 u))) (by ring) : 400 * qs (t1 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b2 := a2.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + lz (t3 u))) (by ring) : 400 * qs (t2 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b3 := a3.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + qs (t2 u))) (by ring) : 400 * lz (t3 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b4 := lab'.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + lz (t3 u))) (by ring) : 400 * qs (t2 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have r : 401 * E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) ≤ E2 (400 * qs u) := e2_fac 400 (by rw [qs_ne h]; exact le_wit (400 * hd u) (by ring)) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) = M at *
    have fin {A B : 𝔐.N} (h : A ≤ 3 * (1024 * M) + 20 * M) (_ : B = B) : A ≤ 1024 * (401 * M) := h.trans (le_wit (407532 * M) (by ring))
    have q2 : wt (nv (Qk (t2 u))) ≤ 1024 * M := b2
    have q1 : wt (nv (Qk (t1 u))) ≤ 1024 * M := b1
    refine fin (B := 0) ?_ rfl
    rw [Qn, Qk, qk_ex.choose_spec.choose_spec.2.2.1, if_neg h]
    change wt (nv (if hd u = 0 then ff (Qk (t1 u)) (Qk (t2 u)) (Lk (t3 u)) else if hd u = 1 then hh (Qk (t2 u)) (ff zz (Qk (t2 u)) (Lk (t3 u))) else if cE (t2 u) Cml.ell = .lt then kk (lab (t2 u)) (ff zz zz (Lk (t3 u))) else gg (ff zz zz (Lk (t3 u))))) ≤ _
    split_ifs
    · rw [nv_ff, wt_ff]
      exact (add_le_add (add_le_add (add_le_add q1 q2) b3) o).trans (le_wit (19 * M) (by ring))
    · rw [nv_hh, nv_ff, wt_hh, wt_ff, wz]
      calc wt (nv (Qk (t2 u))) + (4 + wt (nv (Qk (t2 u))) + wt (nv (Lk (t3 u))) + 1) + 2 = (wt (nv (Qk (t2 u))) + wt (nv (Qk (t2 u))) + wt (nv (Lk (t3 u)))) + 7 * 1 := by ring
        _ ≤ (1024 * M + 1024 * M + 1024 * M) + 7 * M := add_le_add (add_le_add (add_le_add q2 q2) b3) (mul_le _ _ _ _ le_rfl o)
        _ ≤ _ := le_wit (13 * M) (by ring)
    · rw [nv_kk, nv_ff, wt_kk, wt_ff, wz]
      calc 4 + 4 + wt (nv (Lk (t3 u))) + 1 + wt (K (lab (t2 u))) + 2 = (wt (nv (Lk (t3 u))) + wt (K (lab (t2 u)))) + 11 * 1 := by ring
        _ ≤ (1024 * M + 725 * M) + 11 * M := add_le_add (add_le_add b3 b4) (mul_le _ _ _ _ le_rfl o)
        _ ≤ _ := le_wit (1332 * M) (by ring)
    · rw [nv_gg, nv_ff, wt_gg, wt_ff, wz]
      calc 4 + 4 + wt (nv (Lk (t3 u))) + 1 + 3 = wt (nv (Lk (t3 u))) + 12 * 1 := by ring
        _ ≤ 1024 * M + 12 * M := add_le_add b3 (mul_le _ _ _ _ le_rfl o)
        _ ≤ _ := le_wit (2056 * M) (by ring)
  · have c1 := (ih _ (ato_lt h)).1
    have c2 := (ih _ (tl_lt h)).2
    have o := e2_pos (400 * (qs (ato u) + lz (tl u)))
    have b1 := c1.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * lz (tl u)) (by ring) : 400 * qs (ato u) ≤ 400 * (qs (ato u) + lz (tl u)))))
    have b2 := c2.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * qs (ato u)) (by ring) : 400 * lz (tl u) ≤ 400 * (qs (ato u) + lz (tl u)))))
    have r : 401 * E2 (400 * (qs (ato u) + lz (tl u))) ≤ E2 (400 * lz u) := e2_fac 400 (by rw [lz_ne h]; exact le_wit 400 (by ring)) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (400 * (qs (ato u) + lz (tl u))) = M at *
    rw [Lk_ne h, nv_ff, nv_cc, wt_ff, wt_cc]
    calc wt (Qn (ato u)) + 1 + wt (nv (Lk (tl u))) + 1 = (wt (Qn (ato u)) + wt (nv (Lk (tl u)))) + 2 * 1 := by ring
      _ ≤ (1024 * M + 1024 * M) + 2 * M := add_le_add (add_le_add b1 b2) (mul_le _ _ _ _ le_rfl o)
      _ ≤ _ := le_wit (408574 * M) (by ring)
/-- **The rows of the tapes of `Qn u`.** -/
theorem rows_Qn (k : 𝔐.N) : ∃ k' : 𝔐.N, ∀ u i : 𝔐.N, qs u ≤ k + i → leng (RR 0 (Ktc.G (Qn u))) ≤ Fnl.hh k' i := by
  refine ⟨E2 (800 * k + 2849), fun u i h => ?_⟩
  refine (rows_nt _ 0 (Qn_nt u)).trans ?_
  have o := e2_pos (400 * qs u)
  have a : 0 + wt (Qn u) + 1 ≤ E2 (400 * (k + i) + 1024) := by
    refine le_trans ?_ (e2_fac 1024 (add_le_add_left (mul_le _ _ _ _ le_rfl h) _) (le_rfl : (1024 + 1 : 𝔐.N) ≤ 1024 + 1))
    calc 0 + wt (Qn u) + 1 ≤ 0 + 1024 * E2 (400 * qs u) + E2 (400 * qs u) := add_le_add (add_le_add_right (wt_Qn u).1 _) o
      _ = _ := by ring
  refine (G_mono a).trans ?_
  unfold Feq.G Fnl.hh
  refine pw_le le_self_add ?_
  rw [pw_mul]
  calc 4 * (E2 (400 * (k + i) + 1024) * E2 (400 * (k + i) + 1024)) = 4 * E2 (400 * (k + i) + 1024 + (400 * (k + i) + 1024)) := by rw [E2, E2, ← pw_add]
    _ ≤ E2 ((800 * k + 2849) * (i + 1)) := e2_fac 3 (le_wit (800 * (k * i) + 2049 * i + 798) (by ring)) (le_of_eq (by ring))
end

#print axioms rows_Qn
end LogicUnity.CrossRepo.WeakBase.FinTap
