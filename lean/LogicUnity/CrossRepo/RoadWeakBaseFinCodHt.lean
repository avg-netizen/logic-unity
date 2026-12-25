import LogicUnity.CrossRepo.RoadWeakBaseFinGamHtVal
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxDef

/-!
# WEAK BASE, the finite form for canonical codes: heights of the names, and the sizes of their values

In every model of RCA₀, for the names of `RoadWeakBaseCovUpName` (sets of labels, `Cup`) and `RoadWeakBaseCovUpBoxDef` (names with boxes, `Cup.Box`).
* `hv X`, `hl X`: **the height of a set of labels or a part, and of a list of parts**. A number in a name (the m in `nS m M`, the bound n in `nB T n`) counts with its value, since `nu n` and `Nj j` have about 4n symbols.
* **`qs_v`**: the value of X has at most 2^(hv X + 7) symbols.
* `hw W`: **the height of a name with boxes**; a box k[p; L, d] counts hv L and the number d.
* **`qs_V`**: the value of W has at most 2^(4 · hw W + 7) symbols. The proof is that of `RoadWeakBaseFinGamHtVal`.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open RCA0
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz lz_ne lz_hd lz_tm lz_zero sy_s0 qs_mv si_lz)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.Fnf (fn_pw pw_succ pw_one pw_add lt_pw)
open LogicUnity.CrossRepo.WeakBase.Wob (at')
open LogicUnity.CrossRepo.WeakBase.FinTap (E2 e2_le e2_pos)
open LogicUnity.CrossRepo.WeakBase.FinTap.Hts (fn_max lz_at lz_ins lz_I qs_H qs_Nj qs_gE e2_one two_e2)
open LogicUnity.CrossRepo.WeakBase.Cup (sc sc_inj nC nE nL nB nW nD nS Nj)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d k m n q s x y z L T X Y W R : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The height of a set of labels -/

open Classical in
/-- The part of the first place. -/
noncomputable def pa1 (f g : 𝔐.N → 𝔐.N) (X : 𝔐.N) : 𝔐.N := if lb X = sc 6 then t1 X else if lb X = sc 2 ∨ lb X = sc 3 then f (t1 X) else g (t1 X)
open Classical in
/-- The part of the second place. -/
noncomputable def pa2 (g : 𝔐.N → 𝔐.N) (X : 𝔐.N) : 𝔐.N := if lb X = sc 3 then t2 X else g (t2 X)
theorem hv_ex : ∃ f g : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => f (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) ∧
    (∀ X, X ≠ 0 → f X = max (pa1 f g X) (pa2 g X) + 1) ∧ f 0 = 0 ∧ (∀ X, X ≠ 0 → g X = max (f (hd X)) (g (tl X)) + 1) ∧ g 0 = 0 := by
  classical
  have s6 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => lb (v 0) = sc 6 := by generalize (sc 6 : 𝔐.N) = c; tdd
  have s2 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => lb (v 0) = sc 2 := by generalize (sc 2 : 𝔐.N) = c; tdd
  have s3 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => lb (v 0) = sc 3 := by generalize (sc 3 : 𝔐.N) = c; tdd
  have a1 : Fn fun v : Fin 2 → 𝔐.N => pa1 (fun x => fst (ent (v 1) x)) (fun x => snd (ent (v 1) x)) (v 0) := .ite s6 (by tdd) (.ite (s2.or s3) (by tdd) (by tdd))
  have a2 : Fn fun v : Fin 2 → 𝔐.N => pa2 (fun x => snd (ent (v 1) x)) (v 0) := .ite s3 (by tdd) (by tdd)
  have a3 : Fn fun v : Fin 2 → 𝔐.N => fst (ent (v 1) (hd (v 0))) := by tdd
  have a4 : Fn fun v : Fin 2 → 𝔐.N => snd (ent (v 1) (tl (v 0))) := by tdd
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun X s => if X = 0 then pair 0 0 else pair (max (pa1 (fun x => fst (ent s x)) (fun x => snd (ent s x)) X) (pa2 (fun x => snd (ent s x)) X) + 1) (max (fst (ent s (hd X))) (snd (ent s (tl X))) + 1))
    (.ite (by tdd) (.const _) (.pair ((fn_max a1 a2).add (.const _)) ((fn_max a3 a4).add (.const _))))
  refine ⟨fun X => fst (F X), fun X => snd (F X), by rdd [hF.app1], by rdd [hF.app1], fun X h => ?_, ?_, fun X h => ?_, ?_⟩
  · obtain ⟨s, k, val⟩ := e X
    beta_reduce; rw [k, if_neg h, fst_pair]
    simp only [pa1, pa2, val _ (t1_lt h), val _ (t2_lt h)]
  · obtain ⟨s, k, -⟩ := e 0; beta_reduce; rw [k, if_pos rfl, fst_pair]
  · obtain ⟨s, k, val⟩ := e X
    beta_reduce; rw [k, if_neg h, snd_pair, val _ (hd_lt h), val _ (tl_lt h)]
  · obtain ⟨s, k, -⟩ := e 0; beta_reduce; rw [k, if_pos rfl, snd_pair]
/-- **The height of a set of labels, or of a part.** -/
noncomputable def hv (X : 𝔐.N) : 𝔐.N := hv_ex.choose X
/-- **The height of a list of parts.** -/
noncomputable def hl (X : 𝔐.N) : 𝔐.N := hv_ex.choose_spec.choose X
theorem fn_hv : Fn fun v : Fin 1 → 𝔐.N => hv (v 0) := hv_ex.choose_spec.choose_spec.1
theorem fn_hl : Fn fun v : Fin 1 → 𝔐.N => hl (v 0) := hv_ex.choose_spec.choose_spec.2.1
theorem hv_ne (h : X ≠ 0) : hv X = max (pa1 hv hl X) (pa2 hl X) + 1 := hv_ex.choose_spec.choose_spec.2.2.1 X h
@[simp] theorem hv_zero : hv (0 : 𝔐.N) = 0 := hv_ex.choose_spec.choose_spec.2.2.2.1
theorem hl_ne (h : X ≠ 0) : hl X = max (hv (hd X)) (hl (tl X)) + 1 := hv_ex.choose_spec.choose_spec.2.2.2.2.1 X h
@[simp] theorem hl_zero : hl (0 : 𝔐.N) = 0 := hv_ex.choose_spec.choose_spec.2.2.2.2.2
@[simp] theorem hl_cons (b X : 𝔐.N) : hl (cons b X) = max (hv b) (hl X) + 1 := by rw [hl_ne (cons_ne _ _), hd_cons, tl_cons]
theorem hl_hd (h : X ≠ 0) : hv (hd X) + 1 ≤ hl X := by rw [hl_ne h]; exact add_le_add_left (le_max_left _ _) 1
theorem hl_tl (h : X ≠ 0) : hl (tl X) + 1 ≤ hl X := by rw [hl_ne h]; exact add_le_add_left (le_max_right _ _) 1
theorem hv_node (i : ℕ) (x y : 𝔐.N) : hv (node (sc i) x y 0) = max (if i = 6 then x else if i = 2 ∨ i = 3 then hv x else hl x) (if i = 3 then y else hl y) + 1 := by
  rw [hv_ne (node_ne _ _ _ _), pa1, pa2, lb_node, t1_node, t2_node]; simp only [sc_inj]
@[simp] theorem hv_nC (X Y : 𝔐.N) : hv (nC X Y) = max (hl X) (hl Y) + 1 := by rw [nC, hv_node]; simp
@[simp] theorem hv_nL (T : 𝔐.N) : hv (nL T) = hv T + 1 := by rw [nL, hv_node]; simp
@[simp] theorem hv_nB (T n : 𝔐.N) : hv (nB T n) = max (hv T) n + 1 := by rw [nB, hv_node]; simp
@[simp] theorem hv_nW (X : 𝔐.N) : hv (nW X) = hl X + 1 := by rw [nW, hv_node]; simp
@[simp] theorem hv_nD (X : 𝔐.N) : hv (nD X) = hl X + 1 := by rw [nD, hv_node]; simp
@[simp] theorem hv_nS (m M : 𝔐.N) : hv (nS m M) = max m (hl M) + 1 := by rw [nS, hv_node]; simp

/-! ### The values of the sets of labels -/

theorem lz_rs (j : 𝔐.N) : lz (Cup.rs j) = 4 * j + 1 := by
  refine strong1 (R := fun j => lz (Cup.rs j) = 4 * j + 1) (by gdd [fn_lz.app1, Cup.fn_rs.app1]) (fun j ih => ?_) j
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · rw [Cup.rs_zero, lz_zero]; ring
  · rw [Cup.rs_succ, lz_at, ih j (lt_succ_self j), sy_s0]; ring
theorem qs_nj (j : 𝔐.N) : qs (Nj j) = 4 * j + 6 := by rw [Nj, Cup.F, qs_mv, sy_s0, lz_rs]; ring
theorem qs_ell : qs (Cml.ell : 𝔐.N) = 18 := by
  rw [Cml.ell, qs_mv, qs_mv, show tm (mv 0 0 0 0 + 1) 0 0 = cons (at' (mv 0 0 0 (0 : 𝔐.N))) 0 from rfl, lz_at, qs_mv, lz_zero, sy_s0]; ring
theorem qs_nu (n : 𝔐.N) : qs (Cup.nu n) ≤ 4 * n + 18 := by
  unfold Cup.nu; split_ifs with h
  · refine (qs_H _ _).trans ((add_le_add_left (add_le_add_left (lz_I _ _) _) _).trans ?_)
    rw [lz_zero, Cup.F, qs_mv, sy_s0, lz_zero]; exact le_wit (4 * n) (by ring)
  · rw [qs_nj]
    exact (add_le_add_left (mul_le _ _ _ _ le_rfl (pd_le n)) 6).trans (le_wit 12 (by ring))
/-- A number counts with its value. -/
theorem num_e2 (n : 𝔐.N) : 4 * n + 96 ≤ E2 (n + 7) := by
  have a : n + 1 ≤ E2 n := lt_pw (le_refl (1 + 1 : 𝔐.N)) n
  have e : E2 (n + 7) = 128 * E2 n := by
    rw [show n + 7 = n + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]; ring
  rw [e]
  exact le_trans (le_wit (124 * n + 32) (by ring)) (mul_le _ _ _ _ (le_refl (128 : 𝔐.N)) a)
/-- One step for a part. -/
theorem v_step (h : X ≠ 0) : ∃ a b : 𝔐.N, qs (Cup.v X) ≤ a + b + 40 ∧
    (a ≤ 4 * pa1 hv hl X + 14 ∨ a = qs (Cup.v (t1 X)) ∧ pa1 hv hl X = hv (t1 X) ∨ a = lz (Cup.V (t1 X)) ∧ pa1 hv hl X = hl (t1 X)) ∧
    (b ≤ 4 * pa2 hl X + 18 ∨ b = lz (Cup.V (t2 X)) ∧ pa2 hl X = hl (t2 X)) := by
  classical
  have n (i j : ℕ) (h : i ≠ j) (e : lb X = sc i) : ¬ lb X = sc j := fun k => h (sc_inj.mp (e.symm.trans k))
  rw [Cup.v_eq, Cup.sv, if_neg h]
  by_cases h0 : lb X = sc 0
  · refine ⟨lz (Cup.V (t1 X)), lz (Cup.V (t2 X)), ?_, .inr (.inr ⟨rfl, ?_⟩), .inr ⟨rfl, ?_⟩⟩
    · rw [if_pos h0]
      refine (qs_H _ _).trans ?_
      rw [sy_s0]
      refine (add_le_add_left (add_le_add_left ((lz_I _ _).trans (add_le_add_left (add_le_add (lz_I _ _) (qs_H _ _)) _)) _) _).trans ?_
      rw [lz_zero, sy_s0]
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right (qs_H _ _) _) _) _) _) _) _).trans ?_
      rw [sy_s0]; exact le_wit 8 (by ring)
    · rw [pa1, if_neg (n _ _ (by decide) h0), if_neg (not_or.mpr ⟨n _ _ (by decide) h0, n _ _ (by decide) h0⟩)]
    · rw [pa2, if_neg (n _ _ (by decide) h0)]
  rw [if_neg h0]
  by_cases h1 : lb X = sc 1
  · refine ⟨0, 0, ?_, .inl _root_.zero_le, .inl _root_.zero_le⟩
    rw [if_pos h1, sy_s0]; exact le_wit 38 (by ring)
  rw [if_neg h1]
  by_cases h2 : lb X = sc 2
  · refine ⟨qs (Cup.v (t1 X)), 0, ?_, .inr (.inl ⟨rfl, ?_⟩), .inl _root_.zero_le⟩
    · rw [if_pos h2]
      refine (qs_H _ _).trans ((add_le_add_left (add_le_add_left (lz_I _ _) _) _).trans ?_)
      rw [lz_zero, sy_s0]; exact le_wit 28 (by ring)
    · rw [pa1, if_neg (n _ _ (by decide) h2), if_pos (.inl h2)]
  rw [if_neg h2]
  by_cases h3 : lb X = sc 3
  · refine ⟨qs (Cup.v (t1 X)), 4 * t2 X + 18, ?_, .inr (.inl ⟨rfl, ?_⟩), .inl ?_⟩
    · rw [if_pos h3]
      refine (qs_H _ _).trans ((add_le_add_left (add_le_add_left ((lz_I _ _).trans (add_le_add_left (add_le_add_left (lz_I _ _) _) _)) _) _).trans ?_)
      rw [lz_zero, sy_s0]
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_right (qs_nu _) _) _) _) _) _) _).trans (le_wit 26 (by ring))
    · rw [pa1, if_neg (n _ _ (by decide) h3), if_pos (.inr h3)]
    · rw [pa2, if_pos h3]
  rw [if_neg h3]
  by_cases h4 : lb X = sc 4
  · refine ⟨lz (Cup.V (t1 X)), 0, ?_, .inr (.inr ⟨rfl, ?_⟩), .inl _root_.zero_le⟩
    · rw [if_pos h4]; refine (qs_H _ _).trans ?_
      rw [qs_Nj]; exact le_wit 27 (by ring)
    · rw [pa1, if_neg (n _ _ (by decide) h4), if_neg (not_or.mpr ⟨n _ _ (by decide) h4, n _ _ (by decide) h4⟩)]
  rw [if_neg h4]
  by_cases h5 : lb X = sc 5
  · refine ⟨lz (Cup.V (t1 X)), 0, ?_, .inr (.inr ⟨rfl, ?_⟩), .inl _root_.zero_le⟩
    · rw [if_pos h5]; refine (qs_H _ _).trans ?_
      rw [sy_s0]; exact le_wit 31 (by ring)
    · rw [pa1, if_neg (n _ _ (by decide) h5), if_neg (not_or.mpr ⟨n _ _ (by decide) h5, n _ _ (by decide) h5⟩)]
  rw [if_neg h5]
  by_cases h6 : lb X = sc 6
  · refine ⟨4 * t1 X + 10, lz (Cup.V (t2 X)), ?_, .inl ?_, .inr ⟨rfl, ?_⟩⟩
    · rw [if_pos h6]; refine (qs_H _ _).trans ?_
      rw [qs_nj]; exact le_wit 33 (by ring)
    · rw [pa1, if_pos h6]; exact le_wit 4 (by ring)
    · rw [pa2, if_neg (n _ _ (by decide) h6)]
  · refine ⟨0, 0, ?_, .inl _root_.zero_le, .inl _root_.zero_le⟩
    rw [if_neg h6, qs_ell]; exact le_wit 22 (by ring)
/-- **The value of a set of labels, of a part, and of a list, by the height.** -/
theorem qs_vV (X : 𝔐.N) : qs (Cup.v X) + 64 ≤ E2 (hv X + 7) ∧ lz (Cup.V X) + 64 ≤ E2 (hl X + 7) := by
  refine strong1 (R := fun X => qs (Cup.v X) + 64 ≤ E2 (hv X + 7) ∧ lz (Cup.V X) + 64 ≤ E2 (hl X + 7)) (by rdd [fn_qs.app1, Cup.fn_v.app1, fn_lz.app1, Cup.fn_V.app1, fn_hv.app1, fn_hl.app1, fn_pw.app2]) (fun X ih => ?_) X
  by_cases X0 : X = 0
  · have e := num_e2 (0 : 𝔐.N)
    rw [X0, Cup.v_E, Cup.V_nil, hv_zero, hl_zero, qs_ell, lz_zero]
    exact ⟨(le_wit 14 (by ring)).trans e, (le_wit 31 (by ring)).trans e⟩
  have num {n a : 𝔐.N} (h : a ≤ 4 * n + 18) : a + 64 ≤ E2 (n + 7) := ((add_le_add_left h 64).trans (le_wit 14 (by ring))).trans (num_e2 n)
  constructor
  · obtain ⟨a, b, h, ha, hb⟩ := v_step X0
    have a' : a + 64 ≤ E2 (pa1 hv hl X + 7) := by
      rcases ha with ha | ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact num (ha.trans (le_wit 4 (by ring)))
      · rw [e]; exact (ih _ (t1_lt X0)).1
      · rw [e]; exact (ih _ (t1_lt X0)).2
    have b' : b + 64 ≤ E2 (pa2 hl X + 7) := by
      rcases hb with hb | ⟨rfl, e⟩
      · exact num hb
      · rw [e]; exact (ih _ (t2_lt X0)).2
    rw [hv_ne X0]
    generalize pa1 hv hl X = u at *
    generalize pa2 hl X = w at *
    exact ((add_le_add_left h 64).trans (le_wit 24 (by ring))).trans (two_e2 (a'.trans (e2_le (add_le_add_left (le_max_left u w) 7))) (b'.trans (e2_le (add_le_add_left (le_max_right u w) 7))) (le_of_eq (by ring)))
  · have h : lz (Cup.V X) ≤ lz (Cup.V (tl X)) + qs (Cup.v (hd X)) + 2 := by rw [Cup.V_eq, Cup.sV, if_neg X0]; exact lz_I _ _
    have a' := (ih _ (tl_lt X0)).2; have b' := (ih _ (hd_lt X0)).1
    rw [hl_ne X0]
    generalize hv (hd X) = u at *
    generalize hl (tl X) = w at *
    exact ((add_le_add_left h 64).trans (le_wit 62 (by ring))).trans (two_e2 (a'.trans (e2_le (add_le_add_left (le_max_right u w) 7))) (b'.trans (e2_le (add_le_add_left (le_max_left u w) 7))) (le_of_eq (by ring)))
/-- **The value of a set of labels L has at most 2^(hv L + 7) symbols.** -/
theorem qs_v (L : 𝔐.N) : qs (Cup.v L) + 32 ≤ E2 (hv L + 7) := (add_le_add_right (le_wit 32 (by ring)) _).trans (qs_vV L).1

/-! ### The names with boxes -/

open Classical in
/-- The part of a box k[p; L, d], or of another box. -/
noncomputable def bx (f : 𝔐.N → 𝔐.N) (b : 𝔐.N) : 𝔐.N := if lb b = 1 then max (hv (t2 b)) (t3 b) else max (f (pd (t2 b))) (f (pd (t3 b)))
theorem hw_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ (∀ W, W ≠ 0 → F W = max (F (tl W)) (max (F (pd (t1 (hd W)))) (bx F (hd W))) + 1) ∧ F 0 = 0 := by
  classical
  have p1 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (pd (t1 (hd (v 0)))) := by tdd
  have p2 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (pd (t2 (hd (v 0)))) := by tdd
  have p3 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (pd (t3 (hd (v 0)))) := by tdd
  have p4 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (tl (v 0)) := by tdd
  have p5 : Fn fun v : Fin 2 → 𝔐.N => hv (t2 (hd (v 0))) := fn_hv.app1 (by tdd)
  have p6 : Fn fun v : Fin 2 → 𝔐.N => t3 (hd (v 0)) := by tdd
  have l : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => lb (hd (v 0)) = 1 := by tdd
  have z : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => v 0 = 0 := by tdd
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 0 else max (ent s (tl W)) (max (ent s (pd (t1 (hd W)))) (bx (fun x => ent s x) (hd W))) + 1)
    (.ite z (.const _) ((fn_max p4 (fn_max p1 (.ite l (fn_max p5 p6) (fn_max p2 p3)))).add (.const _)))
  refine ⟨F, hF, fun W W0 => ?_, by obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]⟩
  obtain ⟨s, h, val⟩ := e W
  have q {c : 𝔐.N} (l : c ≤ hd W) := val (pd c) ((pd_le _).trans_lt (l.trans_lt (hd_lt W0)))
  rw [h, if_neg W0, val _ (tl_lt W0), bx, bx, q (Wob.t1_le _), q (Wob.t2_le _), q (Wob.t3_le _)]
/-- **The height of a name.** -/
noncomputable def hw (W : 𝔐.N) : 𝔐.N := hw_ex.choose W
theorem fn_hw : Fn fun v : Fin 1 → 𝔐.N => hw (v 0) := hw_ex.choose_spec.1
@[simp] theorem hw_zero : hw (0 : 𝔐.N) = 0 := hw_ex.choose_spec.2.2
theorem hw_ne (h : W ≠ 0) : hw W = max (hw (tl W)) (max (hw (pd (t1 (hd W)))) (bx hw (hd W))) + 1 := hw_ex.choose_spec.2.1 W h
theorem hw_cons (b R : 𝔐.N) : hw (cons b R) = max (hw R) (max (hw (pd (t1 b))) (bx hw b)) + 1 := by rw [hw_ne (cons_ne _ _), hd_cons, tl_cons]
theorem hw_tl (h : W ≠ 0) : hw (tl W) + 1 ≤ hw W := by rw [hw_ne h]; exact add_le_add_left (le_max_left _ _) 1
theorem hw_p1 (h : W ≠ 0) : hw (pd (t1 (hd W))) + 1 ≤ hw W := by rw [hw_ne h]; exact add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) 1
theorem hw_bx (h : W ≠ 0) : bx hw (hd W) + 1 ≤ hw W := by rw [hw_ne h]; exact add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) 1
theorem hw_p2 (h : W ≠ 0) (l : lb (hd W) ≠ 1) : hw (pd (t2 (hd W))) + 1 ≤ hw W := (add_le_add_left (by rw [bx, if_neg l]; exact le_max_left _ _) 1).trans (hw_bx h)
theorem hw_p3 (h : W ≠ 0) (l : lb (hd W) ≠ 1) : hw (pd (t3 (hd W))) + 1 ≤ hw W := (add_le_add_left (by rw [bx, if_neg l]; exact le_max_right _ _) 1).trans (hw_bx h)
theorem hw_lab (h : W ≠ 0) (l : lb (hd W) = 1) : hv (t2 (hd W)) + 1 ≤ hw W := (add_le_add_left (by rw [bx, if_pos l]; exact le_max_left _ _) 1).trans (hw_bx h)
theorem hw_num (h : W ≠ 0) (l : lb (hd W) = 1) : t3 (hd W) + 1 ≤ hw W := (add_le_add_left (by rw [bx, if_pos l]; exact le_max_right _ _) 1).trans (hw_bx h)

/-! ### The values of the names with boxes -/

section
open LogicUnity.CrossRepo.WeakBase.Cup.Box (V A mB mS qv kL bg fb fn_V fn_A A_nil A_ne V_def kL_nil kL_ex fb_lt)
/-- The symbols of the four sums of a name. -/
noncomputable def Sz (W : 𝔐.N) : 𝔐.N := lz (A 0 W) + lz (A 1 W) + lz (A 2 W) + lz (A 3 W)
theorem fn_Sz : Fn fun v : Fin 1 → 𝔐.N => Sz (v 0) := by
  have h (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => lz (A i (v 0)) := fn_lz.app1 (fn_A i)
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)
theorem sz_nil : Sz (0 : 𝔐.N) = 8 := by
  obtain ⟨a, b, c, d⟩ := A_nil (𝔐 := 𝔐)
  rw [Sz, a, b, c, d, lz_at, lz_zero, sy_s0]; ring
theorem sz_ne (h : W ≠ 0) : Sz W ≤ Sz (tl W) + qs (mB V (hd W)) + 2 := by
  have l := fb_lt (hd W)
  have k := lz_ins (𝔐 := 𝔐) (mB V (hd W))
  unfold Sz
  rw [A_ne h (by omega : 0 < 4), A_ne h (by omega : 1 < 4), A_ne h (by omega : 2 < 4), A_ne h (by omega : 3 < 4)]
  rcases (by omega : fb (hd W) = 0 ∨ fb (hd W) = 1 ∨ fb (hd W) = 2 ∨ fb (hd W) = 3) with e | e | e | e <;> rw [e] <;> simp only [if_true, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one, if_false, Nat.reduceEqDiff]
  · exact (add_le_add_left (add_le_add_left (add_le_add_left (k _) _) _) _).trans (le_of_eq (by ring))
  · exact (add_le_add_left (add_le_add_left (add_le_add_right (k _) _) _) _).trans (le_of_eq (by ring))
  · exact (add_le_add_left (add_le_add_right (k _) _) _).trans (le_of_eq (by ring))
  · exact (add_le_add_right (k _) _).trans (le_of_eq (by ring))
theorem lz_ad (a s : 𝔐.N) : lz (Wob.ad V a s) ≤ lz s + qs (V (pd a)) + 2 := by
  unfold Wob.ad; split_ifs
  · rw [_root_.add_assoc]; exact le_self_add
  · exact lz_ins _ _
/-- The member of a box, by the values in its places. -/
theorem qs_mB (h : qs (V (pd (t1 b))) + 5 ≤ x) (k : (lb b = 1 → qs (Cup.v (t2 b)) + 5 ≤ x ∧ qs (Cup.nu (t3 b)) + 5 ≤ x) ∧ (lb b ≠ 1 → qs (V (pd (t2 b))) + 5 ≤ x ∧ qs (V (pd (t3 b))) + 5 ≤ x)) : qs (mB V b) + 2 ≤ 3 * x := by
  rw [mB, qs_gE, mS]
  split_ifs with l
  · have a := (lz_ad (t1 b) (Wob.ins (at' (Cup.v (t2 b))) (Wob.ins (at' (Cup.nu (t3 b))) 0))).trans (add_le_add_left (add_le_add_left ((lz_ins _ _).trans (add_le_add_left (add_le_add_left (lz_ins _ _) _) _)) _) _)
    rw [lz_zero] at a
    refine (add_le_add_left (add_le_add_left a 5) 2).trans (le_trans (le_wit 1 ?_) ((add_le_add (add_le_add h (k.1 l).1) (k.1 l).2).trans (le_of_eq (by ring))))
    ring
  · obtain ⟨k1, k2⟩ := k.2 l
    unfold Wob.mu
    have a := (lz_ad (t1 b) (Wob.ad V (t2 b) (Wob.ad V (t3 b) 0))).trans (add_le_add_left (add_le_add_left ((lz_ad _ _).trans (add_le_add_left (add_le_add_left (lz_ad _ _) _) _)) _) _)
    rw [lz_zero] at a
    refine (add_le_add_left (add_le_add_left a 5) 2).trans (le_trans (le_wit 1 ?_) ((add_le_add (add_le_add h k1) k2).trans (le_of_eq (by ring))))
    ring
/-- The set of the first free box k is counted in the height. -/
theorem kL_hw (W : 𝔐.N) (h : kL W ≠ 0) : hv (pd (kL W)) + 1 ≤ hw W := by
  refine strong1 (R := fun W => kL W ≠ 0 → hv (pd (kL W)) + 1 ≤ hw W) (.imp (Fn.eqF Cup.Box.fn_kL (.const _)).not (Fn.leF ((fn_hv.app1 (by tdd [Cup.Box.fn_kL.app1])).add (.const _)) fn_hw)) (fun W ih h => ?_) W h
  by_cases W0 : W = 0
  · rw [W0, kL_nil] at h; exact absurd rfl h
  have e : kL W = if lb (hd W) = 1 ∧ t1 (hd W) = 0 then t2 (hd W) + 1 else kL (tl W) := by rw [kL, kL_ex.choose_spec.2, if_neg W0]; rfl
  rw [e] at h ⊢
  split_ifs at h ⊢ with c
  · rw [pd_succ]; exact hw_lab W0 c.1
  · exact (ih _ (tl_lt W0) h).trans (le_self_add.trans (hw_tl W0))
theorem qs_qv (W : 𝔐.N) : qs (qv W) + 20 ≤ E2 (hw W + 6) := by
  have o : (44 : 𝔐.N) ≤ E2 (hw W + 6) := by
    refine le_trans (le_wit 20 ?_) (e2_le (le_add_self : (6 : 𝔐.N) ≤ hw W + 6))
    rw [show (6 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]; rw [E2, Fnf.pw_zero]; ring
  unfold qv
  by_cases k : kL W = 0
  · rw [if_pos k, sy_s0]; exact le_trans (le_wit 22 (by ring)) o
  have a := (qs_v (pd (kL W))).trans (e2_le (by have := add_le_add_left (kL_hw W k) 6; exact le_trans (le_of_eq (by ring)) this))
  rw [if_neg k]
  split_ifs
  · rw [qs_gE]
    refine (add_le_add_left (add_le_add_left (lz_ins _ _) _) _).trans (le_trans (le_of_eq ?_) a)
    rw [lz_at, lz_zero, sy_s0]; ring
  · rw [qs_ell]; exact le_trans (le_wit 6 (by ring)) o
  · rw [qs_gE, lz_at, lz_zero]; exact le_trans (le_wit 4 (by ring)) a
theorem qs_V_le (W : 𝔐.N) : qs (V W) ≤ Sz W + qs (qv W) + 11 := by
  rw [V_def, Sz]
  split_ifs
  · rw [qs_mv, qs_gE, qs_gE]; exact le_wit (lz (A 3 W) + qs (qv W)) (by ring)
  · rw [qs_mv, qs_gE, sy_s0]; exact le_wit (lz (A 2 W) + lz (A 3 W) + qs (qv W) + 2) (by ring)
  · rw [qs_mv, sy_s0]; exact le_wit (lz (A 1 W) + lz (A 2 W) + lz (A 3 W) + 6) (by ring)
/-- **The value of a name W has at most 2^(4 · hw W + 7) symbols.** -/
theorem qs_V (W : 𝔐.N) : qs (V W) + 5 ≤ E2 (4 * hw W + 7) := by
  suffices ∀ W : 𝔐.N, Sz W + 16 ≤ E2 (4 * hw W + 5) ∧ qs (V W) + 5 ≤ E2 (4 * hw W + 7) from (this W).2
  -- from the sums to the value
  have fin (W : 𝔐.N) (s : Sz W + 16 ≤ E2 (4 * hw W + 5)) : qs (V W) + 5 ≤ E2 (4 * hw W + 7) := by
    have q := (qs_qv W).trans (e2_le (le_wit (3 * hw W) (by ring) : hw W + 6 ≤ 4 * hw W + 6))
    have s := s.trans (e2_le (le_wit 1 (by ring) : 4 * hw W + 5 ≤ 4 * hw W + 6))
    refine ((add_le_add_left (qs_V_le W) 5).trans (le_wit 20 (by ring))).trans (two_e2 s q (le_of_eq (by ring)))
  refine fun W => strong1 (R := fun W => Sz W + 16 ≤ E2 (4 * hw W + 5) ∧ qs (V W) + 5 ≤ E2 (4 * hw W + 7)) (by rdd [fn_Sz.app1, fn_qs.app1, fn_V.app1, fn_hw.app1, fn_pw.app2]) (fun W ih => ?_) W
  by_cases W0 : W = 0
  · have : Sz W + 16 ≤ E2 (4 * hw W + 5) := by
      rw [W0, sz_nil, hw_zero, show (4 * 0 + 5 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]; rw [E2, Fnf.pw_zero]; exact le_wit 8 (by ring)
    exact ⟨this, fin W this⟩
  obtain ⟨n, e⟩ : ∃ n, hw W = n + 1 := ⟨_, hw_ne W0⟩
  have dn {p : 𝔐.N} (l : p + 1 ≤ hw W) : p ≤ n := le_of_add_le_add_right (l.trans e.le)
  have up {p : 𝔐.N} (i : p < W) (l : hw p + 1 ≤ hw W) : qs (V p) + 5 ≤ E2 (4 * n + 7) := (ih p i).2.trans (e2_le (add_le_add_left (mul_le _ _ _ _ le_rfl (dn l)) _))
  have lp {c : 𝔐.N} (l : c ≤ hd W) : pd c < W := (pd_le _).trans_lt (l.trans_lt (hd_lt W0))
  have b := qs_mB (b := hd W) (up (lp (Wob.t1_le _)) (hw_p1 W0)) ⟨fun l => ⟨((add_le_add_right (le_wit 27 (by ring) : (5 : 𝔐.N) ≤ 32) _).trans (qs_v _)).trans (e2_le (add_le_add_left ((dn (hw_lab W0 l)).trans (le_wit (3 * n) (by ring))) _)),
      ((add_le_add_left (qs_nu _) 5).trans (le_wit 73 (by ring))).trans ((num_e2 _).trans (e2_le (add_le_add_left ((dn (hw_num W0 l)).trans (le_wit (3 * n) (by ring))) _)))⟩,
    fun l => ⟨up (lp (Wob.t2_le _)) (hw_p2 W0 l), up (lp (Wob.t3_le _)) (hw_p3 W0 l)⟩⟩
  have t := (ih _ (tl_lt W0)).1.trans (e2_le (add_le_add_left (mul_le _ _ _ _ le_rfl (dn (hw_tl W0))) 5 : 4 * hw (tl W) + 5 ≤ 4 * n + 5))
  have : Sz W + 16 ≤ E2 (4 * hw W + 5) := by
    refine ((add_le_add_left (sz_ne W0) 16).trans (le_of_eq (by ring))).trans ((add_le_add t b).trans ?_)
    rw [e, show 4 * n + 7 = 4 * n + 5 + 1 + 1 by ring, show 4 * (n + 1) + 5 = 4 * n + 5 + 1 + 1 + 1 + 1 by ring]; simp only [e2_one]
    exact le_wit (3 * E2 (4 * n + 5)) (by ring)
  exact ⟨this, fin W this⟩
end

end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.qs_v
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.qs_V
