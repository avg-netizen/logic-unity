import LogicUnity.CrossRepo.RoadWeakBaseLadOrdGen
import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdF
import LogicUnity.CrossRepo.RoadWeakBaseKtUpCTop

/-!
# WEAK BASE, the order types of the ladder, part 3: M_ℓ, M_Γ, F, K and K⁺

On ℕ, with ≡ as equality; φ(a,b,c,x) is `FiniteArityVeblen.V (ω ^ ·) [a,b,c] x`:
* **`ml_type`**: M_ℓ (`Cml.Ml`) has the order type φ(1,1,φ(ω,0)+1,0). `r_ell`: ℓ has the value φ(ω,0).
* **`mg_type`**: M_Γ (`Ntg.Mg`) has the order type φ(1,1,Γ₀+1,0). `r_gam`: Γ has the value Γ₀.
* **`ft_type`**: F (`Fto.Ft`) has the order type φ(1,2,1,0).
* **`kk_type`**: K (`Kto.Kk`) has the order type φ(4,0,0,0).
* **`kp_type`**: K⁺ (`Ktp.Kp`) has the order type φ(4,0,0,3).
* `ml_rank`, …, `kp_rank`: the same without classes: a map of the system onto the ordinals below, that keeps and reflects the order.
The model is ℕ with all sets. Nothing is said about provability, and nothing about the order types of the well-partial-orders.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Lad
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal RCA0
open LogicUnity.CrossRepo.WeakBase.Std.Mt (K Q F Fn' Fp A A_eps A_pos A_mono)
open LogicUnity.CrossRepo.FiniteArityVeblen (V V_pad V_single)
open scoped Ordinal

set_option autoImplicit false

variable {u v s p q : Q} {w : Bool}

/-! ### Values of single expressions -/

theorem r_mv (n : Q) : r w (mv n p q s) = R (pc w n (r w p)).1 (pc w n (r w p)).2 (r w q) (sg w s) := by
  rw [r_ne w (mv_ne _ _ _ _), pr, hd_mv, t1_mv, t2_mv, t3_mv]
theorem pc_00 : pc w 0 0 = (0, 0) := by cases w <;> simp [pc]
theorem r_base : r w (mv 0 0 0 s) = 1 + sg w s :=
  (r_mv 0).trans (by rw [r_zero]; exact (congrArg (fun c : K × K => R c.1 c.2 0 (sg w s)) pc_00).trans (R_zero _))
theorem mv_0 : r false (mv 0 p q s) = R 0 (r false p) (r false q) (sg false s) :=
  (r_mv 0).trans (congrArg (fun c : K × K => R c.1 c.2 (r false q) (sg false s)) (pc_f0 false _ (by simp) rfl))
theorem sg_tm (x : Q) : sg w (tm (x + 1) 0 s) = ω ^ r w x + sg w s := by rw [sg_ne w (tm_ne _ _ _), ato_tm, pd_succ, tl_tm]
theorem r_one : r w (mv 0 0 0 0) = 1 := by rw [r_base, sg_zero, _root_.add_zero]
theorem A_two (a b : K) (x : K) : A 0 a b x = V F [a, b] x := congrFun (V_pad Fn' Fp 1 [a, b]) x
/-- **ℓ has the value φ(ω,0).** -/
theorem r_ell : r false Cml.ell = veblen ω 0 := by
  have o : r false (mv 0 0 0 (tm (mv 0 0 0 0 + 1) 0 0)) = ω := by rw [r_base, sg_tm, r_one, sg_zero, _root_.add_zero, opow_one, one_add_omega0]
  rw [Cml.ell, mv_0, o, r_zero, sg_zero, R_ne fun h => omega0_ne_zero h.2.2, jj_0, _root_.zero_add]
  exact (congrFun (V_pad Fn' Fp 2 [ω]) 0).trans (V_single ω 0)
theorem A_gam : A 0 1 0 0 = Γ₀ := by
  rw [A_two, ← Lop.tier_gam, ← PointerCover.Stack.Mixed.Normal.Calibration.tri_zero, PointerCover.Stack.Mixed.Normal.Calibration.ternary]; rfl
/-- **Γ has the value Γ₀.** -/
theorem r_gam : r false Ntg.gam = Γ₀ := by
  have n : ¬ ((0 : K) = 0 ∧ (1 : K) = 0 ∧ (0 : K) = 0) := fun h => one_ne_zero h.2.1
  have g : A 0 1 0 0 ≠ 1 := fun h => by have := one_lt_eps (A_eps n 0); rw [h] at this; exact lt_irrefl _ this
  rw [Ntg.gam, mv_0, r_one, r_zero, sg_zero, R_ne n, jj, if_neg fun h => g h.2, _root_.zero_add, A_gam]

/-! ### The narrow systems -/

theorem pr_0 (h : hd u = 0) : pr false u = (0, r false (t1 u)) := pc_f0 false _ (by simp) h
theorem pr_1 (h : hd u = 1) : pr false u = (1, 0) := by rw [pr, h]; exact (pc_f1 false (n := 1) _ (by simp) (by omega)).trans (by simp)
theorem pr_2 (h : hd u = 1 + 1) : pr false u = (1, 1) := by rw [pr, h]; exact (pc_f1 false (n := 2) _ (by simp) (by omega)).trans (by simp)
theorem pr_3 (h : hd u = 1 + 1 + 1) : pr false u = (1, 2) := by rw [pr, h]; exact (pc_f1 false (n := 3) _ (by simp) (by omega)).trans (by simp)
theorem mv_1 : r false (mv 1 0 q s) = R 1 0 (r false q) (sg false s) := by have := pr_1 (hd_mv 1 0 q s); rw [r_ne false (mv_ne _ _ _ _), this, t2_mv, t3_mv]
theorem mv_2 : r false (mv (1 + 1) 0 q s) = R 1 1 (r false q) (sg false s) := by have := pr_2 (hd_mv (1 + 1) 0 q s); rw [r_ne false (mv_ne _ _ _ _), this, t2_mv, t3_mv]
theorem mv_3 : r false (mv (1 + 1 + 1) 0 q s) = R 1 2 (r false q) (sg false s) := by have := pr_3 (hd_mv (1 + 1 + 1) 0 q s); rw [r_ne false (mv_ne _ _ _ _), this, t2_mv, t3_mv]
theorem no {x : K} (h : x < 0) : False := absurd h (not_lt.mpr zero_le)
/-- **Stage 2 with the second part up to e**: the bound is φ(1,1,λ+1,0), λ the value of e. -/
theorem cut_top (S : Sys false) {e : Q} (he : S.P e) (hF : ∀ u, S.F u ↔ hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ cE (t2 u) e ≠ .gt)) (hB : r false e < A 1 1 0 0) :
    Top S 1 1 (r false e + 1) 0 where
  ne h := by simp at h
  hB := by
    have := eps_add (A_eps (d := 1) (a := 1) (b := 0) (by simp) 0) hB (one_lt_eps (A_eps (by simp) 0)); simpa using this
  hX := A_pos _ _ _ _
  below u hu u0 := by
    rcases (hF u).mp (S.root hu u0) with h | ⟨h, -⟩ | ⟨h, -, g⟩
    · rw [pr_0 h]; exact ⟨⟨0, by simp⟩, .inl (.inl (by simp))⟩
    · rw [pr_1 h]; exact ⟨⟨1, by simp⟩, .inl (.inr ⟨by simp, .inl (by simp)⟩)⟩
    · rw [pr_2 h]; refine ⟨⟨1, by simp⟩, .inl (.inr ⟨by simp, .inr ⟨by simp, ?_⟩⟩)⟩
      rw [cE_r S (((S.p_iff _).mp hu).resolve_left u0).2.2.2.1 he] at g
      exact Order.lt_add_one_iff.mpr (not_lt.mp fun k => g ((cmp_eq_gt_iff _ _).mpr k))
  form d a b x f p q s hp ep hq eq hs es := by
    simp only [Nat.cast_one] at f
    rcases f with (f | ⟨rfl, f | ⟨rfl, f⟩⟩) | ⟨-, -, -, f⟩
    · obtain rfl := Order.lt_one_iff.mp f
      exact ⟨_, S.mk_mem (n := 0) ((hF _).mpr (.inl (hd_mv _ _ _ _))) hp hq hs, by rw [mv_0, ep, eq, es]⟩
    · obtain rfl := Order.lt_one_iff.mp f
      exact ⟨_, S.mk_mem (n := 1) (p := 0) ((hF _).mpr (.inr (.inl ⟨hd_mv _ _ _ _, t1_mv _ _ _ _⟩))) S.seed hq hs, by rw [mv_1, eq, es]⟩
    · refine ⟨_, S.mk_mem (n := 1 + 1) (p := 0) ((hF _).mpr (.inr (.inr ⟨hd_mv _ _ _ _, t1_mv _ _ _ _, ?_⟩))) S.seed hq hs, by rw [mv_2, eq, es]⟩
      rw [t2_mv, cE_r S hq he, eq]
      exact fun k => absurd ((cmp_eq_gt_iff _ _).mp k) (not_lt.mpr (Order.lt_add_one_iff.mp f))
    · exact (no f).elim
  zero s _ := (hF _).mpr (.inl (hd_mv _ _ _ _))

/-- M_ℓ. -/
def mlS : Sys false where
  P := Cml.Ml
  Qs := Cml.Mls
  F := Cml.Shl
  p_iff _ := Cml.ml_iff
  q_iff _ := Cml.mls_iff
  ok _ h := .inr (h.imp id fun h => h.elim (fun h => h.2) fun h => h.2.1)
/-- M_Γ. -/
def mgS : Sys false where
  P := Ntg.Mg
  Qs := Ntg.Mgs
  F := Ntg.Shg
  p_iff _ := Ntg.mg_iff
  q_iff _ := Ntg.mgs_iff
  ok _ h := .inr (h.imp id fun h => h.elim (fun h => h.2) fun h => h.2.1)
theorem gam_lt : Γ₀ < A 1 1 0 0 := by
  rw [← A_gam]
  have e : ω ^ A 1 1 0 0 = A 1 1 0 0 := A_eps (by simp) 0
  exact A_lt (.inl zero_lt_one) (zero_lt_one.trans (one_lt_eps e)) (one_lt_eps e) (zero_lt_one.trans (one_lt_eps e)) (zero_lt_one.trans (one_lt_eps e))
theorem ell_lt : veblen ω 0 < (Γ₀ : K) := by
  have g : ω ^ (Γ₀ : K) = Γ₀ := Lop.gam_fix
  have h : ω < (Γ₀ : K) := by
    have o := one_lt_eps g
    calc ω = ω ^ (1 : K) := (opow_one _).symm
      _ < ω ^ (Γ₀ : K) := (opow_lt_opow_iff_right one_lt_omega0).mpr o
      _ = Γ₀ := g
  rw [← Lop.tri_veblen]; exact Lop.tri_lt_gam h Lop.gam_pos
theorem mlT : Top mlS 1 1 (veblen ω 0 + 1) 0 := by
  rw [← r_ell]; exact cut_top mlS Cml.ml_ell (fun _ => Iff.rfl) (by rw [r_ell]; exact ell_lt.trans gam_lt)
theorem mgT : Top mgS 1 1 (Γ₀ + 1) 0 := by
  rw [← r_gam]; exact cut_top mgS Ntg.mg_gam (fun _ => Iff.rfl) (by rw [r_gam]; exact gam_lt)
/-- F. -/
def ftS : Sys false where
  P := Fto.Ft
  Qs := Fto.Fts
  F := Fto.Shf
  p_iff _ := Fto.ft_iff
  q_iff _ := Fto.fts_iff
  ok _ h := .inr (h.imp id fun h => h.elim (fun h => h.2) fun h => h.2.1)
theorem ftT : Top ftS 1 2 1 0 where
  ne h := by simp at h
  hB := one_lt_eps (A_eps (by simp) 0)
  hX := A_pos _ _ _ _
  below u hu u0 := by
    rcases ftS.root hu u0 with h | ⟨h | h, -⟩ | ⟨h, -, g⟩
    · rw [pr_0 h]; exact ⟨⟨0, by simp⟩, .inl (.inl (by simp))⟩
    · rw [pr_1 h]; exact ⟨⟨1, by simp⟩, .inl (.inr ⟨by simp, .inl (by simp)⟩)⟩
    · rw [pr_2 h]; exact ⟨⟨1, by simp⟩, .inl (.inr ⟨by simp, .inl (by simp)⟩)⟩
    · rw [pr_3 h, g, r_zero]; exact ⟨⟨1, by simp⟩, .inl (.inr ⟨by simp, .inr ⟨by simp, zero_lt_one⟩⟩)⟩
  form d a b x f p q s hp ep hq eq hs es := by
    simp only [Nat.cast_one, Nat.cast_ofNat] at f
    rcases f with (f | ⟨rfl, f | ⟨rfl, f⟩⟩) | ⟨-, -, -, f⟩
    · obtain rfl := Order.lt_one_iff.mp f
      exact ⟨_, ftS.mk_mem (n := 0) (.inl (hd_mv _ _ _ _)) hp hq hs, by rw [mv_0, ep, eq, es]⟩
    · have f : a = 0 ∨ a = 1 := by
        have : a ≤ 1 := Order.lt_add_one_iff.mp (f.trans_eq one_add_one_eq_two.symm)
        rcases this.eq_or_lt with h | h
        exacts [.inr h, .inl (Order.lt_one_iff.mp h)]
      rcases f with rfl | rfl
      · exact ⟨_, ftS.mk_mem (n := 1) (p := 0) (.inr (.inl ⟨.inl (hd_mv _ _ _ _), t1_mv _ _ _ _⟩)) ftS.seed hq hs, by rw [mv_1, eq, es]⟩
      · exact ⟨_, ftS.mk_mem (n := 1 + 1) (p := 0) (.inr (.inl ⟨.inr (hd_mv _ _ _ _), t1_mv _ _ _ _⟩)) ftS.seed hq hs, by rw [mv_2, eq, es]⟩
    · obtain rfl := Order.lt_one_iff.mp f
      exact ⟨_, ftS.mk_mem (n := 1 + 1 + 1) (p := 0) (q := 0) (.inr (.inr ⟨hd_mv _ _ _ _, t1_mv _ _ _ _, t2_mv _ _ _ _⟩)) ftS.seed ftS.seed hs, by rw [mv_3, r_zero, es]⟩
    · exact (no f).elim
  zero s _ := .inl (hd_mv _ _ _ _)

/-! ### The wide systems -/

theorem pr_w (u : Q) : pr true u = (((show ℕ from hd u : ℕ) : K), r true (t1 u)) := rfl
theorem mv_w (n : ℕ) : r true (mv (show Q from n) p q s) = R n (r true p) (r true q) (sg true s) := r_mv _
theorem st_4 (h : (show ℕ from hd u) < 4) : (pr true u).1 < ((4 : ℕ) : K) := Nat.cast_lt.mpr h
theorem nat_of {x : K} {k : ℕ} (h : x < k) : ∃ j : ℕ, j < k ∧ x = j := by
  obtain ⟨j, rfl⟩ := lt_omega0.mp (h.trans (natCast_lt_omega0 k)); exact ⟨j, by exact_mod_cast h, rfl⟩
theorem four_ne : ¬ (((4 : ℕ) : K) = 0 ∧ ((0 : ℕ) : K) = 0 ∧ (0 : K) = 0) := fun h => by simp at h
/-- K. -/
def kkS : Sys true where
  P := Kto.Kk
  Qs := Kto.Kks
  F := Kto.Shk
  p_iff _ := Kto.kk_iff
  q_iff _ := Kto.kks_iff
  ok _ _ := .inl rfl
theorem kkT : Top kkS 4 0 0 0 where
  ne := four_ne
  hB := A_pos _ _ _ _
  hX := A_pos _ _ _ _
  below u hu u0 := ⟨⟨_, rfl⟩, .inl (.inl (st_4 (kkS.root hu u0)))⟩
  form d a b x f p q s hp ep hq eq hs es := by
    rcases f with (f | ⟨-, f | ⟨-, f⟩⟩) | ⟨-, -, -, f⟩
    · obtain ⟨k, l, rfl⟩ := nat_of f
      exact ⟨_, kkS.mk_mem (n := (show Q from k)) (by change hd _ < _; rw [hd_mv]; exact l) hp hq hs, by rw [mv_w, ep, eq, es]⟩
    · exact absurd f (by simp)
    · exact (no f).elim
    · exact (no f).elim
  zero s _ := by change hd _ < _; rw [hd_mv]; exact lt_sig4.1
/-- K⁺. -/
def kpS : Sys true where
  P := Ktp.Kp
  Qs := Ktp.Kps
  F u := Kto.Shk u ∨ Ktp.Wm u
  p_iff u := by
    refine ⟨fun h => ?_, ?_⟩
    · by_cases u0 : u = 0
      · exact .inl u0
      obtain ⟨e, a⟩ := Ktp.kp_parts h u0
      rcases (Ktp.kp_iff.mp h).resolve_left u0 with k | k
      · exact .inr ⟨e, .inr k, a⟩
      · exact .inr ⟨e, .inl k.2.1, a⟩
    · rintro (h | ⟨e, h | h, a⟩)
      · exact Ktp.kp_iff.mpr (.inl h)
      · exact Ktp.kp_iff.mpr (.inr (.inr ⟨e, h, a⟩))
      · exact Ktp.kp_wm h
  q_iff _ := Ktp.kps_iff
  ok _ _ := .inl rfl
theorem sg_1 : sg true (tm (0 + 1) 0 0) = 1 := by rw [sg_tm, r_zero, sg_zero, opow_zero, _root_.add_zero]
theorem sg_2 : sg true (tm (0 + 1) 0 (tm (0 + 1) 0 0)) = 2 := by rw [sg_tm, sg_1, r_zero, opow_zero, one_add_one_eq_two]
theorem w_mem {s : Q} (h : Ktp.Wm u) (e : u = mv sig4 0 0 s) {x : K} (es : sg true s = x) : ∃ u, kpS.P u ∧ r true u = R ((4 : ℕ) : K) 0 0 x :=
  ⟨u, Ktp.kp_wm h, by rw [e]; refine (mv_w 4).trans ?_; rw [r_zero, es]⟩
theorem kpT : Top kpS 4 0 0 3 where
  ne := four_ne
  hB := A_pos _ _ _ _
  hX := by exact_mod_cast nat_lt (A_eps four_ne 0) 3
  below u hu u0 := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    have three (i : ℕ) (h : i < 3) : (i : K) < 3 := by exact_mod_cast h
    have key {s : Q} (e : u = mv sig4 0 0 s) (h : sg true s < 3) :
        (pr true u).1 = ((4 : ℕ) : K) ∧ (pr true u).2 = ((0 : ℕ) : K) ∧ r true (t2 u) = 0 ∧ jj (pr true u).1 (pr true u).2 (r true (t2 u)) + sg true (t3 u) < 3 := by
      rw [pr_w, e, hd_mv, t1_mv, t2_mv, t3_mv, r_zero, jj_0, _root_.zero_add]; exact ⟨rfl, by simp, rfl, h⟩
    rcases kpS.root hu u0 with h | h | h | h
    · exact .inl (.inl (st_4 h))
    · exact .inr (key h (by rw [sg_zero]; exact_mod_cast three 0 (by omega)))
    · exact .inr (key h (by rw [sg_1]; exact_mod_cast three 1 (by omega)))
    · exact .inr (key h (by rw [sg_2]; exact_mod_cast three 2 (by omega)))
  form d a b x f p q s hp ep hq eq hs es := by
    rcases f with (f | ⟨-, f | ⟨-, f⟩⟩) | ⟨rfl, rfl, rfl, f⟩
    · obtain ⟨k, l, rfl⟩ := nat_of f
      exact ⟨_, kpS.mk_mem (n := (show Q from k)) (.inl (by change hd _ < _; rw [hd_mv]; exact l)) hp hq hs, by rw [mv_w, ep, eq, es]⟩
    · exact absurd f (by simp)
    · exact (no f).elim
    · obtain ⟨k, l, rfl⟩ := nat_of (k := 3) (by exact_mod_cast f)
      rw [Nat.cast_zero]
      match k, l with
      | 0, _ => exact w_mem (u := Ktp.w0) (.inl rfl) rfl (by rw [sg_zero, Nat.cast_zero])
      | 1, _ => exact w_mem (u := Ktp.w1) (.inr (.inl rfl)) rfl (by rw [sg_1, Nat.cast_one])
      | 2, _ => exact w_mem (u := Ktp.w2) (.inr (.inr rfl)) rfl (by rw [sg_2, Nat.cast_ofNat])
  zero s _ := .inl (by change hd _ < _; rw [hd_mv]; exact lt_sig4.1)

/-! ### The order types -/

/-- φ(a,b,c,x). -/
noncomputable abbrev phi (a b c x : K) : K := V (fun x : K => ω ^ x) [a, b, c] x

/-- **M_ℓ has the order type φ(1,1,φ(ω,0)+1,0).** -/
theorem ml_type : type (lt mlS) = phi 1 1 (veblen ω 0 + 1) 0 := by simpa using mlT.type_eq
/-- **M_Γ has the order type φ(1,1,Γ₀+1,0).** -/
theorem mg_type : type (lt mgS) = phi 1 1 (Γ₀ + 1) 0 := by simpa using mgT.type_eq
/-- **F has the order type φ(1,2,1,0).** -/
theorem ft_type : type (lt ftS) = phi 1 2 1 0 := by simpa using ftT.type_eq
/-- **K has the order type φ(4,0,0,0).** -/
theorem kk_type : type (lt kkS) = phi 4 0 0 0 := by simpa using kkT.type_eq
/-- **K⁺ has the order type φ(4,0,0,3).** -/
theorem kp_type : type (lt kpS) = phi 4 0 0 3 := by simpa using kpT.type_eq

/-- f is a map of the class P onto the ordinals below o that keeps and reflects the order of the comparator, and with it ≡. -/
def Onto (P : Q → Prop) (o : K) (f : Q → K) : Prop := (∀ u v, P u → P v → (cE u v = .lt ↔ f u < f v)) ∧ (∀ u v, P u → P v → (cE u v = .eq ↔ f u = f v)) ∧ ∀ a, a < o ↔ ∃ u, P u ∧ f u = a
theorem ml_rank : ∃ f, Onto Cml.Ml (phi 1 1 (veblen ω 0 + 1) 0) f := by have h := mlT.rank; simp only [Nat.cast_one] at h; exact h
theorem mg_rank : ∃ f, Onto Ntg.Mg (phi 1 1 (Γ₀ + 1) 0) f := by have h := mgT.rank; simp only [Nat.cast_one] at h; exact h
theorem ft_rank : ∃ f, Onto Fto.Ft (phi 1 2 1 0) f := by have h := ftT.rank; simp only [Nat.cast_one, Nat.cast_ofNat] at h; exact h
theorem kk_rank : ∃ f, Onto Kto.Kk (phi 4 0 0 0) f := by have h := kkT.rank; simp only [Nat.cast_zero, Nat.cast_ofNat] at h; exact h
theorem kp_rank : ∃ f, Onto Ktp.Kp (phi 4 0 0 3) f := by have h := kpT.rank; simp only [Nat.cast_zero, Nat.cast_ofNat] at h; exact h
end LogicUnity.CrossRepo.WeakBase.Std.Lad
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lad.ml_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lad.mg_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lad.ft_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lad.kk_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lad.kp_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.Lad.kp_rank
