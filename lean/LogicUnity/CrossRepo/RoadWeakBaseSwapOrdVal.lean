import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdName

/-!
# WEAK BASE, the well-order that belongs to Kruskal's theorem for c, g, h, f, part 3: the values of the names, in the system M

In every model of RCA₀. The proofs follow `RoadWeakBaseWoBackVal`, step by step; new are the values, the condition `Iv` on the names, and what depends on them (`bd_A`, `V_down`, `nm_top4`, `mo_V`).
* `mE b`: the value of a box; `A i W`: the sum of the values of the boxes of W with i free places, for i = 0 with the atom 0 added. **`V W`**: ⟨0; G(A₂), G(A₁); A₀⟩ if A₃ is empty; ⟨1; 0, G(A₁); A₀⟩ if A₃ is not empty and A₂ is; ⟨2; 0, 0; A₀⟩ if neither is.
* `Nm W`: for W and each name in it: with a box with three free places there is only this one, and with one with two free places besides, that is only h[free, free], and none with one.
* **`V_quo4`**: for such names W and t ≠ c in S(W): V(W/t) < V(W), and W/t is such a name. `nm_top4`: the quotients of `top4` are such names.
* `mo_V`: the values are in M.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Fo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b d p q r s t u v w x y z j R W : 𝔐.N}
open RCA0 Ktc Kcn Ksw Swo
open Uni (Fou fo_iff sig_noK)

set_option autoImplicit false

/-! ### The sums and the value -/

open Classical in
/-- The value from the table. -/
noncomputable def Vt (c : 𝔐.N) : 𝔐.N := if pr 3 c = 0 then mv 0 (gE (pr 2 c)) (gE (pr 1 c)) (pr 0 c) else if pr 2 c = 0 then mv 1 0 (gE (pr 1 c)) (pr 0 c) else mv (1 + 1) 0 0 (pr 0 c)
theorem fn_Vt : Fn fun v : Fin 1 → 𝔐.N => Vt (v 0) := by unfold Vt gE; rdd [Fn.mv, (fn_pr _).app1]
open Classical in
theorem tb_ex : ∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ W, T W = if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 0) (pair (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 1) (pair (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 2) (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 3))) := by
  obtain ⟨T, hT, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 0) (pair (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 1) (pair (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 2) (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 3))))
    (by simp only [upd, mu, ad, at', gE]; tdd [Fn.mv, sig_fr', fn_ins.app2, (fn_pr _).app1, fn_Vt.app1])
  refine ⟨T, hT, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  split_ifs with W0
  · rfl
  have c {a b : 𝔐.N} (l : a ≤ hd W) : ad (fun p => Vt (ent s p)) a b = ad (fun p => Vt (T p)) a b := by
    unfold ad; split_ifs with a0
    · rfl
    · beta_reduce; rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  have m : mu (fun p => Vt (ent s p)) (hd W) = mu (fun p => Vt (T p)) (hd W) := by rw [mu, c (t1_le _), c (t2_le _), c (t3_le _), mu]
  simp only [upd, m, val _ (tl_lt W0)]
noncomputable def tb (W : 𝔐.N) : 𝔐.N := tb_ex.choose W
theorem fn_tb : Fn fun v : Fin 1 → 𝔐.N => tb (v 0) := tb_ex.choose_spec.1
/-- **The sum of the values of the boxes with i free places.** -/
noncomputable def A (i : ℕ) (W : 𝔐.N) : 𝔐.N := pr i (tb W)
theorem fn_A (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => A i (v 0) := (fn_pr i).app1 fn_tb
/-- **The value of a name.** -/
noncomputable def V (W : 𝔐.N) : 𝔐.N := Vt (tb W)
theorem fn_V : Fn fun v : Fin 1 → 𝔐.N => V (v 0) := fn_Vt.app1 fn_tb
/-- The value of a box. -/
noncomputable def mE (b : 𝔐.N) : 𝔐.N := gE (mu V b)
open Classical in
theorem V_def (W : 𝔐.N) : V W = if A 3 W = 0 then mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) else if A 2 W = 0 then mv 1 0 (gE (A 1 W)) (A 0 W) else mv (1 + 1) 0 0 (A 0 W) := rfl
theorem VF0 (h : A 3 W = 0) : V W = mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) := by rw [V_def, if_pos h]
theorem VF1 (h : A 3 W ≠ 0) (k : A 2 W = 0) : V W = mv 1 0 (gE (A 1 W)) (A 0 W) := by rw [V_def, if_neg h, if_pos k]
theorem VF2 (h : A 3 W ≠ 0) (k : A 2 W ≠ 0) : V W = mv (1 + 1) 0 0 (A 0 W) := by rw [V_def, if_neg h, if_neg k]
theorem A_nil : A 0 (0 : 𝔐.N) = cons (at' 0) 0 ∧ A 1 (0 : 𝔐.N) = 0 ∧ A 2 (0 : 𝔐.N) = 0 ∧ A 3 (0 : 𝔐.N) = 0 := by
  have : tb (0 : 𝔐.N) = _ := tb_ex.choose_spec.2 0
  rw [if_pos rfl] at this
  simp [A, this, pr]
open Classical in
theorem A_ne (h : W ≠ 0) {i : ℕ} (l : i < 4) : A i W = if fr (hd W) = i then ins (at' (mE (hd W))) (A i (tl W)) else A i (tl W) := by
  have e : tb W = _ := tb_ex.choose_spec.2 W
  rw [if_neg h] at e
  have : A i W = upd V (hd W) (tb (tl W)) i := by
    rw [A, e]; rcases i with _ | _ | _ | _ | i <;> first | omega | (simp only [pr, fst_pair, snd_pair]; rfl)
  rw [this]; rfl
open Classical in
theorem A_cons {i : ℕ} (l : i < 4) : A i (cons b r) = if fr b = i then ins (at' (mE b)) (A i r) else A i r := by rw [A_ne (cons_ne _ _) l, hd_cons, tl_cons]
theorem A0_ne (W : 𝔐.N) : A 0 W ≠ 0 := by
  refine strong1 (R := fun W => A 0 W ≠ 0) (by simp only [ne_eq]; rdd [(fn_A 0).app1]) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h, A_nil.1]; exact cons_ne _ _
  · rw [A_ne h (by omega)]; split_ifs
    · exact ins_ne _ _
    · exact ih _ (tl_lt h)

/-! ### Atoms below the value -/

theorem V_ne (W : 𝔐.N) : V W ≠ 0 := by rw [V_def]; split_ifs <;> exact mv_ne _ _ _ _
theorem V_pos (h : A 3 W ≠ 0) : 0 < hd (V W) := by
  by_cases k : A 2 W = 0
  · rw [VF1 h k, hd_mv]; exact Ktc.zero_lt_one'
  · rw [VF2 h k, hd_mv]; exact _root_.zero_le.trans_lt (lt_succ_self _)
theorem V_shape (W : 𝔐.N) : 0 < hd (V W) ∨ hd (V W) = 0 ∧ t1 (V W) ≠ 0 := by
  by_cases h : A 3 W = 0
  · right; rw [VF0 h, hd_mv, t1_mv]; exact ⟨rfl, gE_ne _⟩
  · exact .inl (V_pos h)
theorem V_t3 (W : 𝔐.N) : t3 (V W) = A 0 W := by rw [V_def]; split_ifs <;> exact t3_mv _ _ _ _
theorem bd_V (s W : 𝔐.N) : Bd s (V W) ↔ cE (gE s) (V W) = .lt := by rw [gE_bd (V_ne W) (V_shape W), Bd]
/-- A₀ is never ≡ to a single atom, but 0. -/
theorem A0_one (h : u ≠ 0) (W : 𝔐.N) : cC (A 0 W) (cons (at' u) 0) ≠ .eq := by
  refine strong1 (R := fun W => cC (A 0 W) (cons (at' u) 0) ≠ .eq) ((ofn_cC.app2 (fn_A 0) (.const _)).sig .eq).not (fun W ih => ?_) W
  by_cases k : W = 0
  · rw [k, A_nil.1, cC_cons, cT_at, cE_seed h]; simp
  · rw [A_ne k (by omega)]; split_ifs
    · exact ins_ne_one (A0_ne _) _ _
    · exact ih _ (tl_lt k)

/-- The value of the empty name is below each expression of a stage above 0. -/
theorem V0_lt (h : u ≠ 0) (k : 0 < hd u) : cE (V 0) u = .lt := by
  have e : V (0 : 𝔐.N) = mv 0 (gE 0) (gE 0) (cons (at' 0) 0) := by obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐); rw [VF0 a3, a0, a1, a2]
  have g : cE (gE 0) u = .lt := by rw [gE_bd h (.inl k)]; exact cC_zero (cons_ne _ _)
  rw [cE_ne (V_ne 0) h, e, hd_mv, if_pos k]
  simp only [s1, S1, S2]
  rw [t1_mv, t2_mv, g, sel_lt, sel_lt]
  have := s3_bd (mv 0 (gE 0) (gE 0) (cons (at' 0) 0)) u
  rw [s3, t3_mv] at this
  rw [this, cC_cons, cT_at, cE_seed h, sel_lt]
/-- The value of h[free, free]. -/
theorem mu_bh : mu V (bh : 𝔐.N) = cons (at' (V 0)) 0 := by
  have : pd (1 : 𝔐.N) = 0 := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]
  simp only [mu, bh, t1_node, t2_node, t3_node, ad, if_true, if_neg one_ne, this, ins_nil]

/-- With a box with three free places there is only this one; and with one with two free places besides, it is only one, with the value of h[free, free], and there is none with one free place. -/
def Iv (W : 𝔐.N) : Prop := A 3 W ≠ 0 → A 3 W = cons (at' (gE 0)) 0 ∧ (A 2 W ≠ 0 → A 1 W = 0 ∧ A 2 W = cons (at' (mE bh)) 0)
theorem sig_iv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Iv (v 0) := by unfold Iv; simp only [ne_eq]; rdd [(fn_A _).app1]
/-- **The atoms of the sums of W are below V(W).** -/
theorem bd_A (h : Iv W) {k : ℕ} (l : k < 3) : Bd (A k W) (V W) := by
  obtain ⟨p1, p2, p3, p4⟩ := parts (V_ne W)
  rw [V_t3] at p3 p4
  have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  -- the second part, when it is G(A₁)
  have two (e : t2 (V W) = gE (A 1 W)) : Bd (A 1 W) (V W) := by
    rw [e] at p2 p3
    refine (bd_V _ _).mpr ?_
    have := fun e => A0_ne W (p3 e)
    revert p2 this; cases cE (gE (A 1 W)) (V W) <;> simp
  rcases h0 with rfl | rfl | rfl
  · have b := A0_one (V_ne W) W
    change cC (A 0 W) (cons (at' (V W)) 0) ≠ .gt at p4
    revert p4 b; unfold Bd; cases cC (A 0 W) (cons (at' (V W)) 0) <;> simp
  · by_cases a3 : A 3 W = 0
    · exact two (by rw [VF0 a3, t2_mv])
    by_cases a2 : A 2 W = 0
    · exact two (by rw [VF1 a3 a2, t2_mv])
    · rw [((h a3).2 a2).1]; exact bd_nil _
  · by_cases a3 : A 3 W = 0
    · refine (bd_V _ _).mpr ?_
      rwa [show t1 (V W) = gE (A 2 W) by rw [VF0 a3, t1_mv]] at p1
    by_cases a2 : A 2 W = 0
    · rw [a2]; exact bd_nil _
    · rw [((h a3).2 a2).2, ← ins_nil, bd_ins, cT_lt, mE, ← bd_V, mu_bh, ← ins_nil, bd_ins, cT_lt]
      exact ⟨⟨V0_lt (V_ne W) (V_pos a3), bd_nil _⟩, bd_nil _⟩

/-! ### Names -/

open Classical in
theorem he_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ W, P W ↔ W = 0 ∨
    ((t1 (hd W) ≠ 0 → P (pd (t1 (hd W))) ∧ Iv (pd (t1 (hd W)))) ∧ (t2 (hd W) ≠ 0 → P (pd (t2 (hd W))) ∧ Iv (pd (t2 (hd W)))) ∧ (t3 (hd W) ≠ 0 → P (pd (t3 (hd W))) ∧ Iv (pd (t3 (hd W))))) ∧ P (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨
    ((¬ t1 (hd W) = 0 → ent s (pd (t1 (hd W))) = 1 ∧ Iv (pd (t1 (hd W)))) ∧ (¬ t2 (hd W) = 0 → ent s (pd (t2 (hd W))) = 1 ∧ Iv (pd (t2 (hd W)))) ∧ (¬ t3 (hd W) = 0 → ent s (pd (t3 (hd W))) = 1 ∧ Iv (pd (t3 (hd W))))) ∧
      ent s (tl W) = 1 then 1 else 0) (by tdd [sig_iv.ap1])
  refine ⟨fun W => F W = 1, by rdd [hF.app1], fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  beta_reduce
  by_cases W0 : W = 0
  · rw [h, if_pos (.inl W0)]; exact iff_of_true rfl (.inl W0)
  have c {a : 𝔐.N} (l : a ≤ hd W) : (a ≠ 0 → F (pd a) = 1 ∧ Iv (pd a)) ↔ (¬ a = 0 → ent s (pd a) = 1 ∧ Iv (pd a)) :=
    forall_congr' fun a0 => by rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  rw [h, c (t1_le _), c (t2_le _), c (t3_le _), ← val _ (tl_lt W0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- The names in the places of W satisfy `Nm`. -/
def He (W : 𝔐.N) : Prop := he_ex.choose W
theorem sig_he : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => He (v 0) := he_ex.choose_spec.1
/-- **The names that occur**: hereditarily with `Iv`. -/
def Nm (W : 𝔐.N) : Prop := He W ∧ Iv W
theorem sig_nm : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nm (v 0) := sig_he.and sig_iv
/-- A place is free or holds such a name. -/
def Pn (a : 𝔐.N) : Prop := a ≠ 0 → Nm (pd a)
def Hb (b : 𝔐.N) : Prop := Pn (t1 b) ∧ Pn (t2 b) ∧ Pn (t3 b)
theorem he_nil : He (0 : 𝔐.N) := (he_ex.choose_spec.2 0).mpr (.inl rfl)
theorem he_ne (h : W ≠ 0) : He W ↔ Hb (hd W) ∧ He (tl W) := (he_ex.choose_spec.2 W).trans (or_iff_right h)
theorem he_cons : He (cons b r) ↔ Hb b ∧ He r := by rw [he_ne (cons_ne _ _), hd_cons, tl_cons]
theorem nm_nil : Nm (0 : 𝔐.N) := ⟨he_nil, fun h => absurd A_nil.2.2.2 h⟩
theorem pn_zero : Pn (0 : 𝔐.N) := fun h => absurd rfl h
theorem pn_succ : Pn (p + 1) ↔ Nm p := by rw [Pn, pd_succ]; exact ⟨fun h => h (succ_ne_zero _), fun h _ => h⟩
theorem nm_pl (h : Nm W) (k : Pn a) : Nm (pl W a) := by
  by_cases a0 : a = 0
  · rwa [a0, pl_zero]
  · rw [pl_ne a0]; exact k a0

/-! ### New boxes -/

theorem ad_zero (s : 𝔐.N) : ad V 0 s = s := if_pos rfl
theorem ad_ne (h : a ≠ 0) (s : 𝔐.N) : ad V a s = ins (at' (V (pd a))) s := if_neg h
theorem ad_cmp (a s t : 𝔐.N) : cC (ad V a s) (ad V a t) = cC s t := by unfold ad; split_ifs; exacts [rfl, ins_cmp _ _ _]
theorem ad_bd : Bd (ad V a s) u ↔ (a ≠ 0 → cE (V (pd a)) u = .lt) ∧ Bd s u := by
  by_cases a0 : a = 0
  · rw [a0, ad_zero]; simp
  · rw [ad_ne a0, bd_ins, cT_lt]; simp [a0]
theorem ad_lt (h : a ≠ 0) (k : cE (V p) (V (pd a)) = .lt) (s : 𝔐.N) : cC (ad V (p + 1) s) (ad V a s) = .lt := by
  rw [ad_ne h, ad_ne (succ_ne_zero _), pd_succ]; exact ins_lt (cT_lt.mpr k) s
/-- What the new boxes b′ for the old box b satisfy, with a bound u. -/
def New (u b b' : 𝔐.N) : Prop := (fr b' = fr b ∧ cE (mE b') (mE b) = .lt ∨ fr b' < fr b) ∧ Bd (mu V b') u ∧ Hb b'
/-- The hypothesis for the part t of the term, at the places a of names with `Nm`. -/
def Low (W t : 𝔐.N) : Prop := t ≠ cc → ∀ a, Pn a → Q t (pl W a) ≠ 0 → cE (V (qq t (pl W a))) (V (pl W a)) = .lt ∧ Nm (qq t (pl W a))

section
variable (hb : Hb b) (bd : Bd (mu V b) (V W))
include hb bd
theorem new1 (t0 : t1 t ≠ 0) (h : Low W (t1 t)) (m : Q (t1 t) (pl W (t1 b)) ≠ 0) (v : Q (t1 t) (pl W (t1 b)) ≠ 1) : New (V W) b (u1 Q t W b) := by
  have tc := (Q_one t0).not.mp v
  obtain ⟨l, n⟩ := h tc _ hb.1 m
  have e : u1 Q t W b = node (lb b) (qq (t1 t) (pl W (t1 b)) + 1) (t2 b) (t3 b) := by rw [u1, pd_Q t0 tc m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨?_, ?_, ?_⟩
  · by_cases a0 : t1 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mE, cE_gE, mu, t1_node, t2_node, t3_node]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨fun _ => ?_, bd'.2⟩
    by_cases a0 : t1 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_succ.mpr n, hb.2⟩
theorem new2 (t0 : t2 t ≠ 0) (h : Low W (t2 t)) (m : Q (t2 t) (pl W (t2 b)) ≠ 0) (v : Q (t2 t) (pl W (t2 b)) ≠ 1) : New (V W) b (u2 Q t W b) := by
  have tc := (Q_one t0).not.mp v
  obtain ⟨l, n⟩ := h tc _ hb.2.1 m
  have e : u2 Q t W b = node (lb b) (t1 b) (qq (t2 t) (pl W (t2 b)) + 1) (t3 b) := by rw [u2, pd_Q t0 tc m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨?_, ?_, ?_⟩
  · by_cases a0 : t2 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mE, cE_gE, mu, t1_node, t2_node, t3_node, ad_cmp]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨bd'.1, fun _ => ?_, bd'.2.2⟩
    by_cases a0 : t2 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.2.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨hb.1, pn_succ.mpr n, hb.2.2⟩
theorem new3 (t0 : t3 t ≠ 0) (h : Low W (t3 t)) (m : Q (t3 t) (pl W (t3 b)) ≠ 0) (v : Q (t3 t) (pl W (t3 b)) ≠ 1) : New (V W) b (u3 Q t W b) := by
  have tc := (Q_one t0).not.mp v
  obtain ⟨l, n⟩ := h tc _ hb.2.2 m
  have e : u3 Q t W b = node (lb b) (t1 b) (t2 b) (qq (t3 t) (pl W (t3 b)) + 1) := by rw [u3, pd_Q t0 tc m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨?_, ?_, ?_⟩
  · by_cases a0 : t3 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mE, cE_gE, mu, t1_node, t2_node, t3_node, ad_cmp]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨bd'.1, bd'.2.1, fun _ => ?_, bd_nil _⟩
    by_cases a0 : t3 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.2.2.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨hb.1, hb.2.1, pn_succ.mpr n⟩
end

/-- The sums of a list with new boxes in front. -/
theorem A_put (v b' r : 𝔐.N) {k : ℕ} (l : k < 4) : ∃ L, A k (put v b' r) = insL L (A k r) ∧ ∀ x ∈ L, v ≠ 1 ∧ fr b' = k ∧ x = at' (mE b') := by
  unfold put; split_ifs with h
  · exact ⟨[], rfl, by simp⟩
  · rw [A_cons l]; split_ifs with f
    · exact ⟨[at' (mE b')], rfl, by simp [h, f]⟩
    · exact ⟨[], rfl, by simp⟩
theorem he_put (h : v ≠ 1 → Hb b) (k : He r) : He (put v b r) := by
  unfold put; split_ifs with g
  · exact k
  · exact he_cons.mpr ⟨h g, k⟩
/-- **The sums after a box is replaced.** -/
theorem A_nx (n1 : Q (t1 t) (pl W (t1 b)) ≠ 1 → New u b (u1 Q t W b)) (n2 : Q (t2 t) (pl W (t2 b)) ≠ 1 → New u b (u2 Q t W b)) (n3 : Q (t3 t) (pl W (t3 b)) ≠ 1 → New u b (u3 Q t W b))
    (r : 𝔐.N) {k : ℕ} (l : k < 4) : ∃ L, A k (nx Q t W b r) = insL L (A k r) ∧ ∀ x ∈ L, ∃ b', New u b b' ∧ fr b' = k ∧ x = at' (mE b') := by
  obtain ⟨L3, e3, h3⟩ := A_put (Q (t3 t) (pl W (t3 b))) (u3 Q t W b) r l
  obtain ⟨L2, e2, h2⟩ := A_put (Q (t2 t) (pl W (t2 b))) (u2 Q t W b) (put (Q (t3 t) (pl W (t3 b))) (u3 Q t W b) r) l
  obtain ⟨L1, e1, h1⟩ := A_put (Q (t1 t) (pl W (t1 b))) (u1 Q t W b) (put (Q (t2 t) (pl W (t2 b))) (u2 Q t W b) (put (Q (t3 t) (pl W (t3 b))) (u3 Q t W b) r)) l
  refine ⟨L1 ++ (L2 ++ L3), by rw [nx, e1, e2, e3]; simp [insL], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, b, c⟩ := h1 x hx; exact ⟨_, n1 a, b, c⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, b, c⟩ := h2 x hx; exact ⟨_, n2 a, b, c⟩
  · obtain ⟨a, b, c⟩ := h3 x hx; exact ⟨_, n3 a, b, c⟩

/-! ### Lemma B -/

/-- What changes from R to R′, with a bound u: for one l the sum A_l gets smaller, those above stay, and those below keep their atoms below u. -/
def Dn (u R R' : 𝔐.N) : Prop := ∃ l, l < 4 ∧ (∀ k, k < 4 → l < k → A k R' = A k R) ∧ cC (A l R') (A l R) = .lt ∧ (∀ k, k < 4 → k < l → Bd (A k R') u) ∧ He R'
theorem sig_dn {n : ℕ} {f g h : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) (hh : Fn h) : Sig0 𝔐 fun v => Dn (f v) (g v) (h v) := by
  unfold Dn
  refine sig_exO (P := fun l v => (∀ k, k < 4 → l < k → A k (h v) = A k (g v)) ∧ cC (A l (h v)) (A l (g v)) = .lt ∧ (∀ k, k < 4 → k < l → Bd (A k (h v)) (f v)) ∧ He (h v)) (fun l => ?_) 4
  refine .and (sig_allO (fun k => (sig_out _).imp (((fn_A k).app1 hh).eqF ((fn_A k).app1 hg))) 4) (.and ((ofn_cC.app2 ((fn_A l).app1 hh) ((fn_A l).app1 hg)).sig .lt) (.and (sig_allO (fun k => (sig_out _).imp (sig_bd.ap2 ((fn_A k).app1 hh) hf)) 4) (sig_he.ap1 hh)))

theorem down4 {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (t0 : t1 t ≠ 0 ∧ t2 t ≠ 0 ∧ t3 t ≠ 0) (L1 : Low W (t1 t)) (L2 : Low W (t2 t)) (L3 : Low W (t3 t))
    (l : R ≤ W) (h : F R ≠ 0) (he : He R) (bd : ∀ k, k < 3 → Bd (A k R) (V W)) : Dn (V W) R (pd (F R)) := by
  revert l h he bd
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → He R → (∀ k, k < 3 → Bd (A k R) (V W)) → Dn (V W) R (pd (F R)))
    (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (.imp sig_he (.imp (sig_allO (fun k => sig_bd.ap2 (fn_A k) (.const _)) 3) (sig_dn (.const _) (.var 0) (Fn.pd T.fn)))))) (fun R ih l h he bd => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  obtain ⟨hb, he'⟩ := (he_ne R0).mp he
  have bd' (k : ℕ) (l : k < 3) : Bd (A k (tl R)) (V W) := by
    have := bd k l
    rw [A_ne R0 (by omega)] at this
    split_ifs at this
    · exact (bd_ins.mp this).2
    · exact this
  by_cases g : ht Q t W (hd R)
  · have g' := g
    obtain ⟨g0, g1, g2, g3⟩ := g'
    -- the atoms of the box are below V(W)
    have bm : Bd (mu V (hd R)) (V W) := by
      by_cases f3 : fr (hd R) = 3
      · have : t1 (hd R) = 0 ∧ t2 (hd R) = 0 ∧ t3 (hd R) = 0 := by
          unfold fr at f3; split_ifs at f3 with a b c <;> first | exact ⟨a, b, c⟩ | omega
        rw [mu, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]; exact bd_nil _
      · have f := fr_le (hd R)
        have := bd (fr (hd R)) (by omega)
        rw [A_ne R0 f, if_pos rfl] at this
        exact (bd_V _ _).mpr (cT_lt.mp (bd_ins.mp this).1)
    have n1 := new1 (t := t) hb bm t0.1 L1 g1
    have n2 := new2 (t := t) hb bm t0.2.1 L2 g2
    have n3 := new3 (t := t) hb bm t0.2.2 L3 g3
    rw [T.hit R l R0 g, pd_succ]
    refine ⟨fr (hd R), fr_le _, fun k k4 kl => ?_, ?_, fun k k4 kl => ?_, ?_⟩
    · obtain ⟨L, e, hL⟩ := A_nx n1 n2 n3 (tl R) k4
      have : L = [] := by
        rcases L with _ | ⟨x, L⟩
        · rfl
        · obtain ⟨b', ⟨c, -⟩, f, -⟩ := hL x (by simp); omega
      rw [e, this, A_ne R0 k4, if_neg (by omega)]; rfl
    · obtain ⟨L, e, hL⟩ := A_nx n1 n2 n3 (tl R) (fr_le (hd R))
      rw [e, A_ne R0 (fr_le _), if_pos rfl]
      refine insL_lt L _ _ fun x hx => ?_
      obtain ⟨b', ⟨c, -⟩, f, rfl⟩ := hL x hx
      exact cT_lt.mpr (c.resolve_right (by omega)).2
    · obtain ⟨L, e, hL⟩ := A_nx n1 n2 n3 (tl R) k4
      rw [e]
      refine bd_insL L (fun x hx => ?_) (bd' k (by have := fr_le (hd R); omega))
      obtain ⟨b', ⟨-, c, -⟩, -, rfl⟩ := hL x hx
      exact cT_lt.mpr ((bd_V _ _).mp c)
    · exact he_put (fun h => (n1 h).2.2) (he_put (fun h => (n2 h).2.2) (he_put (fun h => (n3 h).2.2) he'))
  · obtain ⟨a, e⟩ := T.miss R l R0 g h
    obtain ⟨m, m4, k1, k2, k3, k4⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) a he' bd'
    rw [e, pd_succ]
    refine ⟨m, m4, fun k k4 kl => ?_, ?_, fun k k4 kl => ?_, he_cons.mpr ⟨hb, k4⟩⟩
    · rw [A_cons k4, A_ne R0 k4, k1 k k4 kl]
    · rw [A_cons m4, A_ne R0 m4]; split_ifs
      · rw [ins_cmp]; exact k2
      · exact k2
    · rw [A_cons k4]; split_ifs with f
      · have := bd k (by omega)
        rw [A_ne R0 k4, if_pos f] at this
        exact bd_ins.mpr ⟨(bd_ins.mp this).1, k3 k k4 kl⟩
      · exact k3 k k4 kl

theorem fr3 (h : fr b = 3) : mE b = gE 0 := by
  have : t1 b = 0 ∧ t2 b = 0 ∧ t3 b = 0 := by unfold fr at h; split_ifs at h with a b c <;> first | exact ⟨a, b, c⟩ | omega
  rw [mE, mu, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]
/-- A₃ is empty or at least one atom. -/
theorem A3_ge (W : 𝔐.N) : A 3 W = 0 ∨ cC (cons (at' (gE 0)) 0) (A 3 W) ≠ .gt := by
  refine strong1 (R := fun W => A 3 W = 0 ∨ cC (cons (at' (gE 0)) 0) (A 3 W) ≠ .gt) (.or (Fn.eqF (fn_A 3) (.const _)) ((ofn_cC.app2 (.const _) (fn_A 3)).sig .gt).not) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h]; exact .inl A_nil.2.2.2
  · rw [A_ne h (by omega)]; split_ifs with f
    · right; rw [fr3 f]; exact one_le_ins _ _
    · exact ih _ (tl_lt h)

/-- The value of the empty name is the least one. -/
theorem V0_le (W : 𝔐.N) : cE (V 0) (V W) ≠ .gt := by
  by_cases a3 : A 3 W = 0
  · obtain ⟨n0, n1, n2, n3⟩ := A_nil (𝔐 := 𝔐)
    have a0 : cC (cons (at' 0) 0) (A 0 W) ≠ .gt := by
      refine strong1 (R := fun W => cC (cons (at' 0) 0) (A 0 W) ≠ .gt) ((ofn_cC.app2 (.const _) (fn_A 0)).sig .gt).not (fun W ih => ?_) W
      by_cases h : W = 0
      · rw [h, n0, cC_refl]; simp
      · rw [A_ne h (by omega)]; split_ifs
        · exact cC_trans (ih _ (tl_lt h)) (by rw [lt_ins]; simp)
        · exact ih _ (tl_lt h)
    rw [VF0 a3, VF0 n3, n0, n1, n2]
    exact mv_mono' le_rfl (by rw [cE_gE]; exact cC_zero_le _) (by rw [cE_gE]; exact cC_zero_le _) a0
  · rw [V0_lt (V_ne W) (V_pos a3)]; simp
theorem fr2 (h : fr b = 2) : cE (mE bh) (mE b) ≠ .gt := by
  have k (p : 𝔐.N) : cC (cons (at' (V 0)) 0) (ins (at' (V p)) 0) ≠ .gt := by
    rw [ins_nil, cC_cons, cT_at, cC_refl]
    have := V0_le p
    revert this; cases cE (V 0) (V p) <;> simp
  rw [mE, mE, cE_gE, mu_bh, mu]
  unfold fr at h
  split_ifs at h with a b c c b c c <;> first | omega | skip
  · rw [a, b, ad_zero, ad_zero, ad_ne c]; exact k _
  · rw [a, c, ad_zero, ad_zero, ad_ne b]; exact k _
  · rw [b, c, ad_zero, ad_zero, ad_ne a]; exact k _
/-- A₂ is empty or at least the one atom of h[free, free]. -/
theorem A2_ge (W : 𝔐.N) : A 2 W = 0 ∨ cC (cons (at' (mE bh)) 0) (A 2 W) ≠ .gt := by
  refine strong1 (R := fun W => A 2 W = 0 ∨ cC (cons (at' (mE bh)) 0) (A 2 W) ≠ .gt) (.or (Fn.eqF (fn_A 2) (.const _)) ((ofn_cC.app2 (.const _) (fn_A 2)).sig .gt).not) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h]; exact .inl A_nil.2.2.1
  · rw [A_ne h (by omega)]; split_ifs with f
    · right
      refine cC_trans ?_ (one_le_ins _ _)
      rw [cC_cons, cT_at, cC_refl]
      have := fr2 f
      revert this; cases cE (mE bh) (mE (hd W)) <;> simp
    · exact ih _ (tl_lt h)

/-- **From the sums to the values.** -/
theorem V_down {W' : 𝔐.N} (n : Nm W) (h : Dn (V W) W W') : cE (V W') (V W) = .lt ∧ Nm W' := by
  obtain ⟨l, l4, up, lt, dn, he⟩ := h
  obtain ⟨-, iv⟩ := n
  have pos {s : 𝔐.N} (h : cC s 0 = .lt) : False := by
    by_cases k : s = 0
    · rw [k, cC_refl] at h; cases h
    · rw [cC_nil _ k] at h; cases h
  have s3e (v u : 𝔐.N) : S3 cE v u = cC (t3 v) (cons (at' u) 0) := s3_bd v u
  -- two values of the same stage
  have same {n p q p' q' : 𝔐.N} (e : V W = mv n p q (A 0 W)) (e' : V W' = mv n p' q' (A 0 W')) (c : sel (cE p' p) (S2 cE (V W') (V W)) (sel (cE q' q) (cC (A 0 W') (cons (at' (V W)) 0)) (cC (A 0 W') (A 0 W)) .gt) .gt = .lt) : cE (V W') (V W) = .lt := by
    rw [cE_ne (V_ne _) (V_ne _)]
    simp only [show hd (V W) = n by rw [e, hd_mv], show hd (V W') = n by rw [e', hd_mv], lt_irrefl, if_false, s3e, s2, s3, V_t3]
    simp only [show t1 (V W) = p by rw [e, t1_mv], show t1 (V W') = p' by rw [e', t1_mv], show t2 (V W) = q by rw [e, t2_mv], show t2 (V W') = q' by rw [e', t2_mv]]
    revert c
    cases cE p' p <;> simp
    cases cE q' q <;> simp
  -- a value of a smaller stage
  have less {p q : 𝔐.N} (l : hd (V W') < hd (V W)) (e1 : t1 (V W') = p) (e2 : t2 (V W') = q) (c1 : cE p (V W) = .lt) (c2 : cE q (V W) = .lt) (c3 : Bd (A 0 W') (V W)) : cE (V W') (V W) = .lt := by
    rw [cE_ne (V_ne _) (V_ne _), if_pos l]
    simp only [s1, S1, S2, s3e]
    rw [e1, e2, c1, c2, sel_lt, sel_lt, V_t3]; exact c3
  by_cases a3 : A 3 W = 0
  · have l3 : l ≠ 3 := by rintro rfl; rw [a3] at lt; exact pos lt
    have a3' : A 3 W' = 0 := by rw [up 3 (by omega) (by omega), a3]
    refine ⟨same (VF0 a3) (VF0 a3') ?_, he, fun h => absurd a3' h⟩
    have e' := VF0 a3'
    rw [cE_gE, cE_gE]
    have h0 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · rw [up 1 (by omega) (by omega), up 2 (by omega) (by omega), cC_refl, cC_refl]; exact lt
    · rw [up 2 (by omega) (by omega), cC_refl, lt, sel_eq, sel_lt]; exact dn 0 (by omega) (by omega)
    · rw [lt, sel_lt, S2, show t2 (V W') = gE (A 1 W') by rw [e', t2_mv], (bd_V _ _).mp (dn 1 (by omega) (by omega)), sel_lt, s3e, V_t3]; exact dn 0 (by omega) (by omega)
  · obtain ⟨e3, i2⟩ := iv a3
    have hp := V_pos a3
    by_cases l3 : l = 3
    · subst l3
      have a3' : A 3 W' = 0 := by
        refine (A3_ge W').resolve_right fun k => ?_
        rw [e3] at lt
        exact k (by rw [cC_swap, lt]; rfl)
      have e' := VF0 a3'
      exact ⟨less (by rw [e', hd_mv]; exact hp) (by rw [e', t1_mv]) (by rw [e', t2_mv]) ((bd_V _ _).mp (dn 2 (by omega) (by omega))) ((bd_V _ _).mp (dn 1 (by omega) (by omega))) (dn 0 (by omega) (by omega)), he, fun h => absurd a3' h⟩
    have u3 := up 3 (by omega) (by omega)
    have a3' : A 3 W' ≠ 0 := by rw [u3]; exact a3
    by_cases a2 : A 2 W = 0
    · have l2 : l ≠ 2 := by rintro rfl; rw [a2] at lt; exact pos lt
      have a2' : A 2 W' = 0 := by rw [up 2 (by omega) (by omega), a2]
      refine ⟨same (VF1 a3 a2) (VF1 a3' a2') ?_, he, fun _ => ⟨by rw [u3, e3], fun h => absurd a2' h⟩⟩
      rw [cE_refl, sel_eq, cE_gE]
      have h0 : l = 0 ∨ l = 1 := by omega
      rcases h0 with rfl | rfl
      · rw [up 1 (by omega) (by omega), cC_refl]; exact lt
      · rw [lt, sel_lt]; exact dn 0 (by omega) (by omega)
    · obtain ⟨e1, e2⟩ := i2 a2
      have e := VF2 a3 a2
      have h0 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases h0 with rfl | rfl | rfl
      · have u2 := up 2 (by omega) (by omega)
        refine ⟨same e (VF2 a3' (by rw [u2]; exact a2)) ?_, he, fun _ => ⟨by rw [u3, e3], fun _ => ⟨by rw [up 1 (by omega) (by omega), e1], by rw [u2, e2]⟩⟩⟩
        rw [cE_refl, sel_eq, sel_eq]; exact lt
      · rw [e1] at lt; exact (pos lt).elim
      · have a2' : A 2 W' = 0 := by
          refine (A2_ge W').resolve_right fun k => ?_
          rw [e2] at lt
          exact k (by rw [cC_swap, lt]; rfl)
        have e' := VF1 a3' a2'
        exact ⟨less (by rw [e', hd_mv, e, hd_mv]; exact lt_succ_self _) (by rw [e', t1_mv]) (by rw [e', t2_mv]) (cE_seed (V_ne _)) ((bd_V _ _).mp (dn 1 (by omega) (by omega))) (dn 0 (by omega) (by omega)), he,
          fun _ => ⟨by rw [u3, e3], fun h => absurd a2' h⟩⟩

/-- **V(W/t) < V(W)**, and W/t is a name of the same kind. -/
theorem V_quo4 (ht' : Fou t) (tc : t ≠ cc) (m : Q t W ≠ 0) (n : Nm W) : cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W) := by
  revert ht' tc m n
  refine strong2 (R := fun t W => Fou t → t ≠ cc → Q t W ≠ 0 → Nm W → cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W))
    (.imp (sig_fou.ap1 (.var 0)) (.imp (Fn.eqF (.var 0) (.const _)).not (.imp (Fn.eqF fn_Q (.const _)).not (.imp (sig_nm.ap1 (.var 1)) (.and ((ofn_cE.app2 (fn_V.app1 fn_qq) (fn_V.app1 (.var 1))).sig .lt) (sig_nm.ap1 fn_qq))))))
    (fun t ih W ht' tc m n => ?_) t W
  obtain ⟨F, T⟩ := tail_ex (fou_ne ht') tc W
  rcases fou_cases ht' with rfl | ⟨j, x, y, z, rfl, hx, hy, hz⟩
  · exact absurd rfl tc
  obtain ⟨l1, l2, l3⟩ := lt_node j x y z
  have low {s : 𝔐.N} (l : s < node j x y z) (hs : Fou s) : Low W s := fun sc a pa mm => ih s l _ hs sc mm (nm_pl n pa)
  rw [T.quo]
  refine V_down n (down4 T ?_ ?_ ?_ ?_ le_rfl (T.mem.mp m) n.1 fun k l => bd_A n.2 l) <;> simp only [t1_node, t2_node, t3_node]
  · exact ⟨fou_ne hx, fou_ne hy, fou_ne hz⟩
  · exact low l1 hx
  · exact low l2 hy
  · exact low l3 hz

/-! ### The first step -/

theorem fr_bh : fr (bh : 𝔐.N) = 2 := by simp [fr, bh, one_ne]
theorem pn_one : Pn (1 : 𝔐.N) := fun _ => by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]; exact nm_nil
theorem hb_bg : Hb (bg : 𝔐.N) := by simp only [Hb, bg, t1_node, t2_node, t3_node]; exact ⟨pn_one, pn_one, pn_zero⟩
theorem hb_bh : Hb (bh : 𝔐.N) := by simp only [Hb, bh, t1_node, t2_node, t3_node]; exact ⟨pn_zero, pn_zero, pn_one⟩
theorem hb_bf : Hb (bf : 𝔐.N) := by simp only [Hb, bf, t1_node, t2_node, t3_node]; exact ⟨pn_zero, pn_zero, pn_zero⟩
/-- A new box that does not have k free places does not change A_k. -/
theorem A_no {k : ℕ} (k4 : k < 4) (h : v ≠ 1 → fr b ≠ k) : A k (put v b r) = A k r := by
  unfold put; split_ifs with g
  · rfl
  · rw [A_cons k4, if_neg (h g)]
/-- **The quotients of the name of all terms are names of this kind.** -/
theorem nm_top4 (h : Fou t) (tc : t ≠ cc) : Nm (qq t top4) := by
  revert h tc
  refine strong1 (R := fun t => Fou t → t ≠ cc → Nm (qq t top4)) (.imp sig_fou (.imp (Fn.eqF (.var 0) (.const _)).not (sig_nm.ap1 (fn_qq.app2 (.var 0) (.const _))))) (fun t ih h tc => ?_) t
  have T0 : (top4 : 𝔐.N) ≠ 0 := cons_ne _ _
  have hd0 : hd (top4 : 𝔐.N) = bg := hd_cons _ _
  have tl0 : tl (top4 : 𝔐.N) = cons bh (cons bf 0) := tl_cons _ _
  have T1 : tl (top4 : 𝔐.N) ≠ 0 := by rw [tl0]; exact cons_ne _ _
  have tl1 : tl (tl (top4 : 𝔐.N)) = cons bf 0 := by rw [tl0, tl_cons]
  obtain ⟨F, T⟩ := tail_ex (fou_ne h) tc top4
  have m := mem_top4 h
  obtain ⟨n0, n1, n2, n3⟩ := A_nil (𝔐 := 𝔐)
  -- a new place for a part x of t
  have P {x : 𝔐.N} (l : x < t) (hx : Fou x) (v : Q x top4 ≠ 1) : pd (Q x top4) ≠ 0 ∧ Pn (pd (Q x top4)) := by
    have xc := (Q_one (fou_ne hx)).not.mp v
    rw [pd_Q (fou_ne hx) xc (mem_top4 hx)]
    exact ⟨succ_ne_zero _, pn_succ.mpr (ih x l hx xc)⟩
  rcases fo_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · exact absurd rfl tc
  · have l := (lt_node (1 + 1 + 1) cc cc x).2.2
    have g : ht Q (gg x) top4 (hd top4) := by
      rw [hd0]; simp only [ht, bg, gg, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
      exact ⟨trivial, one_ne, one_ne, mem_top4 hx⟩
    rw [T.quo, T.hit top4 le_rfl T0 g, pd_succ, hd0, tl0]
    simp only [nx, bg, gg, t1_node, t2_node, t3_node, Q_cc, pl_zero, put_one, u3, lb_node]
    have hb : Q x top4 ≠ 1 → Hb (node (1 + 1 + 1) 1 1 (pd (Q x top4))) := fun v => by
      simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_one, pn_one, (P l hx v).2⟩
    refine ⟨he_put hb (he_cons.mpr ⟨hb_bh, he_cons.mpr ⟨hb_bf, he_nil⟩⟩), fun _ => ?_⟩
    have base (k : ℕ) (k4 : k < 4) (k0 : k ≠ 0) : A k (put (Q x top4) (node (1 + 1 + 1) 1 1 (pd (Q x top4))) (cons bh (cons bf 0))) = A k (cons bh (cons bf 0)) :=
      A_no k4 fun v => by simp only [fr, t1_node, t2_node, t3_node, one_ne, (P l hx v).1, if_false]; omega
    refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [base 3 (by omega) (by omega), A_cons (by omega), fr_bh, if_neg (by omega), A_cons (by omega), fr_bf, if_pos rfl, n3, ins_nil, fr3 fr_bf]
    · rw [base 1 (by omega) (by omega), A_cons (by omega), fr_bh, if_neg (by omega), A_cons (by omega), fr_bf, if_neg (by omega), n1]
    · rw [base 2 (by omega) (by omega), A_cons (by omega), fr_bh, if_pos rfl, A_cons (by omega), fr_bf, if_neg (by omega), n2, ins_nil]
  · obtain ⟨l1, l2, -⟩ := lt_node 0 x y cc
    have ng : ¬ ht Q (hh x y) top4 (hd top4) := by
      rw [hd0]; rintro ⟨e, -⟩
      rw [bg, hh, lb_node, lb_node] at e
      exact three_ne.1 e
    obtain ⟨a, e⟩ := T.miss top4 le_rfl T0 ng (T.mem.mp m)
    have g : ht Q (hh x y) top4 (hd (tl top4)) := by
      rw [tl0, hd_cons]; simp only [ht, bh, hh, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
      exact ⟨trivial, mem_top4 hx, mem_top4 hy, one_ne⟩
    rw [T.quo, e, pd_succ, T.hit _ (tl_le _) T1 g, pd_succ, hd0, tl1, tl0, hd_cons]
    simp only [nx, bh, hh, t1_node, t2_node, t3_node, Q_cc, pl_zero, put_one, u1, u2, lb_node]
    refine ⟨he_cons.mpr ⟨hb_bg, he_put (fun v => ?_) (he_put (fun v => ?_) (he_cons.mpr ⟨hb_bf, he_nil⟩))⟩, fun _ => ⟨?_, fun k => absurd ?_ k⟩⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨(P l1 hx v).2, pn_zero, pn_one⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_zero, (P l2 hy v).2, pn_one⟩
    · rw [A_cons (by omega), fr_bg, if_neg (by omega), A_no (by omega) fun v => ?_, A_no (by omega) fun v => ?_, A_cons (by omega), fr_bf, if_pos rfl, n3, ins_nil, fr3 fr_bf]
      · simp only [fr, t1_node, t2_node, t3_node, (P l2 hy v).1, one_ne, if_true, if_false]; omega
      · simp only [fr, t1_node, t2_node, t3_node, (P l1 hx v).1, one_ne, if_true, if_false]; omega
    · rw [A_cons (by omega), fr_bg, if_neg (by omega), A_no (by omega) fun v => ?_, A_no (by omega) fun v => ?_, A_cons (by omega), fr_bf, if_neg (by omega), n2]
      · simp only [fr, t1_node, t2_node, t3_node, (P l2 hy v).1, one_ne, if_true, if_false]; omega
      · simp only [fr, t1_node, t2_node, t3_node, (P l1 hx v).1, one_ne, if_true, if_false]; omega
  · obtain ⟨l1, l2, l3⟩ := lt_node (1 + 1) x y z
    have ng : ¬ ht Q (ff x y z) top4 (hd top4) := by
      rw [hd0]; rintro ⟨e, -⟩
      rw [bg, ff, lb_node, lb_node] at e
      exact three_ne.2.2 e
    have ng' : ¬ ht Q (ff x y z) top4 (hd (tl top4)) := by
      rw [tl0, hd_cons]; rintro ⟨e, -⟩
      rw [bh, ff, lb_node, lb_node] at e
      exact two_ne.1 e.symm
    obtain ⟨a, e⟩ := T.miss top4 le_rfl T0 ng (T.mem.mp m)
    obtain ⟨-, e'⟩ := T.miss _ (tl_le _) T1 ng' a
    have g : ht Q (ff x y z) top4 (hd (tl (tl top4))) := by
      rw [tl1, hd_cons]; simp only [ht, bf, ff, lb_node, t1_node, t2_node, t3_node, pl_zero]
      exact ⟨trivial, mem_top4 hx, mem_top4 hy, mem_top4 hz⟩
    rw [T.quo, e, pd_succ, e', pd_succ, T.hit _ ((tl_le _).trans (tl_le _)) (by rw [tl1]; exact cons_ne _ _) g, pd_succ, hd0, tl1, tl0, hd_cons, hd_cons, tl_cons]
    simp only [nx, bf, ff, t1_node, t2_node, t3_node, pl_zero, u1, u2, u3, lb_node]
    refine ⟨he_cons.mpr ⟨hb_bg, he_cons.mpr ⟨hb_bh, he_put (fun v => ?_) (he_put (fun v => ?_) (he_put (fun v => ?_) he_nil))⟩⟩, fun k => absurd ?_ k⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨(P l1 hx v).2, pn_zero, pn_zero⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_zero, (P l2 hy v).2, pn_zero⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_zero, pn_zero, (P l3 hz v).2⟩
    · rw [A_cons (by omega), fr_bg, if_neg (by omega), A_cons (by omega), fr_bh, if_neg (by omega), A_no (by omega) fun v => ?_, A_no (by omega) fun v => ?_, A_no (by omega) fun v => ?_, n3]
      · simp only [fr, t1_node, t2_node, t3_node, (P l3 hz v).1, if_true, if_false]; omega
      · simp only [fr, t1_node, t2_node, t3_node, (P l2 hy v).1, if_true, if_false]; omega
      · simp only [fr, t1_node, t2_node, t3_node, (P l1 hx v).1, if_true, if_false]; omega

/-! ### The values are in M -/

theorem ms_cons : Ms (cons (at' d) s) ↔ (s = 0 ∨ cT (hd s) (at' d) ≠ .gt) ∧ Mo d ∧ Ms s := by
  rw [ms_iff, ST_cT, tl_cons, hd_cons]
  have o : op (cons (at' d) s) = d + 1 := by simp [op, at']
  have e : cons (at' d) s = tm (d + 1) 0 s := rfl
  rw [ato, o, pd_succ]
  simp [e, one_ne]
theorem ms_ins (h : Mo d) (k : Ms s) : Ms (ins (at' d) s) := by
  refine strong1 (R := fun s => Ms s → Ms (ins (at' d) s)) (by rdd [sig_ms.ap1, fn_ins.app2]) (fun s ih k => ?_) s k
  by_cases s0 : s = 0
  · rw [s0, ins_nil]; exact ms_cons.mpr ⟨.inl rfl, h, ms_nil⟩
  by_cases c : cT (at' d) (hd s) = .gt
  · rw [ins_gt s0 c]; exact ms_cons.mpr ⟨.inr (by rw [cT_swap, c]; simp), h, k⟩
  · obtain ⟨o, e, b, a1, a2⟩ := (ms_iff.mp k).resolve_left s0
    have eh : hd s = at' (ato s) := by
      have : hd s = cons (op s) 0 := by conv_lhs => rw [e]
                                        simp [tm]
      rw [this, at', ato, pd_add o]
    rw [ins_le s0 c, eh, ms_cons]
    refine ⟨.inr ?_, a1, ih _ (tl_lt s0) a2⟩
    rw [← eh]
    rcases hd_ins (at' d) (tl s) with q | ⟨n, q⟩ <;> rw [q]
    · exact c
    · rw [← ST_cT]; exact b.resolve_left n
theorem mo_gE (h : Ms s) : Mo (gE s) := mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, h⟩
/-- **The values are in M.** -/
theorem mo_V (W : 𝔐.N) : (∀ k, k < 4 → Ms (A k W)) ∧ Mo (V W) := by
  refine strong1 (R := fun W => (∀ k, k < 4 → Ms (A k W)) ∧ Mo (V W)) (.and (sig_allO (fun k => sig_ms.ap1 (fn_A k)) 4) (sig_mo.ap1 fn_V)) (fun W ih => ?_) W
  have a (k : ℕ) (k4 : k < 4) : Ms (A k W) := by
    by_cases W0 : W = 0
    · subst W0
      have h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
      rcases h0 with rfl | rfl | rfl | rfl
      · rw [a0]; exact ms_cons.mpr ⟨.inl rfl, mo_seed, ms_nil⟩
      · rw [a1]; exact ms_nil
      · rw [a2]; exact ms_nil
      · rw [a3]; exact ms_nil
    · have i := (ih _ (tl_lt W0)).1 k k4
      rw [A_ne W0 k4]; split_ifs with f
      · have d {a s : 𝔐.N} (l : a ≤ hd W) (h : Ms s) : Ms (ad V a s) := by
          by_cases a0 : a = 0
          · rwa [a0, ad_zero]
          · rw [ad_ne a0]; exact ms_ins (ih _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))).2 h
        exact ms_ins (mo_gE (d (t1_le _) (d (t2_le _) (d (t3_le _) ms_nil)))) i
      · exact i
  refine ⟨a, ?_⟩
  have a0 := a 0 (by omega); have a1 := mo_gE (a 1 (by omega)); have a2 := mo_gE (a 2 (by omega))
  rw [V_def]; split_ifs
  · exact mo_mv.mpr ⟨.inl rfl, a2, a1, a0⟩
  · exact mo_mv.mpr ⟨.inr (.inl ⟨rfl, rfl⟩), mo_seed, a1, a0⟩
  · exact mo_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), mo_seed, mo_seed, a0⟩

end LogicUnity.CrossRepo.WeakBase.Wob.Fo
