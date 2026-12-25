import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxDef
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndVal

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: the good names, and the bounds for their members

After `cover-order/PROOF.md`, section 4, for the names and values of `RoadWeakBaseCovUpBoxDef`. In every model of RCA₀.
* `cnt_ex`, `cnt_one`: the number of boxes with a property; if it is 1, there is only one such box in W.
* `Nm S W`: **the good names**. Hereditarily `Iv`: with a box with three free places, A₃ is that of f[∗,∗,∗] alone; with a box with two free places besides, W is of kind 2 (`O2`): c, n, f[∗,∗,∗], h[∗,∗] are in W, h[∗,∗] is the only box with two, there is exactly one free box k, it has no bound, and there is at most one other box with one free place, namely g[∗], and then L ≠ E.
* **`bd_A`**: the members in the sums A₀, A₁, A₂ of a good name W are below V(W). In kind 2 this holds as the values of the fixed boxes, of the sets of labels, and of the bounds are below each expression of a stage above 0.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b b' c d p q r s t u w x y z j L R W W' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le fr sig_fr' mu pr fn_pr at' ad cT_at cT_lt Bd bd_nil bd_ins sig_bd ins_ne ins_nil ins_cmp sig_out ins_ne_one)
open Cue (Vf mem_lt bd_two less ell_lt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Counting boxes -/

theorem cnt_ex {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ F 0 = 0 ∧ ∀ R, R ≠ 0 → (P (hd R) → F R = F (tl R) + 1) ∧ (¬ P (hd R) → F R = F (tl R)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 0 else if P (hd W) then ent s (tl W) + 1 else ent s (tl W)) (by tdd [hP.ap1])
  refine ⟨F, hF, ?_, fun R R0 => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, v⟩ := e R
    rw [h, if_neg R0, v _ (tl_lt R0)]
    exact ⟨fun k => if_pos k, fun k => if_neg k⟩
theorem pd_one : pd (1 : 𝔐.N) = 0 := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]
/-- If one box is counted, it is the only one. -/
theorem cnt_one {P : 𝔐.N → Prop} {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (e : ∀ R, R ≠ 0 → (P (hd R) → F R = F (tl R) + 1) ∧ (¬ P (hd R) → F R = F (tl R)))
    (ha : P a) (hb : P b) (W : 𝔐.N) : (F W = 0 → ¬ Mb a W) ∧ (F W = 1 → Mb a W → Mb b W → a = b) := by
  have z (x : 𝔐.N) (hx : P x) (W : 𝔐.N) : F W = 0 → ¬ Mb x W := by
    refine strong1 (R := fun W => F W = 0 → ¬ Mb x W) (.imp (Fn.eqF hF (.const _)) (sig_mb.ap2 (.const _) (.var 0)).not) (fun W ih h m => ?_) W
    by_cases W0 : W = 0
    · rw [W0] at m; exact mb_nil m
    by_cases p : P (hd W)
    · rw [(e W W0).1 p] at h; exact succ_ne_zero _ h
    · rw [(e W W0).2 p] at h
      rcases (mb_ne W0).mp m with q | q
      · exact p (q ▸ hx)
      · exact ih _ (tl_lt W0) h q
  refine ⟨z a ha W, ?_⟩
  refine strong1 (R := fun W => F W = 1 → Mb a W → Mb b W → a = b) (.imp (Fn.eqF hF (.const _)) (.imp (sig_mb.ap2 (.const _) (.var 0)) (.imp (sig_mb.ap2 (.const _) (.var 0)) (Fn.eqF (.const _) (.const _))))) (fun W ih h m m' => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact (mb_nil m).elim
  by_cases p : P (hd W)
  · rw [(e W W0).1 p] at h
    have h0 : F (tl W) = 0 := by have := congrArg pd h; rwa [pd_succ, pd_one] at this
    rw [((mb_ne W0).mp m).resolve_right (z a ha _ h0), ((mb_ne W0).mp m').resolve_right (z b hb _ h0)]
  · rw [(e W W0).2 p] at h
    exact ih _ (tl_lt W0) h (((mb_ne W0).mp m).resolve_left fun q => p (q ▸ ha)) (((mb_ne W0).mp m').resolve_left fun q => p (q ▸ hb))
/-- A free box k. -/
def Fk (b : 𝔐.N) : Prop := lb b = 1 ∧ t1 b = 0
theorem sig_fk : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fk (v 0) := by unfold Fk; tdd
/-- Another box with one free place. -/
def Fg (b : 𝔐.N) : Prop := lb b ≠ 1 ∧ fb b = 1
theorem sig_fg : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fg (v 0) := by
  have a : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => lb (v 0) = 1 := by tdd
  exact a.not.and (sig_fb 1)
/-- The number of free boxes k. -/
noncomputable def nk (W : 𝔐.N) : 𝔐.N := (cnt_ex sig_fk).choose W
/-- The number of the other boxes with one free place. -/
noncomputable def ng (W : 𝔐.N) : 𝔐.N := (cnt_ex sig_fg).choose W
/-- The number of the boxes with two free places. -/
noncomputable def nh (W : 𝔐.N) : 𝔐.N := (cnt_ex (P := fun b : 𝔐.N => fb b = 2) (sig_fb 2)).choose W
theorem fn_nk : Fn fun v : Fin 1 → 𝔐.N => nk (v 0) := (cnt_ex sig_fk).choose_spec.1
theorem fn_ng : Fn fun v : Fin 1 → 𝔐.N => ng (v 0) := (cnt_ex sig_fg).choose_spec.1
theorem fn_nh : Fn fun v : Fin 1 → 𝔐.N => nh (v 0) := (cnt_ex (P := fun b : 𝔐.N => fb b = 2) (sig_fb 2)).choose_spec.1
theorem nk_ne (R : 𝔐.N) (h : R ≠ 0) : (Fk (hd R) → nk R = nk (tl R) + 1) ∧ (¬ Fk (hd R) → nk R = nk (tl R)) := (cnt_ex sig_fk).choose_spec.2.2 R h
theorem ng_ne (R : 𝔐.N) (h : R ≠ 0) : (Fg (hd R) → ng R = ng (tl R) + 1) ∧ (¬ Fg (hd R) → ng R = ng (tl R)) := (cnt_ex sig_fg).choose_spec.2.2 R h
theorem nh_ne (R : 𝔐.N) (h : R ≠ 0) : (fb (hd R) = 2 → nh R = nh (tl R) + 1) ∧ (¬ fb (hd R) = 2 → nh R = nh (tl R)) := (cnt_ex (P := fun b : 𝔐.N => fb b = 2) (sig_fb 2)).choose_spec.2.2 R h

/-! ### The good names -/

/-- What a name of kind 2 satisfies. -/
def O2 (W : 𝔐.N) : Prop := (Mb nc W ∧ Mb nn W ∧ K2 W) ∧ nh W = 1 ∧ (nk W = 1 ∧ Mb (kb 0 (pd (kL W)) 0) W) ∧ (ng W = 0 ∨ ng W = 1 ∧ Mb bg W ∧ pd (kL W) ≠ 0)
def Iv (W : 𝔐.N) : Prop := A 3 W ≠ 0 → A 3 W = cons (at' (gE 0)) 0 ∧ (A 2 W ≠ 0 → O2 W)
theorem sig_iv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Iv (v 0) := by
  have m (c : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mb c (v 0) := sig_mb.ap2 (.const _) (.var 0)
  have l : Fn fun v : Fin 1 → 𝔐.N => pd (kL (v 0)) := Fn.pd fn_kL
  have o : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => O2 (v 0) :=
    .and (.and (m _) (.and (m _) sig_k2)) (.and (Fn.eqF fn_nh (.const _)) (.and (.and (Fn.eqF fn_nk (.const _)) (sig_mb.ap2 (fn_kb.app3 (.const _) l (.const _)) (.var 0)))
      (.or (Fn.eqF fn_ng (.const _)) (.and (Fn.eqF fn_ng (.const _)) (.and (m _) (Fn.eqF l (.const _)).not)))))
  exact .imp (Fn.eqF (fn_A 3) (.const _)).not (.and (Fn.eqF (fn_A 3) (.const _)) (.imp (Fn.eqF (fn_A 2) (.const _)).not o))

variable (S : LS 𝔐)
open Classical in
theorem he_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ W, P W ↔ W = 0 ∨
    ((t1 (hd W) ≠ 0 → P (pd (t1 (hd W))) ∧ Iv (pd (t1 (hd W)))) ∧ (lb (hd W) ≠ 1 → t2 (hd W) ≠ 0 → P (pd (t2 (hd W))) ∧ Iv (pd (t2 (hd W)))) ∧ (lb (hd W) ≠ 1 → t3 (hd W) ≠ 0 → P (pd (t3 (hd W))) ∧ Iv (pd (t3 (hd W)))) ∧
      (lb (hd W) = 1 → S.ok (t2 (hd W)))) ∧ P (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨
    ((¬ t1 (hd W) = 0 → ent s (pd (t1 (hd W))) = 1 ∧ Iv (pd (t1 (hd W)))) ∧ (¬ lb (hd W) = 1 → ¬ t2 (hd W) = 0 → ent s (pd (t2 (hd W))) = 1 ∧ Iv (pd (t2 (hd W)))) ∧ (¬ lb (hd W) = 1 → ¬ t3 (hd W) = 0 → ent s (pd (t3 (hd W))) = 1 ∧ Iv (pd (t3 (hd W)))) ∧
      (lb (hd W) = 1 → S.ok (t2 (hd W)))) ∧ ent s (tl W) = 1 then 1 else 0) (by tdd [sig_iv.ap1, S.sig_ok.ap1])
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
/-- The names in the places of W are good, and its sets of labels are allowed. -/
def He (W : 𝔐.N) : Prop := (he_ex S).choose W
theorem sig_he : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => He S (v 0) := (he_ex S).choose_spec.1
/-- **The good names.** -/
def Nm (W : 𝔐.N) : Prop := He S W ∧ Iv W
theorem sig_nm : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nm S (v 0) := (sig_he S).and sig_iv
/-- A place is free or holds a good name. -/
def Pn (a : 𝔐.N) : Prop := a ≠ 0 → Nm S (pd a)
def Hb (b : 𝔐.N) : Prop := Pn S (t1 b) ∧ (lb b ≠ 1 → Pn S (t2 b)) ∧ (lb b ≠ 1 → Pn S (t3 b)) ∧ (lb b = 1 → S.ok (t2 b))
theorem he_nil : He S (0 : 𝔐.N) := ((he_ex S).choose_spec.2 0).mpr (.inl rfl)
theorem he_ne (h : W ≠ 0) : He S W ↔ Hb S (hd W) ∧ He S (tl W) := ((he_ex S).choose_spec.2 W).trans (or_iff_right h)
theorem he_cons : He S (cons b r) ↔ Hb S b ∧ He S r := by rw [he_ne S (cons_ne _ _), hd_cons, tl_cons]
theorem nm_nil : Nm S (0 : 𝔐.N) := ⟨he_nil S, fun h => absurd A_nil.2.2.2 h⟩
theorem pn_zero : Pn S (0 : 𝔐.N) := fun h => absurd rfl h
theorem pn_succ : Pn S (p + 1) ↔ Nm S p := by rw [Pn, pd_succ]; exact ⟨fun h => h (succ_ne_zero _), fun h _ => h⟩
theorem nm_pl (h : Nm S W) (k : Pn S a) : Nm S (pl W a) := by
  by_cases a0 : a = 0
  · rwa [a0, pl_zero]
  · rw [pl_ne a0]; exact k a0

/-! ### The sums and the value -/

theorem fn_mB : Fn fun v : Fin 1 → 𝔐.N => mB V (v 0) := by
  classical
  have := fn_V (𝔐 := 𝔐)
  simp only [mB, mS, mu, Wob.ad]; tdd [Wob.fn_ins.app2, fn_gE.app1, fn_at.app1, fn_v.app1, fn_nu.app1, this.app1]
theorem A0_ne (W : 𝔐.N) : A 0 W ≠ 0 := by
  refine strong1 (R := fun W => A 0 W ≠ 0) (Fn.eqF (fn_A 0) (.const _)).not (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h, A_nil.1]; exact cons_ne _ _
  · rw [A_ne h (by omega)]; split_ifs
    · exact ins_ne _ _
    · exact ih _ (tl_lt h)
/-- A₀ is never ≡ to a single atom, but 0. -/
theorem A0_one (h : u ≠ 0) (W : 𝔐.N) : cC (A 0 W) (cons (at' u) 0) ≠ .eq := by
  refine strong1 (R := fun W => cC (A 0 W) (cons (at' u) 0) ≠ .eq) ((ofn_cC.app2 (fn_A 0) (.const _)).sig .eq).not (fun W ih => ?_) W
  by_cases k : W = 0
  · rw [k, A_nil.1, Wob.cC_cons, cT_at, cE_seed h]; simp
  · rw [A_ne k (by omega)]; split_ifs
    · exact ins_ne_one (A0_ne _) _ _
    · exact ih _ (tl_lt k)
theorem V_ne (W : 𝔐.N) : V W ≠ 0 := by rw [V_def]; split_ifs <;> exact mv_ne _ _ _ _
theorem V_t3 (W : 𝔐.N) : t3 (V W) = A 0 W := by rw [V_def]; split_ifs <;> exact t3_mv _ _ _ _
theorem V_pos (h : A 3 W ≠ 0) : 0 < hd (V W) := by
  by_cases k : A 2 W = 0
  · rw [VF1 h k, hd_mv]; exact Ktc.zero_lt_one'
  · rw [VF2 h k, hd_mv]; exact Cue.two_pos'
theorem vf_V (W : 𝔐.N) : Vf (V W) := by
  refine ⟨V_ne W, ?_⟩
  by_cases h : A 3 W = 0
  · right; rw [VF0 h, hd_mv, t1_mv]; exact ⟨rfl, Wob.gE_ne _⟩
  · exact .inl (V_pos h)
theorem bd_V : cE (gE s) (V W) = .lt ↔ Bd s (V W) := mem_lt (vf_V W)
/-- The first and the second place of the value, and the atoms of A₀, are below it. -/
theorem V_parts (W : 𝔐.N) : cE (t1 (V W)) (V W) = .lt ∧ cE (t2 (V W)) (V W) = .lt ∧ Bd (A 0 W) (V W) := by
  have h := bd_two (V_ne W) (by rw [V_t3]; exact A0_one (V_ne W) W) (by rw [V_t3]; exact A0_ne W)
  rwa [V_t3] at h
/-- If the members with k free places are below u, then so are the atoms of A_k. -/
theorem bd_mem {k : ℕ} (k0 : k ≠ 0) (k4 : k < 4) (h : ∀ b, Mb b W → fb b = k → cE (mB V b) u = .lt) : Bd (A k W) u := by
  revert h
  refine fun h => strong1 (R := fun R => (∀ b, b < R + 1 → Mb b R → fb b = k → cE (mB V b) u = .lt) → Bd (A k R) u)
    (.imp (Fn.allF (.add (.var 0) (.const _)) (R := fun v b => Mb b (v 0) → fb b = k → cE (mB V b) u = .lt) (.imp (sig_mb.ap2 (.var 0) (.var 1)) (.imp (sig_fb' (.var 0)) ((ofn_cE.app2 (fn_mB.app1 (.var 0)) (.const _)).sig .lt)))) (sig_bd.ap2 (fn_A k) (.const _)))
    (fun R ih g => ?_) W fun b _ => h b
  by_cases R0 : R = 0
  · have : A k R = 0 := by
      obtain ⟨-, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl <;> rw [R0] <;> assumption
    rw [this]; exact bd_nil _
  have i := ih _ (tl_lt R0) fun b _ m => g b ((lt_succ_le _ _).mpr ((mb_le m).trans (tl_le R))) ((mb_ne R0).mpr (.inr m))
  rw [A_ne R0 k4]; split_ifs with f
  · exact bd_ins.mpr ⟨cT_lt.mpr (g _ ((lt_succ_le _ _).mpr (hd_le R)) ((mb_ne R0).mpr (.inl rfl)) f), i⟩
  · exact i

/-! ### The fixed boxes -/

theorem en_ne : (en : 𝔐.N) ≠ 0 := succ_ne_zero _
theorem lb_bh : lb (bh : 𝔐.N) ≠ 1 := by rw [bh, lb_node]; exact Ktc.zero_lt_one'.ne
theorem fb_bh : fb (bh : 𝔐.N) = 2 := by rw [fb, if_neg lb_bh]; simp [fr, bh, en_ne]
theorem fg_bg : Fg (bg : 𝔐.N) := by
  have : lb (bg : 𝔐.N) ≠ 1 := by rw [bg, lb_node]; exact fun h => succ_ne_zero _ (by have := congrArg pd h; rwa [pd_succ, pd_one] at this)
  refine ⟨this, ?_⟩
  rw [fb, if_neg this]; simp [fr, bg, en_ne]
theorem lb_nn : lb (nn : 𝔐.N) ≠ 1 := by
  rw [nn, lb_node, show (1 : 𝔐.N) = sc 1 from (_root_.zero_add _).symm]; exact sc_inj.not.mpr (by omega)
theorem fb_nn : fb (nn : 𝔐.N) = 0 := by rw [fb, if_neg lb_nn]; simp [fr, nn, one_ne]
theorem V0_low (h : 0 < hd u) (u0 : u ≠ 0) : cE (V 0) u = .lt := by
  obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
  rw [VF0 a3, a0, a1, a2]
  have g : cE (gE 0) u = .lt := (mem_lt ⟨u0, .inl h⟩).mpr (bd_nil _)
  refine less u0 h g g ?_
  rw [← ins_nil]; exact bd_ins.mpr ⟨cT_lt.mpr (cE_seed u0), bd_nil _⟩
/-- The value of {n} is below each expression of a stage above 0. -/
theorem Vn_low (h : 0 < hd u) (u0 : u ≠ 0) : cE (V (cons nn 0)) u = .lt := by
  obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
  have e {i : ℕ} (l : i < 4) (i0 : i ≠ 0) : A i (cons (nn : 𝔐.N) 0) = A i 0 := by rw [A_cons l, if_neg (by rw [fb_nn]; omega)]
  have g : cE (gE 0) u = .lt := (mem_lt ⟨u0, .inl h⟩).mpr (bd_nil _)
  rw [VF0 (by rw [e (by omega) (by omega), a3]), e (by omega) (by omega), e (by omega) (by omega), a1, a2, A_cons (by omega), if_pos fb_nn, a0]
  refine less u0 h g g (bd_ins.mpr ⟨cT_lt.mpr ((mem_lt ⟨u0, .inl h⟩).mpr ?_), ?_⟩)
  · rw [mS, if_neg lb_nn]
    have := cT_lt.mpr (V0_low h u0)
    simp only [mu, Wob.ad, nn, t1_node, t2_node, t3_node, if_neg one_ne, pd_one]
    exact bd_ins.mpr ⟨this, bd_ins.mpr ⟨this, bd_ins.mpr ⟨this, bd_nil _⟩⟩⟩
  · rw [← ins_nil]; exact bd_ins.mpr ⟨cT_lt.mpr (cE_seed u0), bd_nil _⟩
theorem nu_low (h : 0 < hd u) (u0 : u ≠ 0) (n : 𝔐.N) : cE (nu n) u = .lt := by
  have s0 : cE (0 : 𝔐.N) u = .lt := cE_seed u0
  unfold nu; split_ifs
  · exact less u0 h s0 s0 (bd_I.mpr ⟨s0, bd_I.mpr ⟨less u0 h s0 s0 (bd_nil _), bd_nil _⟩⟩)
  · exact less u0 h s0 s0 (bd_rs u0 _)
theorem v_low2 (h : 0 < hd u) (k : S.ok L) : cE (v L) u = .lt := by
  by_cases l : L = 0
  · rw [l, v_E]; exact ell_lt h
  · exact cE_lt_trans (S.val_ell L k l) (ell_lt h)
theorem mb_he (h : He S W) (m : Mb b W) : Hb S b := by
  have key : ∀ R b : 𝔐.N, He S R → Mb b R → Hb S b := by
    refine strong2 (R := fun R b => He S R → Mb b R → Hb S b)
      (by simp only [Hb, Pn, ne_eq]; tdd [(sig_he S).ap1, sig_mb.ap2, (sig_nm S).ap1, S.sig_ok.ap1]) fun R ih b h m => ?_
    by_cases R0 : R = 0
    · rw [R0] at m; exact (mb_nil m).elim
    obtain ⟨h1, h2⟩ := (he_ne S R0).mp h
    rcases (mb_ne R0).mp m with q | q
    · rw [q]; exact h1
    · exact ih _ (tl_lt R0) b h2 q
  exact key W b h m
/-- **The members in the sums of W are below V(W).** -/
theorem bd_A (n : Nm S W) {k : ℕ} (l : k < 3) : Bd (A k W) (V W) := by
  obtain ⟨p1, p2, p3⟩ := V_parts W
  have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  by_cases a3 : A 3 W = 0
  · rcases h0 with rfl | rfl | rfl
    · exact p3
    · exact bd_V.mp (by rwa [show t2 (V W) = gE (A 1 W) by rw [VF0 a3, t2_mv]] at p2)
    · exact bd_V.mp (by rwa [show t1 (V W) = gE (A 2 W) by rw [VF0 a3, t1_mv]] at p1)
  by_cases a2 : A 2 W = 0
  · rcases h0 with rfl | rfl | rfl
    · exact p3
    · exact bd_V.mp (by rwa [show t2 (V W) = gE (A 1 W) by rw [VF1 a3 a2, t2_mv]] at p2)
    · rw [a2]; exact bd_nil _
  obtain ⟨⟨-, -, -, mh, -⟩, h2, ⟨k1, mk⟩, g⟩ := (n.2 a3).2 a2
  have pos := V_pos a3
  have hn := cT_lt.mpr (Vn_low pos (V_ne W))
  rcases h0 with rfl | rfl | rfl
  · exact p3
  · refine bd_mem (by omega) (by omega) fun b mb f => ?_
    by_cases j : lb b = 1
    · have fk : Fk b := ⟨j, by rw [fb, if_pos j] at f; by_contra k; rw [if_neg k] at f; omega⟩
      have e := (cnt_one fn_nk nk_ne fk (b := kb 0 (pd (kL W)) 0) ⟨by simp [kb], by simp [kb]⟩ W).2 k1 mb mk
      have ok := (mb_he S n.1 mb).2.2.2 j
      rw [e] at ok ⊢
      refine bd_V.mpr ?_
      simp only [mS, kb, lb_node, if_true, Wob.ad, t1_node, t2_node, t3_node] at ok ⊢
      exact bd_ins.mpr ⟨cT_lt.mpr (v_low2 S pos ok), bd_ins.mpr ⟨cT_lt.mpr (nu_low pos (V_ne W) _), bd_nil _⟩⟩
    · rcases g with g | ⟨g, mg, -⟩
      · exact absurd mb ((cnt_one fn_ng ng_ne (a := b) (b := b) ⟨j, f⟩ ⟨j, f⟩ W).1 g)
      rw [(cnt_one fn_ng ng_ne (a := b) (b := bg) ⟨j, f⟩ fg_bg W).2 g mb mg]
      refine bd_V.mpr ?_
      rw [mS, if_neg fg_bg.1]
      simp only [mu, Wob.ad, bg, t1_node, t2_node, t3_node, succ_ne_zero, if_false, if_true, en, pd_succ]
      exact bd_ins.mpr ⟨hn, bd_ins.mpr ⟨hn, bd_nil _⟩⟩
  · refine bd_mem (by omega) (by omega) fun b mb f => ?_
    rw [(cnt_one (P := fun b : 𝔐.N => fb b = 2) fn_nh nh_ne (a := b) (b := bh) f fb_bh W).2 h2 mb mh]
    refine bd_V.mpr ?_
    rw [mS, if_neg lb_bh]
    simp only [mu, Wob.ad, bh, t1_node, t2_node, t3_node, succ_ne_zero, if_false, if_true, en, pd_succ]
    exact bd_ins.mpr ⟨hn, bd_nil _⟩

end LogicUnity.CrossRepo.WeakBase.Cup.Box
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.bd_A
